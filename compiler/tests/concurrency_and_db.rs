#![feature(rustc_private)]

mod support;

use serde::Deserialize;

#[derive(Debug, Deserialize)]
struct Diagnostic {
    rule: String,
}

fn rules(text: &str) -> Vec<String> {
    support::analyze(text, &[])
        .expect("analyze fixture")
        .lines()
        .map(|line| serde_json::from_str::<Diagnostic>(line).expect("diagnostic").rule)
        .collect()
}

#[test]
fn concurrency_and_db_rules_fire_on_real_patterns() {
    let source = r#"
        #![allow(unused)]
        use std::collections::HashMap;

        pub struct JoinHandle<T>(T);
        impl<T> JoinHandle<T> {
            pub fn join(self) -> Result<T, ()> { Ok(self.0) }
        }
        pub struct Channel;
        impl Channel {
            pub fn send(&self, _v: u32) -> Result<(), ()> { Ok(()) }
        }
        pub struct PoolConnection;
        pub struct Pool;
        impl Pool {
            pub fn acquire(&self) -> PoolConnection { PoolConnection }
            pub fn begin(&self) -> Tx { Tx }
        }
        pub struct Tx;
        impl Tx {
            pub fn execute(&self, _sql: &str) -> Result<(), ()> { Ok(()) }
            pub fn commit(self) -> Result<(), ()> { Ok(()) }
        }
        pub struct MutexGuard<T>(T);
        pub struct Cache;
        impl Cache {
            pub fn invalidate(&self, _k: u32) {}
        }

        mod rusqlite {
            pub struct Connection;
            impl Connection {
                pub fn prepare(&self, _sql: &str) -> Result<(), ()> { Ok(()) }
                pub fn execute(&self, _sql: &str) -> Result<(), ()> { Ok(()) }
            }
        }

        pub fn bad_detached(h: JoinHandle<()>, f: Result<(), ()>) -> Result<(), ()> {
            let handle = h;
            f?;
            let _ = handle.join();
            Ok(())
        }

        pub fn bad_worker_masked(h: JoinHandle<()>, ch: &Channel) -> Result<(), ()> {
            let handle = h;
            ch.send(1)?;
            let _ = handle.join();
            Ok(())
        }

        pub fn bad_pool_nest(pool: &Pool) {
            let _c1 = pool.acquire();
            let _c2 = pool.acquire();
        }

        async fn noop() {}
        pub async fn bad_lock_across_await(g: MutexGuard<u32>) {
            let _guard = g;
            noop().await;
        }

        pub async fn bad_sync_db(conn: &rusqlite::Connection) -> Result<(), ()> {
            conn.prepare("SELECT 1")?;
            conn.execute("SELECT 1")
        }

        pub fn bad_sql_in_loop(tx: &Tx) -> Result<(), ()> {
            for _ in 0..10 {
                tx.execute("INSERT INTO t VALUES (1)")?;
            }
            Ok(())
        }

        pub struct Reader;
        impl Reader {
            pub fn fetch_one(&self) -> bool { true }
        }
        fn notify() {}

        pub fn bad_tx_and_cache(pool: &Pool, reader: &Reader, cache: &Cache) -> Result<(), ()> {
            if reader.fetch_one() {}
            let tx = pool.begin();
            notify();
            cache.invalidate(1);
            tx.execute("UPDATE t SET x = 1")?;
            tx.commit()
        }

        pub fn run_simulation(map: &HashMap<u32, u32>) -> u32 {
            let mut sum = 0;
            for (_, v) in map.iter() {
                sum += *v;
            }
            sum
        }
    "#;
    let found = rules(source);
    for expected in [
        "join-handle-detached-on-error-path",
        "worker-error-masked-by-channel-close",
        "pool-conn-held-across-pool-acquire",
        "lock-guard-outlives-use-in-arm",
        "sync-db-call-on-async-thread",
        "rusqlite-uncached-statement",
        "sql-statement-in-unbounded-loop",
        "gate-read-outside-transaction",
        "spawn-before-commit-side-effect",
        "cache-invalidation-order",
        "hash-iteration-in-deterministic-path",
    ] {
        assert!(
            found.iter().any(|r| r == expected),
            "missing `{expected}` in {found:?}"
        );
    }
}
