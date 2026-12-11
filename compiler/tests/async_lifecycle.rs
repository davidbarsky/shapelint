#![feature(rustc_private)]

mod support;

use serde::Deserialize;

#[derive(Debug, Deserialize)]
struct Diagnostic {
    rule: String,
}

fn findings(text: &str, rule: &str) -> Vec<Diagnostic> {
    support::analyze(text, &[])
        .expect("analyze fixture")
        .lines()
        .map(|line| serde_json::from_str::<Diagnostic>(line).expect("diagnostic"))
        .filter(|finding| finding.rule == rule)
        .collect()
}

#[test]
fn unsupervised_spawn_flags_dropped_join_handle_and_ignores_tracked() {
    let source = r#"
        #![allow(unused)]
        mod tokio {
            pub struct JoinHandle<T>(T);
            pub struct AbortHandle;
            pub struct JoinSet;

            pub fn spawn<T>(value: T) -> JoinHandle<T> {
                JoinHandle(value)
            }

            impl JoinSet {
                pub fn spawn<T>(&mut self, _value: T) -> AbortHandle {
                    AbortHandle
                }
            }
        }

        pub fn bad_semi() {
            tokio::spawn(1u32);
        }

        pub fn bad_wildcard() {
            let _ = tokio::spawn(2u32);
        }

        pub fn good_stored() -> tokio::JoinHandle<u32> {
            let handle = tokio::spawn(3u32);
            handle
        }

        pub fn good_join_set(set: &mut tokio::JoinSet) {
            set.spawn(4u32);
        }

        pub fn suppressed() {
            // shapelint: allow(unsupervised-spawn) detached by design
            tokio::spawn(5u32);
        }
    "#;
    let diagnostics = findings(source, "unsupervised-spawn");
    assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
}

#[test]
fn watch_drop_skips_final_value_flags_try_and_err_without_borrow() {
    let source = r#"
        #![allow(unused)]
        mod watch {
            pub struct RecvError;
            pub struct Receiver<T>(T);

            impl<T> Receiver<T> {
                pub async fn changed(&mut self) -> Result<(), RecvError> {
                    Ok(())
                }
                pub fn borrow(&self) -> &T {
                    &self.0
                }
            }
        }

        pub async fn bad_try(rx: &mut watch::Receiver<u32>) -> Result<u32, watch::RecvError> {
            rx.changed().await?;
            Ok(*rx.borrow())
        }

        pub async fn bad_match(rx: &mut watch::Receiver<u32>) -> Result<u32, &'static str> {
            match rx.changed().await {
                Ok(()) => Ok(*rx.borrow()),
                Err(_) => Err("closed"),
            }
        }

        pub async fn good_reads_final(rx: &mut watch::Receiver<u32>) -> u32 {
            match rx.changed().await {
                Ok(()) => *rx.borrow(),
                Err(_) => *rx.borrow(),
            }
        }
    "#;
    let diagnostics = findings(source, "watch-drop-skips-final-value");
    assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
}

#[test]
fn concurrent_try_drops_cleanup_flags_async_abort_inside_combinator() {
    let source = r#"
        #![allow(unused)]
        pub struct Upload;
        impl Upload {
            async fn abort(&self) {}
            async fn send(&self) -> Result<(), &'static str> { Ok(()) }
        }

        pub struct Stream;
        impl Stream {
            async fn try_for_each_concurrent<F, Fut>(&self, _limit: usize, _f: F) -> Result<(), &'static str>
            where
                F: FnMut(Upload) -> Fut,
                Fut: std::future::Future<Output = Result<(), &'static str>>,
            {
                Ok(())
            }

            async fn for_each_concurrent<F, Fut>(&self, _limit: usize, _f: F)
            where
                F: FnMut(Upload) -> Fut,
                Fut: std::future::Future<Output = ()>,
            {}
        }

        pub async fn bad(stream: Stream) -> Result<(), &'static str> {
            stream
                .try_for_each_concurrent(4, |upload| async move {
                    if let Err(err) = upload.send().await {
                        upload.abort().await;
                        return Err(err);
                    }
                    Ok(())
                })
                .await
        }

        pub async fn good_non_try(stream: Stream) {
            stream
                .for_each_concurrent(4, |upload| async move {
                    if upload.send().await.is_err() {
                        upload.abort().await;
                    }
                })
                .await;
        }
    "#;
    let diagnostics = findings(source, "concurrent-try-drops-cleanup");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
}
