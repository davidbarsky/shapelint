#![feature(rustc_private)]

use shapelint::{Config, SourceInput, lint};

fn rules(text: &str) -> Vec<&'static str> {
    let input = SourceInput::try_new("src/lib.rs", text).expect("source fits");
    lint(&input, &Config::default())
        .expect("lints cleanly")
        .into_iter()
        .map(|f| f.rule)
        .collect()
}

#[test]
fn sql_and_telemetry_and_debug_assert_rules() {
    let bad = r#"
fn queries(table: &str) {
    let _a = "SELECT id FROM jobs LIMIT 10";
    let _b = "SELECT id FROM jobs FOR UPDATE";
    let _c = format!("SELECT * FROM {table}");
    loop {
        let _d = "SELECT id FROM jobs";
        break;
    }
    let _kv = KeyValue::new("http.method", "GET");
    debug_assert!(do_work().is_ok());
}
"#;
    let found = rules(bad);
    assert!(found.contains(&"sql-limit-without-total-order"), "{found:?}");
    assert!(found.contains(&"select-for-update-unordered"), "{found:?}");
    assert!(found.contains(&"sql-built-with-format"), "{found:?}");
    assert!(found.contains(&"unbounded-global-scan-in-loop"), "{found:?}");
    assert!(found.contains(&"inline-telemetry-attribute-key"), "{found:?}");
    assert!(found.contains(&"debug-assert-on-result"), "{found:?}");

    let good = r#"
const HTTP_METHOD: &str = "http.method";
fn clean() {
    let _a = "SELECT id FROM jobs ORDER BY id LIMIT 10";
    let _b = "SELECT id FROM jobs ORDER BY id FOR UPDATE";
    let _c = format!("hello {}", 1);
    loop {
        let _d = "SELECT id FROM jobs WHERE id > ?1 ORDER BY id LIMIT 10";
        break;
    }
    let _kv = KeyValue::new(HTTP_METHOD, "GET");
}
"#;
    let clean_found = rules(good);
    for rule in [
        "sql-limit-without-total-order",
        "select-for-update-unordered",
        "sql-built-with-format",
        "unbounded-global-scan-in-loop",
        "inline-telemetry-attribute-key",
        "debug-assert-on-result",
    ] {
        assert!(!clean_found.contains(&rule), "{rule} fired on clean code: {clean_found:?}");
    }
}

#[test]
fn test_hygiene_ast_rules() {
    let bad = r#"
#[test]
fn flaky_test() {
    let d = std::time::Duration::from_secs(5);
    loop {
        std::thread::sleep(d);
    }
}

#[hegel::test]
fn prop_test(tc: hegel::TestCase) {
    let unused_seed = tc.draw(generated());
    let used = tc.draw(generated());
    let formatted = tc.draw(generated());
    let _ = format!("val={formatted:?}");
    assert_eq!(used, used);
}
"#;
    let found = rules(bad);
    assert!(found.contains(&"unbounded-test-retry-loop"), "{found:?}");
    assert!(found.contains(&"raw-timeout-literal-in-test"), "{found:?}");
    assert_eq!(
        found.iter().filter(|r| **r == "hegel-unused-seed").count(),
        1,
        "{found:?}"
    );
}
