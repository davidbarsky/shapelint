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
fn test_hygiene_hir_rules_fire_on_real_patterns() {
    let source = r#"
        #![allow(unused)]
        use std::collections::HashMap;
        use std::fmt;

        pub enum MyErr { Bad }
        impl fmt::Display for MyErr {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("bad")
            }
        }

        pub fn bad_zip(a: &[u32], b: &[u32]) {
            for (x, y) in a.iter().zip(b.iter()) {
                assert_eq!(x, y);
            }
        }

        pub fn good_zip_without_compare(a: &[u32], b: &[u32], flag: u32) -> u32 {
            let mut sum = 0;
            for (x, y) in a.iter().zip(b.iter()) {
                sum += x + y;
            }
            if flag == 0 { sum } else { sum + 1 }
        }

        pub fn test_len_only(results: Vec<Result<u32, MyErr>>) {
            assert_eq!(results.len(), 3);
        }

        pub fn verify_map(expected: &HashMap<u32, u32>, actual: &HashMap<u32, u32>) {
            for (k, v) in expected {
                assert_eq!(actual.get(k), Some(v));
            }
        }

        pub fn test_oracle(res: Result<u32, MyErr>) {
            match res {
                Ok(v) => assert_eq!(v, 1),
                Err(_) => return,
            }
        }

        pub fn test_string_err(err: MyErr) {
            assert!(err.to_string().contains("bad"));
        }
    "#;
    let found = rules(source);
    for expected in [
        "zip-compare-without-length-check",
        "len-only-result-assert",
        "one-sided-expected-check",
        "vacuous-oracle-skip",
        "string-matched-error-in-test",
    ] {
        assert!(
            found.iter().any(|r| r == expected),
            "missing `{expected}` in {found:?}"
        );
    }
    assert_eq!(
        found
            .iter()
            .filter(|r| *r == "zip-compare-without-length-check")
            .count(),
        1,
        "{found:?}"
    );
}
