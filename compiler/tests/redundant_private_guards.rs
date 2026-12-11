#![feature(rustc_private)]

mod support;

use serde::Deserialize;

#[derive(Debug, Deserialize)]
struct Diagnostic {
    rule: String,
    message: String,
}

fn findings(text: &str) -> Vec<Diagnostic> {
    support::analyze(text, &[])
        .expect("analyze fixture")
        .lines()
        .map(|line| serde_json::from_str::<Diagnostic>(line).expect("diagnostic"))
        .filter(|finding| finding.rule == "redundant-private-guard")
        .collect()
}

#[test]
fn flags_private_method_guard_established_by_all_callers() {
    let source = r#"
        #![allow(unused)]
        pub struct File {
            page_count: usize,
        }

        impl File {
            fn page(&self, idx: usize) -> Result<usize, &'static str> {
                if idx >= self.page_count {
                    return Err("out of bounds");
                }
                Ok(idx)
            }

            pub fn read_a(&self, idx: usize) -> Result<usize, &'static str> {
                if idx >= self.page_count {
                    return Err("bad index");
                }
                self.page(idx)
            }

            pub fn read_b(&self, idx: usize) -> Result<usize, &'static str> {
                if idx < self.page_count {
                    self.page(idx)
                } else {
                    Err("bad index")
                }
            }
        }
    "#;
    let diagnostics = findings(source);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert!(
        diagnostics[0].message.contains("all 2 callers"),
        "{}",
        diagnostics[0].message
    );
    assert!(
        diagnostics[0].message.contains("File::page"),
        "{}",
        diagnostics[0].message
    );
}

#[test]
fn ignores_when_any_caller_omits_guard_or_mutates_or_fn_is_public() {
    let source = r#"
        #![allow(unused)]
        pub struct File {
            page_count: usize,
        }

        impl File {
            fn unchecked_caller_exists(&self, idx: usize) -> Result<usize, &'static str> {
                if idx >= self.page_count {
                    return Err("out of bounds");
                }
                Ok(idx)
            }

            pub fn checked(&self, idx: usize) -> Result<usize, &'static str> {
                if idx < self.page_count {
                    self.unchecked_caller_exists(idx)
                } else {
                    Err("nope")
                }
            }

            pub fn unchecked(&self, idx: usize) -> Result<usize, &'static str> {
                self.unchecked_caller_exists(idx)
            }

            pub fn public_boundary(&self, idx: usize) -> Result<usize, &'static str> {
                if idx >= self.page_count {
                    return Err("out of bounds");
                }
                Ok(idx)
            }

            pub fn call_public(&self, idx: usize) -> Result<usize, &'static str> {
                if idx < self.page_count {
                    self.public_boundary(idx)
                } else {
                    Err("nope")
                }
            }

            fn mutated_caller(&self, idx: usize) -> Result<usize, &'static str> {
                if idx >= self.page_count {
                    return Err("out of bounds");
                }
                Ok(idx)
            }

            pub fn mutates(&self, mut idx: usize) -> Result<usize, &'static str> {
                if idx >= self.page_count {
                    return Err("bad");
                }
                idx += 1;
                self.mutated_caller(idx)
            }
        }
    "#;
    assert!(findings(source).is_empty());
}

#[test]
fn flags_is_empty_guard_and_respects_suppression() {
    let source = r#"
        #![allow(unused)]
        fn inner(data: &[u8]) -> Result<u8, &'static str> {
            if data.is_empty() {
                return Err("empty");
            }
            Ok(data[0])
        }

        fn suppressed(data: &[u8]) -> Result<u8, &'static str> {
            // shapelint: allow(redundant-private-guard) intentional defense
            if data.is_empty() {
                return Err("empty");
            }
            Ok(data[0])
        }

        pub fn entry(data: &[u8]) -> Result<u8, &'static str> {
            if data.is_empty() {
                return Err("empty");
            }
            let _ = suppressed(data)?;
            inner(data)
        }
    "#;
    let diagnostics = findings(source);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert!(diagnostics[0].message.contains("inner"));
}
