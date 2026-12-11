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
        .filter(|finding| finding.rule == "correlated-option-field")
        .collect()
}

#[test]
fn flags_sibling_is_empty_error_check_in_none_match_arm() {
    let source = r#"
        #![allow(unused)]
        pub struct Pages { count: usize }

        pub struct Merge {
            pages: Option<Pages>,
            page_data: Vec<u8>,
        }

        impl Merge {
            pub fn finish(&self) -> Result<usize, &'static str> {
                match self.pages.as_ref() {
                    Some(pages) => Ok(pages.count),
                    None => {
                        if !self.page_data.is_empty() {
                            return Err("orphan page data");
                        }
                        Ok(0)
                    }
                }
            }
        }
    "#;
    let diagnostics = findings(source);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert!(
        diagnostics[0].message.contains("Merge::page_data"),
        "{}",
        diagnostics[0].message
    );
    assert!(
        diagnostics[0].message.contains("Merge::pages"),
        "{}",
        diagnostics[0].message
    );
}

#[test]
fn flags_let_else_and_is_none_checks() {
    let source = r#"
        #![allow(unused)]
        pub struct Batch {
            header: Option<u32>,
            items: Vec<u8>,
        }

        impl Batch {
            pub fn decode(&self) -> Result<u32, &'static str> {
                let Some(header) = self.header else {
                    if self.items.len() > 0 {
                        return Err("items without header");
                    }
                    return Ok(0);
                };
                Ok(header)
            }

            pub fn check(&self) {
                if self.header.is_none() {
                    if !self.items.is_empty() {
                        panic!("invariant broken");
                    }
                }
            }
        }
    "#;
    let diagnostics = findings(source);
    assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
}

#[test]
fn ignores_normal_fallback_and_different_struct_and_suppression() {
    let source = r#"
        #![allow(unused)]
        pub struct Fallback {
            cached: Option<usize>,
            items: Vec<u8>,
        }

        impl Fallback {
            pub fn count(&self, other: &Fallback) -> Result<usize, &'static str> {
                match self.cached {
                    Some(n) => Ok(n),
                    None => {
                        if self.items.is_empty() {
                            return Ok(0);
                        }
                        if !other.items.is_empty() {
                            return Err("different receiver");
                        }
                        Ok(self.items.len())
                    }
                }
            }

            pub fn suppressed(&self) -> Result<(), &'static str> {
                match self.cached {
                    Some(_) => Ok(()),
                    None => {
                        // shapelint: allow(correlated-option-field) intentional
                        if !self.items.is_empty() {
                            return Err("bad");
                        }
                        Ok(())
                    }
                }
            }
        }
    "#;
    assert!(findings(source).is_empty());
}
