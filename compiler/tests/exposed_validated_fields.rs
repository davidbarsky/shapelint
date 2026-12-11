#![feature(rustc_private)]

mod support;

use std::ops::Range;

use serde::Deserialize;

#[derive(Debug, Deserialize)]
struct Diagnostic {
    rule: String,
    message: String,
    primary: Label,
}

#[derive(Debug, Deserialize)]
struct Label {
    span: Range<usize>,
}

fn findings(text: &str) -> Vec<Diagnostic> {
    support::analyze(text, &[])
        .expect("analyze fixture")
        .lines()
        .map(|line| serde_json::from_str::<Diagnostic>(line).expect("diagnostic"))
        .filter(|finding| finding.rule == "exposed-validated-field")
        .collect()
}

#[test]
fn flags_pub_field_validated_in_try_new_and_ignores_unvalidated_pub_field() {
    let source = r#"
        #![allow(unused)]
        pub struct Integrity {
            pub len: u64,
            pub hash: u64,
        }

        impl Integrity {
            pub fn try_new(len: u64, hash: u64) -> Result<Self, &'static str> {
                if len == 0 {
                    return Err("empty");
                }
                Ok(Self { len, hash })
            }
        }
    "#;
    let diagnostics = findings(source);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert!(
        diagnostics[0].message.contains("Integrity::len"),
        "{}",
        diagnostics[0].message
    );
    assert!(
        source[diagnostics[0].primary.span.clone()].contains("len"),
        "{}",
        &source[diagnostics[0].primary.span.clone()]
    );
}

#[test]
fn flags_pub_fields_validated_in_try_from() {
    let source = r#"
        #![allow(unused)]
        pub struct Range {
            pub min: u32,
            pub max: u32,
        }

        impl TryFrom<(u32, u32)> for Range {
            type Error = &'static str;

            fn try_from(bounds: (u32, u32)) -> Result<Self, Self::Error> {
                let (min, max) = bounds;
                if min > max {
                    return Err("inverted");
                }
                Ok(Self { min, max })
            }
        }
    "#;
    let diagnostics = findings(source);
    assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
    assert!(diagnostics.iter().any(|d| d.message.contains("Range::min")));
    assert!(diagnostics.iter().any(|d| d.message.contains("Range::max")));
}

#[test]
fn ignores_private_fields_and_infallible_constructors() {
    let source = r#"
        #![allow(unused)]
        pub struct Safe {
            len: u64,
        }

        impl Safe {
            pub fn try_new(len: u64) -> Result<Self, &'static str> {
                if len == 0 {
                    return Err("empty");
                }
                Ok(Self { len })
            }
        }

        pub struct Dto {
            pub len: u64,
        }

        impl Dto {
            pub fn new(len: u64) -> Self {
                Self { len }
            }
        }
    "#;
    assert!(findings(source).is_empty());
}

#[test]
fn flags_pub_crate_field_in_submodule_and_respects_suppression() {
    let source = r#"
        #![allow(unused)]
        mod inner {
            pub(crate) struct Token {
                pub(crate) id: u64,
                // shapelint: allow(exposed-validated-field) intentional test exposure
                pub(crate) epoch: u64,
            }

            impl Token {
                pub(crate) fn try_new(id: u64, epoch: u64) -> Option<Self> {
                    if id == 0 || epoch == 0 {
                        return None;
                    }
                    Some(Self { id, epoch })
                }
            }
        }
    "#;
    let diagnostics = findings(source);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert!(diagnostics[0].message.contains("Token::id"));
}
