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
        .filter(|finding| finding.rule == "unbounded-body-collect")
        .collect()
}

#[test]
fn flags_unbounded_read_to_end_and_get_result_bytes() {
    let source = r#"
        #![allow(unused)]
        use std::io::Read;

        pub struct Meta {
            pub size: u64,
        }

        pub struct GetResult {
            pub meta: Meta,
        }

        impl GetResult {
            pub fn bytes(self) -> Vec<u8> {
                Vec::new()
            }
        }

        pub fn bad_reader<R: Read>(mut reader: R) -> std::io::Result<Vec<u8>> {
            let mut buf = Vec::new();
            reader.read_to_end(&mut buf)?;
            Ok(buf)
        }

        pub fn bad_get_result(res: GetResult) -> Vec<u8> {
            res.bytes()
        }

        pub fn good_taken<R: Read>(reader: R) -> std::io::Result<Vec<u8>> {
            let mut buf = Vec::new();
            reader.take(1024).read_to_end(&mut buf)?;
            Ok(buf)
        }

        pub fn good_guarded_get_result(res: GetResult) -> Result<Vec<u8>, &'static str> {
            if res.meta.size > 1024 {
                return Err("too large");
            }
            Ok(res.bytes())
        }

        pub fn good_in_memory_slice(mut data: &[u8]) -> std::io::Result<Vec<u8>> {
            let mut buf = Vec::new();
            data.read_to_end(&mut buf)?;
            Ok(buf)
        }
    "#;
    let diagnostics = findings(source);
    assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
    assert!(diagnostics.iter().any(|d| d.message.contains("read_to_end")));
    assert!(
        diagnostics
            .iter()
            .any(|d| d.message.contains("GetResult::bytes"))
    );
}
