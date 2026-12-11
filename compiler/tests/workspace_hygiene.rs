#![feature(rustc_private)]

use std::fs;
use std::process::Command;

use serde::Deserialize;

#[derive(Debug, Deserialize)]
struct Diagnostic {
    rule: String,
    message: String,
}

#[test]
fn flags_uncompiled_rust_source_and_orphan_regression_fixture() {
    let dir = tempfile::tempdir().expect("tempdir");
    let src = dir.path().join("src");
    let regressions = src.join("regressions");
    fs::create_dir_all(&regressions).expect("create dirs");

    fs::write(
        src.join("lib.rs"),
        r#"
            #![allow(unused)]
            mod compiled;
            pub fn existing_test() {}
        "#,
    )
    .expect("write lib.rs");
    fs::write(
        src.join("main.rs"),
        r#"
            mod cli_only;
            fn main() {}
        "#,
    )
    .expect("write main.rs");
    fs::create_dir_all(src.join("cli_only")).expect("create cli_only dir");
    fs::write(src.join("cli_only.rs"), "mod sub;\n").expect("write cli_only.rs");
    fs::write(src.join("cli_only").join("sub.rs"), "pub fn helper() {}\n")
        .expect("write cli_only/sub.rs");
    fs::write(src.join("compiled.rs"), "pub fn ok() {}\n").expect("write compiled.rs");
    fs::write(src.join("orphan.rs"), "pub fn never_compiled() {}\n").expect("write orphan.rs");
    fs::write(regressions.join("existing_test.json"), "{}\n").expect("write matched fixture");
    fs::write(regressions.join("renamed_missing_test.json"), "{}\n")
        .expect("write orphan fixture");

    let output = Command::new(env!("CARGO_BIN_EXE_shapelint-driver"))
        .args([
            "--format=json",
            "--crate-type=lib",
            "--edition=2024",
            "--emit=metadata",
        ])
        .arg("--out-dir")
        .arg(dir.path())
        .arg(src.join("lib.rs"))
        .output()
        .expect("run shapelint-driver");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).expect("utf8");
    let diagnostics: Vec<Diagnostic> = stdout
        .lines()
        .map(|line| serde_json::from_str::<Diagnostic>(line).expect("diagnostic"))
        .collect();

    let uncompiled: Vec<_> = diagnostics
        .iter()
        .filter(|d| d.rule == "uncompiled-rust-source")
        .collect();
    assert_eq!(uncompiled.len(), 1, "{uncompiled:?}");
    assert!(uncompiled[0].message.contains("orphan.rs"));

    let orphan_fixtures: Vec<_> = diagnostics
        .iter()
        .filter(|d| d.rule == "orphan-regression-fixture")
        .collect();
    assert_eq!(orphan_fixtures.len(), 1, "{orphan_fixtures:?}");
    assert!(orphan_fixtures[0].message.contains("renamed_missing_test.json"));
}
