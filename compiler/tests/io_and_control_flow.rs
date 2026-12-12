#![feature(rustc_private)]

mod support;

use serde::Deserialize;

#[derive(Debug, Deserialize)]
struct Diagnostic {
    rule: String,
    message: String,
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
fn io_logic_tangle_flags_sync_and_async_io_but_allows_pure_and_in_memory_code() {
    let source = r#"
        #![allow(unused)]
        use std::io::Write;

        async fn step(x: u32) -> u32 { x + 1 }

        pub async fn async_tangled(mut x: u32) -> u32 {
            x = step(x).await;
            if x == 1 { x += 1; }
            if x == 2 { x += 1; }
            if x == 3 { x += 1; }
            if x == 4 { x += 1; }
            if x == 5 { x += 1; }
            x = step(x).await;
            if x == 6 { x += 1; }
            if x == 7 { x += 1; }
            if x == 8 { x += 1; }
            if x == 9 { x += 1; }
            if x == 10 { x += 1; }
            x = step(x).await;
            if x == 11 { x += 1; }
            if x == 12 { x += 1; }
            if x == 13 { x += 1; }
            if x == 14 { x += 1; }
            if x == 15 { x += 1; }
            x
        }

        pub fn sync_fs_tangled(path: &std::path::Path, mut x: u32) -> std::io::Result<u32> {
            let _ = std::fs::read_to_string(path)?;
            if x == 1 { x += 1; }
            if x == 2 { x += 1; }
            if x == 3 { x += 1; }
            if x == 4 { x += 1; }
            if x == 5 { x += 1; }
            std::fs::write(path, "a")?;
            if x == 6 { x += 1; }
            if x == 7 { x += 1; }
            if x == 8 { x += 1; }
            if x == 9 { x += 1; }
            if x == 10 { x += 1; }
            std::fs::remove_file(path)?;
            if x == 11 { x += 1; }
            if x == 12 { x += 1; }
            if x == 13 { x += 1; }
            if x == 14 { x += 1; }
            if x == 15 { x += 1; }
            Ok(x)
        }

        pub fn in_memory_codec(mut x: u32) -> std::io::Result<Vec<u8>> {
            let mut out = Vec::new();
            out.write_all(&[1])?;
            if x == 1 { x += 1; }
            if x == 2 { x += 1; }
            if x == 3 { x += 1; }
            if x == 4 { x += 1; }
            if x == 5 { x += 1; }
            out.write_all(&[2])?;
            if x == 6 { x += 1; }
            if x == 7 { x += 1; }
            if x == 8 { x += 1; }
            if x == 9 { x += 1; }
            if x == 10 { x += 1; }
            out.write_all(&[3])?;
            if x == 11 { x += 1; }
            if x == 12 { x += 1; }
            if x == 13 { x += 1; }
            if x == 14 { x += 1; }
            if x == 15 { x += 1; }
            Ok(out)
        }

        pub async fn thin_shell(mut x: u32) -> u32 {
            x = step(x).await;
            x = step(x).await;
            x = step(x).await;
            if x > 0 { x } else { 0 }
        }
    "#;
    let diagnostics = findings(source, "io-logic-tangle");
    assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
    assert!(diagnostics.iter().all(|d| d.message.contains("3 I/O")));
}

#[test]
fn tangled_control_flow_flags_labeled_and_nested_jump_loops_not_flat_matches() {
    let source = r#"
        #![allow(unused)]

        pub fn labeled_spaghetti(mut x: u32) -> u32 {
            'outer: loop {
                if x == 1 { x += 1; }
                if x == 2 { x += 1; }
                if x == 3 { x += 1; }
                if x == 4 { x += 1; }
                if x == 5 { x += 1; }
                loop {
                    if x == 6 { x += 1; continue 'outer; }
                    if x == 7 { x += 1; }
                    if x == 8 { x += 1; }
                    if x == 9 { x += 1; }
                    if x == 10 { break 'outer; }
                    x += 1;
                }
            }
            x
        }

        pub fn nested_jump_tangle(mut x: u32) -> u32 {
            while x < 100 {
                if x == 1 { x += 1; continue; }
                if x == 2 { x += 1; }
                if x == 3 { x += 1; }
                if x == 4 { x += 1; }
                if x == 5 { x += 1; }
                if x == 6 { x += 1; }
                if x == 7 { x += 1; }
                while x < 50 {
                    if x == 8 { x += 1; continue; }
                    if x == 9 { x += 1; }
                    if x == 10 { x += 1; }
                    if x == 11 { x += 1; }
                    if x == 12 { x += 1; }
                    if x == 13 { x += 1; }
                    if x == 14 { break; }
                    x += 1;
                }
                x += 1;
            }
            x
        }

        pub fn flat_match_tree(x: u32) -> u32 {
            match x {
                0 => 1, 1 => 2, 2 => 3, 3 => 4, 4 => 5,
                5 => 6, 6 => 7, 7 => 8, 8 => 9, 9 => 10,
                10 => 11, 11 => 12, 12 => 13, 13 => 14, 14 => 15,
                15 => 16, 16 => 17, 17 => 18, 18 => 19, _ => 20,
            }
        }

        pub fn simple_nested_grid(rows: &[&[u32]]) -> u32 {
            let mut sum = 0;
            for row in rows {
                for &cell in *row {
                    if cell > 0 {
                        sum += cell;
                    }
                }
            }
            sum
        }
    "#;
    let diagnostics = findings(source, "tangled-control-flow");
    assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
    assert!(diagnostics.iter().any(|d| d.message.contains("labeled jump")));
    assert!(diagnostics.iter().any(|d| d.message.contains("loop jumps")));
}
