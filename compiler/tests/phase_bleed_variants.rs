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
        .filter(|finding| finding.rule == "phase-bleed-variant")
        .collect()
}

#[test]
fn flags_unreachable_arm_on_private_enum_variant_constructed_in_another_phase() {
    let source = r#"
        #![allow(unused)]
        enum Maintenance {
            Running,
            Stopping,
        }

        fn stop() -> Maintenance {
            Maintenance::Stopping
        }

        fn run_step(state: Maintenance) -> u32 {
            match state {
                Maintenance::Running => 1,
                Maintenance::Stopping => unreachable!(),
            }
        }
    "#;
    let diagnostics = findings(source);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert!(
        diagnostics[0].message.contains("Maintenance::Stopping"),
        "{}",
        diagnostics[0].message
    );
}

#[test]
fn flags_match_arm_with_inaccessible_payload_type() {
    let source = r#"
        #![allow(unused)]
        mod teardown {
            mod private {
                pub struct SecretToken;
            }

            pub(crate) enum Phase {
                Active(u32),
                Draining(private::SecretToken),
            }

            pub(crate) fn drain() -> Phase {
                Phase::Draining(private::SecretToken)
            }
        }

        fn work(phase: teardown::Phase) -> u32 {
            match phase {
                teardown::Phase::Active(n) => n,
                teardown::Phase::Draining(_) => 0,
            }
        }
    "#;
    let diagnostics = findings(source);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert!(
        diagnostics[0].message.contains("Phase::Draining"),
        "{}",
        diagnostics[0].message
    );
}

#[test]
fn ignores_public_enum_and_normal_error_handling_and_suppression() {
    let source = r#"
        #![allow(unused)]
        pub enum PublicPhase {
            Ready,
            Closed,
        }

        pub fn close() -> PublicPhase {
            PublicPhase::Closed
        }

        pub fn handle_public(phase: PublicPhase) -> u32 {
            match phase {
                PublicPhase::Ready => 1,
                PublicPhase::Closed => unreachable!(),
            }
        }

        enum Status {
            Pending,
            Failed,
        }

        fn mark_failed() -> Status {
            Status::Failed
        }

        fn commit(status: Status) -> Result<(), &'static str> {
            match status {
                Status::Pending => Ok(()),
                Status::Failed => Err("already failed"),
            }
        }

        fn suppressed(status: Status) -> u32 {
            match status {
                Status::Pending => 1,
                // shapelint: allow(phase-bleed-variant) intentional
                Status::Failed => unreachable!(),
            }
        }

        mod reexported {
            mod inner {
                pub struct ExportedToken;
                pub(crate) struct CrateToken;
            }

            pub use inner::ExportedToken;
            pub(crate) use inner::CrateToken;

            pub(crate) enum Kind {
                A(ExportedToken),
                B(CrateToken),
            }

            pub(crate) fn make() -> Kind {
                Kind::A(ExportedToken)
            }
        }

        fn handle_reexported(kind: reexported::Kind) -> u32 {
            match kind {
                reexported::Kind::A(_) => 1,
                reexported::Kind::B(_) => 2,
            }
        }
    "#;
    assert!(findings(source).is_empty());
}
