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
fn destructive_take_on_retry_flags_unrestored_mem_take_and_ignores_restored() {
    let source = r#"
        #![allow(unused)]
        pub struct Upload {
            opts: Option<u32>,
        }

        fn send(_opts: Option<u32>) -> Result<(), &'static str> {
            Err("transient")
        }

        impl Upload {
            pub fn bad_complete(&mut self) -> Result<(), &'static str> {
                let opts = std::mem::take(&mut self.opts);
                send(opts)?;
                Ok(())
            }

            pub fn good_restored(&mut self) -> Result<(), &'static str> {
                let opts = std::mem::take(&mut self.opts);
                if let Err(err) = send(opts) {
                    self.opts = opts;
                    return Err(err);
                }
                Ok(())
            }

            pub fn good_by_value(mut self) -> Result<(), &'static str> {
                let opts = std::mem::take(&mut self.opts);
                send(opts)?;
                Ok(())
            }
        }
    "#;
    let diagnostics = findings(source, "destructive-take-on-retry");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert!(diagnostics[0].message.contains("self.opts"));
}

#[test]
fn first_only_list_header_flags_if_match_get_and_ignores_presence_or_get_all() {
    let source = r#"
        #![allow(unused)]
        pub const IF_MATCH: &str = "if-match";
        pub const CONTENT_TYPE: &str = "content-type";

        pub struct HeaderMap;
        impl HeaderMap {
            pub fn get(&self, _name: &str) -> Option<&str> { None }
            pub fn remove(&mut self, _name: &str) -> Option<&str> { None }
            pub fn get_all(&self, _name: &str) -> Vec<&str> { Vec::new() }
        }

        pub fn bad_get(headers: &HeaderMap) -> Option<&str> {
            headers.get(IF_MATCH)
        }

        pub fn bad_remove(headers: &mut HeaderMap) -> Option<&str> {
            headers.remove("If-None-Match")
        }

        pub fn good_presence(headers: &HeaderMap) -> bool {
            headers.get(IF_MATCH).is_some()
        }

        pub fn good_get_all(headers: &HeaderMap) -> Vec<&str> {
            headers.get_all(IF_MATCH)
        }

        pub fn good_single_header(headers: &HeaderMap) -> Option<&str> {
            headers.get(CONTENT_TYPE)
        }
    "#;
    let diagnostics = findings(source, "first-only-list-header");
    assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
}

#[test]
fn unbounded_accept_error_retry_flags_tight_loop_and_ignores_classified_or_backed_off() {
    let source = r#"
        #![allow(unused)]
        use std::io;

        pub struct Listener;
        impl Listener {
            pub fn accept(&self) -> io::Result<()> { Ok(()) }
        }

        fn log(_err: &io::Error) {}
        fn sleep(_ms: u64) {}

        pub fn bad_spin(listener: &Listener) {
            loop {
                match listener.accept() {
                    Ok(()) => {}
                    Err(err) => {
                        log(&err);
                        continue;
                    }
                }
            }
        }

        pub fn good_classified(listener: &Listener) {
            loop {
                match listener.accept() {
                    Ok(()) => {}
                    Err(err) => match err.kind() {
                        io::ErrorKind::ConnectionAborted => continue,
                        _ => break,
                    },
                }
            }
        }

        pub fn good_backoff(listener: &Listener) {
            loop {
                match listener.accept() {
                    Ok(()) => {}
                    Err(err) => {
                        log(&err);
                        sleep(10);
                    }
                }
            }
        }
    "#;
    let diagnostics = findings(source, "unbounded-accept-error-retry");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
}

#[test]
fn ambient_input_in_simulation_flags_system_time_reachable_from_sim_entry() {
    let source = r#"
        #![allow(unused)]
        use std::time::SystemTime;

        fn allocate_incarnation() -> SystemTime {
            SystemTime::now()
        }

        pub fn run_simulation() -> SystemTime {
            allocate_incarnation()
        }

        pub fn production_only() -> SystemTime {
            SystemTime::now()
        }
    "#;
    let diagnostics = findings(source, "ambient-input-in-simulation");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert!(diagnostics[0].message.contains("SystemTime::now"));
    assert!(diagnostics[0].message.contains("run_simulation"));
}
