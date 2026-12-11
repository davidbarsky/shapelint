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
fn correctness_rules_fire_on_real_patterns() {
    let source = r#"
        #![allow(unused)]
        use std::collections::HashMap;

        pub struct ForeignWrapper(u32);
        impl From<&str> for ForeignWrapper {
            fn from(s: &str) -> Self {
                Self(s.parse().expect("valid"))
            }
        }

        pub enum MultiErr { A, B }
        pub fn bad_map_err(r: Result<u32, MultiErr>) -> Result<u32, &'static str> {
            r.map_err(|_| "collapsed")
        }

        pub trait ConfigStore {
            fn load_routes(&self) -> Result<Vec<u32>, &'static str> {
                Ok(Vec::new())
            }
        }

        pub struct Settings {
            pub max_accepts: usize,
        }
        pub fn bad_zero_repair(s: &Settings) -> usize {
            s.max_accepts.max(1)
        }

        const LIMIT: u64 = 1024;
        pub fn bad_const_cast() -> u32 {
            LIMIT as u32
        }

        pub enum LocalKind { A, B, C }
        pub fn bad_wildcard(k: LocalKind) -> u32 {
            match k {
                LocalKind::A => 1,
                LocalKind::B => 2,
                _ => 3,
            }
        }

        pub enum BigNode { A, B, C, D, E }
        pub fn good_projection(n: BigNode) -> Option<u32> {
            match n {
                BigNode::A => Some(1),
                _ => None,
            }
        }

        pub enum InnerVal { Origin(u32), Other }
        pub enum WrappedVal { Direct(InnerVal), Negated(InnerVal) }
        pub fn good_refutable_subpattern(v: WrappedVal) -> u32 {
            match v {
                WrappedVal::Direct(InnerVal::Origin(x)) => x,
                _ => 0,
            }
        }

        pub fn good_fmt_map_err(r: Result<u32, MultiErr>) -> Result<u32, std::fmt::Error> {
            r.map_err(|_| std::fmt::Error)
        }

        pub fn good_max_cast() -> u128 {
            i128::MAX as u128
        }

        pub struct Guard {
            armed: bool,
        }
        impl Drop for Guard {
            fn drop(&mut self) {}
        }
        impl Guard {
            pub fn disarm(&mut self) { self.armed = false; }
        }
        pub fn bad_disarm(g: &mut Guard, fallible: Result<(), ()>) -> Result<(), ()> {
            g.disarm();
            fallible?;
            Ok(())
        }

        fn decode_frame(_b: &[u8]) -> Result<u32, &'static str> { Ok(1) }
        pub fn bad_ok_q(b: &[u8]) -> Option<u32> {
            let v = decode_frame(b).ok()?;
            Some(v)
        }

        pub enum Flag { On, Off }
        impl From<bool> for Flag {
            fn from(b: bool) -> Self { if b { Flag::On } else { Flag::Off } }
        }

        pub struct Tracker {
            active: HashMap<u32, u32>,
            retired: HashMap<u32, u32>,
        }
        impl Tracker {
            pub fn retire(&mut self, id: u32) {
                self.active.remove(&id);
                self.retired.insert(id, 1);
            }
        }

        pub fn parse_flag(s: &str) -> Option<Flag> {
            match s {
                "on" => Some(Flag::On),
                _ => None,
            }
        }

        fn serve() -> Result<(), &'static str> { Ok(()) }
        fn main() {
            serve();
        }
    "#;
    let found = rules(source);
    for expected in [
        "panicking-from-impl",
        "map-err-wildcard",
        "defaulted-persistence-load",
        "silent-zero-repair",
        "narrowing-as-cast-on-const",
        "wildcard-arm-on-local-enum",
        "bool-armed-drop-guard",
        "guard-disarmed-before-result",
        "ok-question-on-decode",
        "bool-roundtrip-enum",
        "mutually-exclusive-sibling-maps",
        "strict-wire-enum-parse",
        "bin-main-discards-server-result",
    ] {
        assert!(
            found.iter().any(|r| r == expected),
            "missing `{expected}` in {found:?}"
        );
    }
    assert_eq!(
        found.iter().filter(|r| *r == "wildcard-arm-on-local-enum").count(),
        1,
        "{found:?}"
    );
    assert_eq!(
        found.iter().filter(|r| *r == "map-err-wildcard").count(),
        1,
        "{found:?}"
    );
    assert_eq!(
        found.iter().filter(|r| *r == "narrowing-as-cast-on-const").count(),
        1,
        "{found:?}"
    );
}
