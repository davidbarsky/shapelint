//! Lint rules and optional compiler coverage diagnostics.

use serde::Serialize;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Kind {
    /// Identifies source evidence for the caller to interpret in context.
    Lint,
    /// Describes a limit of the compiler analysis when explicitly requested.
    AnalysisGap,
}

impl Kind {
    pub fn label(self) -> &'static str {
        match self {
            Kind::Lint => "lint",
            Kind::AnalysisGap => "analysis-gap",
        }
    }
}

/// Selects which rules to report or use for an exit-status gate.
///
/// [`Self::Lints`] includes every rule selected by [`Self::Mechanical`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RuleSet {
    Lints,
    Mechanical,
    AnalysisGaps,
}

impl RuleSet {
    pub fn select(self, rule: &Rule) -> Option<&Rule> {
        match self {
            Self::Lints => (rule.kind() == Kind::Lint).then_some(rule),
            Self::Mechanical | Self::AnalysisGaps => (self == rule.set).then_some(rule),
        }
    }
}

pub struct Rule {
    pub id: &'static str,
    set: RuleSet,
    pub summary: &'static str,
}

impl Rule {
    pub fn kind(&self) -> Kind {
        match self.set {
            RuleSet::Lints | RuleSet::Mechanical => Kind::Lint,
            RuleSet::AnalysisGaps => Kind::AnalysisGap,
        }
    }
}

pub const RULES: &[Rule] = &[
    Rule {
        id: "module-cycle",
        set: RuleSet::Lints,
        summary: "sibling modules depend on one another through resolved item references (compiler driver)",
    },
    Rule {
        id: "tangle",
        set: RuleSet::Lints,
        summary: "types or free items depend on one another in a cycle (compiler driver only)",
    },
    Rule {
        id: "field-leak",
        set: RuleSet::Lints,
        summary: "code outside a type operates directly on its internal fields (compiler driver only)",
    },
    Rule {
        id: "forwarded-field",
        set: RuleSet::Lints,
        summary: "every call forwards the same field to a private function that uses it to decide how to handle another input (compiler driver only)",
    },
    Rule {
        id: "exposed-validated-field",
        set: RuleSet::Lints,
        summary: "a public field is validated by a fallible constructor, allowing post-construction mutation to violate the invariant (compiler driver only)",
    },
    Rule {
        id: "correlated-option-field",
        set: RuleSet::Lints,
        summary: "a None branch on an Option field checks emptiness of a sibling field as an invariant (compiler driver only)",
    },
    Rule {
        id: "redundant-private-guard",
        set: RuleSet::Lints,
        summary: "every caller of a module-private function already establishes its early-return guard (compiler driver only)",
    },
    Rule {
        id: "phase-bleed-variant",
        set: RuleSet::Lints,
        summary: "an enum variant from another lifecycle phase or inaccessible module is matched as unreachable or dead (compiler driver only)",
    },
    Rule {
        id: "unsupervised-spawn",
        set: RuleSet::Lints,
        summary: "spawned task handle is discarded without a lifecycle owner or shutdown join (compiler driver only)",
    },
    Rule {
        id: "watch-drop-skips-final-value",
        set: RuleSet::Lints,
        summary: "watch::Receiver::changed error path exits without reading the final published value (compiler driver only)",
    },
    Rule {
        id: "concurrent-try-drops-cleanup",
        set: RuleSet::Lints,
        summary: "try_for_each_concurrent or try_join_all can drop sibling futures before their async cleanup runs (compiler driver only)",
    },
    Rule {
        id: "unbounded-body-collect",
        set: RuleSet::Lints,
        summary: "stream or body is collected into memory without a size cap or dominating length check (compiler driver only)",
    },
    Rule {
        id: "biased-select-starvation",
        set: RuleSet::Lints,
        summary: "biased select! in a loop places a timer arm ahead of a channel or cancellation arm",
    },
    Rule {
        id: "io-logic-tangle",
        set: RuleSet::Lints,
        summary: "function interleaves multiple I/O or effect boundaries with high branching complexity (compiler driver only)",
    },
    Rule {
        id: "tangled-control-flow",
        set: RuleSet::Lints,
        summary: "function has non-linear cyclic control flow with nested loops or labeled jumps and dense branching (compiler driver only)",
    },
    Rule {
        id: "destructive-take-on-retry",
        set: RuleSet::Lints,
        summary: "mem::take on a receiver field before a fallible operation leaves the default in place on error (compiler driver only)",
    },
    Rule {
        id: "first-only-list-header",
        set: RuleSet::Lints,
        summary: "HeaderMap::get or remove reads only the first value of a multi-value conditional header (compiler driver only)",
    },
    Rule {
        id: "uncompiled-rust-source",
        set: RuleSet::Lints,
        summary: "handwritten .rs file under the crate source root is not compiled by any mod or include edge (compiler driver only)",
    },
    Rule {
        id: "orphan-regression-fixture",
        set: RuleSet::Lints,
        summary: "regression fixture file does not match any discovered test in the crate (compiler driver only)",
    },
    Rule {
        id: "unbounded-accept-error-retry",
        set: RuleSet::Lints,
        summary: "listener accept loop immediately retries catch-all errors without backoff or error-kind handling (compiler driver only)",
    },
    Rule {
        id: "ambient-input-in-simulation",
        set: RuleSet::Lints,
        summary: "wall-clock, PID, or OS randomness is reachable from a deterministic simulation entry point (compiler driver only)",
    },
    Rule {
        id: "correlated-state",
        set: RuleSet::Lints,
        summary: "constructed fields preserve an implication not encoded by their types",
    },
    Rule {
        id: "serialization-detour",
        set: RuleSet::Lints,
        summary: "typed data is serialized and reconstructed without crossing a boundary",
    },
    Rule {
        id: "unused-capability",
        set: RuleSet::Lints,
        summary: "all known callers supply the same parameter alternative",
    },
    Rule {
        id: "clone-only-to-borrow",
        set: RuleSet::Lints,
        summary: "a recognized clone only feeds shared read operations",
    },
    Rule {
        id: "discarded-validation",
        set: RuleSet::Lints,
        summary: "a validator establishes a condition that downstream code checks again",
    },
    Rule {
        id: "protocol-bypass",
        set: RuleSet::Lints,
        summary: "a path bypasses an explicitly declared resource protocol",
    },
    Rule {
        id: "test-only-production-path",
        set: RuleSet::Mechanical,
        summary: "test cfg or tests under src create a separate production path",
    },
    Rule {
        id: "unnecessary-fallibility",
        set: RuleSet::Lints,
        summary: "every modeled normal return is Ok (compiler driver only)",
    },
    Rule {
        id: "unnecessary-optionality",
        set: RuleSet::Lints,
        summary: "all callers of a private parameter supply the optional payload (compiler driver only)",
    },
    Rule {
        id: "invalidated-validation",
        set: RuleSet::Lints,
        summary: "a mutation invalidates a consumer guarantee (compiler driver only)",
    },
    Rule {
        id: "duplicated-state",
        set: RuleSet::Lints,
        summary: "private fields encode the same state (compiler driver only)",
    },
    Rule {
        id: "loop-invariant-check",
        set: RuleSet::Lints,
        summary: "a loop repeats a check with unchanged inputs (compiler driver only)",
    },
    Rule {
        id: "equivalent-implementation",
        set: RuleSet::Lints,
        summary: "pure acyclic implementations have equivalent typed results (compiler driver only)",
    },
    Rule {
        id: "redundant-check",
        set: RuleSet::Lints,
        summary: "incoming facts already determine a source check's outcome (compiler driver only)",
    },
    Rule {
        id: "invalid-state-use",
        set: RuleSet::Lints,
        summary: "known values violate a consumer precondition (compiler driver only)",
    },
    Rule {
        id: "unencoded-precondition",
        set: RuleSet::Lints,
        summary: "public fields permit a consumer-precondition violation (compiler driver only)",
    },
    Rule {
        id: "unproven-precondition",
        set: RuleSet::AnalysisGaps,
        summary: "an unresolved requirement, shown with --show-analysis-gaps (compiler driver only)",
    },
    Rule {
        id: "analysis-incomplete",
        set: RuleSet::AnalysisGaps,
        summary: "an unsupported check, shown with --show-analysis-gaps (compiler driver only)",
    },
    Rule {
        id: "duplicate-control-flow",
        set: RuleSet::Lints,
        summary: "regions have matching typed early MIR (compiler driver only)",
    },
    Rule {
        id: "invalid-variant-access",
        set: RuleSet::Lints,
        summary: "variant extraction conflicts with incoming MIR facts (compiler driver only)",
    },
    Rule {
        id: "unencoded-state-invariant",
        set: RuleSet::Lints,
        summary: "a sibling-field guard does not prove a required variant (compiler driver only)",
    },
    Rule {
        id: "inconsistent-state-construction",
        set: RuleSet::Lints,
        summary: "returned fields contradict an inferred consumer invariant (compiler driver only)",
    },
    // Derived from the review packet (C01–C27).
    Rule {
        id: "shallow-helper",
        set: RuleSet::Lints,
        summary: "function body is one small expression with no branching (C15, C21, C22)",
    },
    Rule {
        id: "check-passthrough",
        set: RuleSet::Lints,
        summary: "fallible check that returns Ok(()) or its own inputs: parse, don't validate (C05, C16, C17, C25, C26)",
    },
    Rule {
        id: "option-plumbing",
        set: RuleSet::Lints,
        summary: "Option and its type arguments recur in a signature or absence flows through a call chain (C17, C18, C19)",
    },
    Rule {
        id: "json-in-domain",
        set: RuleSet::Lints,
        summary: "generic JSON imported, stored, returned, or constructed outside a boundary",
    },
    Rule {
        id: "config-bag",
        set: RuleSet::Lints,
        summary: "deserialized config re-parsed at use time, or a flattened String map (C03, C04)",
    },
    Rule {
        id: "unit-fields",
        set: RuleSet::Lints,
        summary: "field names share a stem and use different unit suffixes (C14)",
    },
    Rule {
        id: "identity-string",
        set: RuleSet::Lints,
        summary: "identity-like names (topic, source, destination, *_id) typed as strings (C09)",
    },
    Rule {
        id: "byte-format",
        set: RuleSet::Lints,
        summary: "byte format hand-assembled from to_*_bytes() and concat() (C27)",
    },
    Rule {
        id: "optional-state",
        set: RuleSet::Lints,
        summary: "methods re-prove that an Option field is Some (C13)",
    },
    Rule {
        id: "blocking-rationale",
        set: RuleSet::Lints,
        summary: "spawn_blocking without a comment naming what blocks (C10)",
    },
    Rule {
        id: "duration-comment",
        set: RuleSet::Mechanical,
        summary: "large duration literal in config without a human-unit comment (C06)",
    },
    Rule {
        id: "mapped-srcs",
        set: RuleSet::Mechanical,
        summary: "mapped_srcs in a Buck/Bazel file (C07)",
    },
    // Google Rust style guide, mechanical subset.
    Rule {
        id: "for-chain",
        set: RuleSet::Mechanical,
        summary: "iterator chain in a for-loop header, or for_each (Google)",
    },
    Rule {
        id: "tuple-return",
        set: RuleSet::Lints,
        summary: "tuple return type or wide tuple destructuring: prefer named fields (Google)",
    },
    Rule {
        id: "std-trait-fn",
        set: RuleSet::Mechanical,
        summary: "a free parse_* function accepts text and returns Result or Option (Google)",
    },
    Rule {
        id: "glob-import",
        set: RuleSet::Mechanical,
        summary: "glob import outside the allowed cases (Google)",
    },
    Rule {
        id: "import-alias",
        set: RuleSet::Mechanical,
        summary: "named use-import alias: use qualified paths instead",
    },
    Rule {
        id: "super-path",
        set: RuleSet::Mechanical,
        summary: "super outside use super::* in tests: use crate-qualified paths",
    },
    Rule {
        id: "matches-macro",
        set: RuleSet::Mechanical,
        summary: "matches! hides variant handling: use explicit patterns",
    },
    Rule {
        id: "option-result-predicate",
        set: RuleSet::Lints,
        summary: "a branch tests a variant and immediately extracts it from the same local (compiler driver only)",
    },
    Rule {
        id: "boolean-state",
        set: RuleSet::Lints,
        summary: "domain state expressed as boolean fields, parameters, or returns",
    },
    Rule {
        id: "error-erasure",
        set: RuleSet::Lints,
        summary: "fallible result discarded instead of preserving the error",
    },
    Rule {
        id: "silent-default",
        set: RuleSet::Lints,
        summary: "an error is replaced by a successful fallback of the same Result type (compiler driver only)",
    },
    Rule {
        id: "implicit-dependency",
        set: RuleSet::Lints,
        summary: "thread/task-local or global mutable context hides a dependency",
    },
    Rule {
        id: "conversion-trait",
        set: RuleSet::Lints,
        summary: "bespoke representation conversion resembles a standard trait",
    },
    Rule {
        id: "single-impl-trait",
        set: RuleSet::Lints,
        summary: "trait has only one implementation in the supplied sources",
    },
    Rule {
        id: "parallel-api",
        set: RuleSet::Lints,
        summary: "entry points with related names appear in the same scope",
    },
    Rule {
        id: "collection-choice",
        set: RuleSet::Lints,
        summary: "a collection path names BTreeMap or BTreeSet",
    },
    Rule {
        id: "literal-test-cases",
        set: RuleSet::Lints,
        summary: "test loops over fixed cases instead of reporting each case separately",
    },
    Rule {
        id: "primitive-test-actions",
        set: RuleSet::Lints,
        summary: "primitive random draws are decoded into domain actions",
    },
    Rule {
        id: "hegel-local-case-budget",
        set: RuleSet::Mechanical,
        summary: "Hegel test attribute overrides the local case budget",
    },
    Rule {
        id: "arbitrary-bound",
        set: RuleSet::Lints,
        summary: "literal bound lacks a named domain or resource constraint",
    },
    Rule {
        id: "hegel-scattered-draws",
        set: RuleSet::Lints,
        summary: "Hegel test draws separate inputs instead of one typed case",
    },
    Rule {
        id: "hegel-input-branch",
        set: RuleSet::Lints,
        summary: "test branches with if on a generated input",
    },
    Rule {
        id: "hegel-assume",
        set: RuleSet::Lints,
        summary: "Hegel assumption discards inputs instead of constructing the domain",
    },
    Rule {
        id: "hegel-generator-filter",
        set: RuleSet::Lints,
        summary: "generator filtering may work against shrinking and discard useful inputs",
    },
    Rule {
        id: "hegel-random-operation",
        set: RuleSet::Lints,
        summary: "applying a generated operation makes additional random choices",
    },
    Rule {
        id: "hegel-fixed-seed",
        set: RuleSet::Mechanical,
        summary: "Hegel test configures a local seed or derandomization policy",
    },
    Rule {
        id: "hegel-health-check",
        set: RuleSet::Lints,
        summary: "health-check suppression needs measurement or generator redesign",
    },
    Rule {
        id: "hegel-sampled-invariant",
        set: RuleSet::Lints,
        summary: "sampled invariant may miss a safety violation between steps",
    },
    Rule {
        id: "hegel-rule-weight",
        set: RuleSet::Lints,
        summary: "manual rule weighting changes the histories explored",
    },
    Rule {
        id: "hegel-early-exit",
        set: RuleSet::Lints,
        summary: "history stops observing the system after a rejected operation",
    },
    Rule {
        id: "redundant-comment",
        set: RuleSet::Lints,
        summary: "comment restates adjacent code or carries TODO/section scaffolding",
    },
    Rule {
        id: "compatibility-scaffolding",
        set: RuleSet::Lints,
        summary: "a call in a compatibility-named or deprecated function, a deprecated alias, or an alternate serialized field name",
    },
    Rule {
        id: "unknown-allow",
        set: RuleSet::Mechanical,
        summary: "`shapelint: allow(...)` names a rule that doesn't exist",
    },
];
