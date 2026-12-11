use crate::diagnostic::{Report, Sink};
use crate::suppress;
use crate::{Config, Finding, Related, SourceInput, Span};

pub struct CompilerFinding {
    pub item: String,
    pub item_span: Span,
    pub span: Span,
    pub evidence: CompilerEvidence,
}

#[derive(Clone, Copy)]
pub enum CheckOutcome {
    AlwaysTrue,
    AlwaysFalse,
}

impl std::fmt::Display for CheckOutcome {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::AlwaysTrue => "always true",
            Self::AlwaysFalse => "always false",
        })
    }
}

pub enum CompilerEvidence {
    ModuleCycle {
        members: Vec<String>,
        first_edge: String,
        return_path: Vec<Related>,
    },
    Tangle {
        members: Vec<String>,
        first_edge: String,
        return_path: Vec<Related>,
    },
    FieldLeak {
        field: String,
        access: String,
        other_accesses: Vec<Related>,
    },
    ForwardedField {
        callee: String,
        owner: String,
        field: String,
        call_count: usize,
        decision: Related,
        other_calls: Vec<Related>,
    },
    ExposedValidatedField {
        owner: String,
        field: String,
        constructor: String,
        validation: Related,
    },
    CorrelatedOptionField {
        owner: String,
        option_field: String,
        sibling_field: String,
        fields: Vec<Related>,
    },
    RedundantPrivateGuard {
        callee: String,
        call_count: usize,
        callers: Vec<Related>,
    },
    PhaseBleedVariant {
        owner: String,
        variant: String,
        reason: String,
        constructors: Vec<Related>,
    },
    UnsupervisedSpawn {
        call: String,
    },
    WatchDropSkipsFinalValue,
    ConcurrentTryDropsCleanup {
        combinator: String,
        cleanup: Related,
    },
    UnboundedBodyCollect {
        method: String,
    },
    IoLogicTangle {
        io_ops: usize,
        branches: usize,
    },
    TangledControlFlow {
        max_loop_depth: usize,
        loop_jumps: usize,
        labeled_jumps: usize,
        loop_branches: usize,
    },
    DestructiveTakeOnRetry {
        field: String,
        fallible: Related,
    },
    FirstOnlyListHeader {
        header: String,
        method: String,
    },
    UncompiledRustSource {
        path: String,
    },
    OrphanRegressionFixture {
        path: String,
    },
    UnboundedAcceptErrorRetry,
    AmbientInputInSimulation {
        api: String,
        entry: String,
    },
    PanickingFromImpl {
        source_ty: String,
    },
    MapErrWildcard {
        error_ty: String,
    },
    DefaultedPersistenceLoad {
        trait_name: String,
        method: String,
    },
    SilentZeroRepair {
        owner: String,
        field: String,
    },
    NarrowingAsCastOnConst {
        from_ty: String,
        to_ty: String,
    },
    WildcardArmOnLocalEnum {
        enum_name: String,
    },
    BoolArmedDropGuard {
        owner: String,
        field: String,
    },
    GuardDisarmedBeforeResult {
        method: String,
    },
    JoinHandleDetachedOnErrorPath,
    WorkerErrorMaskedByChannelClose,
    PoolConnHeldAcrossPoolAcquire,
    LockGuardOutlivesUseInArm {
        guard_ty: String,
    },
    SyncDbCallOnAsyncThread {
        method: String,
    },
    RusqliteUncachedStatement,
    ZipCompareWithoutLengthCheck,
    OkQuestionOnDecode {
        callee: String,
    },
    BinMainDiscardsServerResult {
        callee: String,
    },
    BoolRoundtripEnum {
        enum_name: String,
    },
    AmbientEntropyInProduction {
        api: String,
    },
    HashIterationInDeterministicPath {
        collection: String,
        entry: String,
    },
    MutuallyExclusiveSiblingMaps {
        owner: String,
        first: String,
        second: String,
    },
    SqlStatementInUnboundedLoop {
        method: String,
    },
    GateReadOutsideTransaction,
    SpawnBeforeCommitSideEffect {
        effect: String,
    },
    CacheInvalidationOrder,
    StrictWireEnumParse {
        enum_name: String,
    },
    LenOnlyResultAssert,
    OneSidedExpectedCheck,
    VacuousOracleSkip,
    StringMatchedErrorInTest {
        error_ty: String,
    },
    OptionBoundary {
        parameter: String,
        chain: Vec<Related>,
    },
    CorrelatedState {
        relation: String,
    },
    SerializationDetour {
        origin: Related,
    },
    UnusedCapability {
        parameter: String,
        supplied: String,
        callers: Vec<Related>,
    },
    BorrowedClone {
        uses: Vec<Related>,
    },
    DiscardedValidation {
        condition: String,
        origin: Related,
    },
    ProtocolBypass {
        protocol: String,
        origin: Related,
    },
    UnnecessaryFallibility,
    UnnecessaryOptionality {
        parameter: String,
        callers: Vec<Related>,
    },
    InvalidatedValidation {
        condition: String,
        mutation: Related,
    },
    DuplicatedState {
        relation: String,
    },
    LoopInvariantCheck {
        condition: String,
    },
    EquivalentImplementation {
        original: Related,
    },
    RedundantCheck {
        condition: String,
        outcome: CheckOutcome,
        established: String,
        origin: Option<Related>,
    },
    PayloadPredicate {
        method: String,
    },
    Fallback {
        method: String,
    },
    InvalidPrecondition {
        operation: String,
        requirement: String,
        origin: Option<Related>,
    },
    UnencodedPrecondition {
        owner: String,
        consumer: String,
        requirement: String,
        witness: String,
    },
    UnprovenPrecondition {
        explanation: String,
        operation: String,
        requirement: String,
        origin: Option<Related>,
    },
    AnalysisIncomplete {
        operation: String,
        origin: Related,
    },
    Duplicate {
        original: Related,
    },
    InvalidVariant {
        observed: String,
        required: String,
    },
    UnencodedInvariant {
        guard: String,
        required: String,
    },
    InconsistentConstruction {
        assumption: String,
        consumer: String,
    },
}

/// Applies source suppression and diagnostic policy to compiler evidence.
///
/// Both the item and primary spans must be valid UTF-8 byte ranges in `input`.
/// An invalid range returns [`crate::LintError::InvalidSpan`] even if a suppression
/// covers the finding.
pub fn lint_compiler(
    input: &SourceInput,
    config: &Config,
    findings: &[CompilerFinding],
) -> Result<Vec<Finding>, crate::LintError> {
    let suppressions = suppress::rust_suppressions(input)?;
    let mut sink = Sink::new(input, config, &suppressions);
    let label_sites = |mut report: Report, sites: &[Related]| {
        for site in sites {
            if site.input.name == input.name {
                report = report.label(site.label.span, &site.label.message);
            } else {
                report = report.related(site.clone());
            }
        }
        report
    };
    for CompilerFinding {
        item,
        item_span,
        span,
        evidence,
    } in findings
    {
        input
            .as_ref()
            .get(std::ops::Range::from(*span))
            .ok_or_else(|| crate::LintError::InvalidSpan {
                name: input.name.to_string(),
                span: *span,
            })?;
        let (rule, report) = match evidence {
            CompilerEvidence::ModuleCycle { members, first_edge, return_path } => {
                let report = Report::new(
                    format!("Sibling modules {} form a dependency cycle", members.join(", ")),
                    *span,
                    first_edge,
                ).help("Follow the labeled references to find the owner of the shared item. Move a dependency to that owner to break the cycle, or baseline the cycle if both directions are intentional.");
                ("module-cycle", label_sites(report, return_path))
            }
            CompilerEvidence::Tangle { members, first_edge, return_path } => {
                let report = Report::new(
                    format!("{} depend on one another in a cycle", members.join(", ")),
                    *span,
                    first_edge,
                ).help("Move the operation that needs both sides into one caller, or keep the items together if they form one abstraction.");
                ("tangle", label_sites(report, return_path))
            }
            CompilerEvidence::FieldLeak { field, access, other_accesses } => {
                let report = Report::new(
                    format!("code outside the owning type operates on `{field}`"),
                    *span,
                    access,
                ).help("Move the operation that needs this field onto its owning type.");
                ("field-leak", label_sites(report, other_accesses))
            }
            CompilerEvidence::ForwardedField { callee, owner, field, call_count, decision, other_calls } => {
                let calls = match call_count {
                    1 => format!("the only call to `{callee}` supplies"),
                    count => format!("all {count} calls to `{callee}` supply"),
                };
                let report = Report::new(
                    format!("{calls} `{owner}::{field}`"),
                    *span,
                    "forwarded unchanged",
                ).help(format!("Consider passing `&{owner}` to `{callee}` and reading `{field}` there."));
                let report = label_sites(report, std::slice::from_ref(decision));
                ("forwarded-field", label_sites(report, other_calls))
            }
            CompilerEvidence::ExposedValidatedField {
                owner,
                field,
                constructor,
                validation,
            } => {
                let report = Report::new(
                    format!("`{owner}::{field}` is exposed despite validation in `{constructor}`"),
                    *span,
                    "exposed field can be mutated after construction",
                )
                .help("Make the field private and expose a read-only accessor so callers cannot violate the constructor's invariant.");
                (
                    "exposed-validated-field",
                    label_sites(report, std::slice::from_ref(validation)),
                )
            }
            CompilerEvidence::CorrelatedOptionField {
                owner,
                option_field,
                sibling_field,
                fields,
            } => {
                let report = Report::new(
                    format!(
                        "`{owner}::{sibling_field}` is checked for emptiness when `{owner}::{option_field}` is `None`"
                    ),
                    *span,
                    "sibling invariant checked on `None`",
                )
                .help(format!(
                    "Pair `{option_field}` and `{sibling_field}` inside one `Option` (or an enum variant) so `{sibling_field}` cannot exist without `{option_field}`."
                ));
                ("correlated-option-field", label_sites(report, fields))
            }
            CompilerEvidence::RedundantPrivateGuard {
                callee,
                call_count,
                callers,
            } => {
                let calls = match call_count {
                    1 => "the only caller".to_owned(),
                    count => format!("all {count} callers"),
                };
                let report = Report::new(
                    format!("{calls} of `{callee}` already establish this guard"),
                    *span,
                    "redundant guard in module-private function",
                )
                .help("Remove the duplicate check (or encode the invariant in a validated type) so validation lives once at the boundary.");
                ("redundant-private-guard", label_sites(report, callers))
            }
            CompilerEvidence::PhaseBleedVariant {
                owner,
                variant,
                reason,
                constructors,
            } => {
                let report = Report::new(
                    format!("`{owner}::{variant}` bleeds into this match from another phase"),
                    *span,
                    reason,
                )
                .help("Split the phases into separate enums so this function only matches variants reachable in its phase.");
                ("phase-bleed-variant", label_sites(report, constructors))
            }
            CompilerEvidence::UnsupervisedSpawn { call } => (
                "unsupervised-spawn",
                Report::new(
                    format!("`{call}` discards its `JoinHandle` without a lifecycle owner"),
                    *span,
                    "handle dropped here",
                )
                .help("Track the task in a `JoinSet`, store the `JoinHandle` for graceful shutdown, or supervise panics explicitly."),
            ),
            CompilerEvidence::WatchDropSkipsFinalValue => (
                "watch-drop-skips-final-value",
                Report::new(
                    "`watch::Receiver::changed` error path exits without reading the final value",
                    *span,
                    "error path ignores last published state",
                )
                .help("Read `.borrow()` on `Err(_)` before concluding the sender closed, so a value published right before drop is not missed."),
            ),
            CompilerEvidence::ConcurrentTryDropsCleanup {
                combinator,
                cleanup,
            } => {
                let report = Report::new(
                    format!("`{combinator}` drops sibling futures on the first error, bypassing async cleanup"),
                    *span,
                    "fail-fast combinator cancels siblings on error",
                )
                .help("Drain sibling futures with `for_each_concurrent` or `join_all` and run explicit cleanup, or move cleanup into a synchronous Drop guard.");
                (
                    "concurrent-try-drops-cleanup",
                    label_sites(report, std::slice::from_ref(cleanup)),
                )
            }
            CompilerEvidence::UnboundedBodyCollect { method } => (
                "unbounded-body-collect",
                Report::new(
                    format!("`{method}` collects an unbounded stream into memory"),
                    *span,
                    "unbounded read into memory",
                )
                .help("Cap the stream with `.take(limit)` / `Limited` or validate a dominating size bound before collecting."),
            ),
            CompilerEvidence::IoLogicTangle { io_ops, branches } => (
                "io-logic-tangle",
                Report::new(
                    format!(
                        "function interleaves {io_ops} I/O operations with {branches} decision branches"
                    ),
                    *span,
                    "I/O orchestration tangled with branching logic",
                )
                .help("Extract the state machine or decision logic into a pure core, leaving the I/O shell thin."),
            ),
            CompilerEvidence::TangledControlFlow {
                max_loop_depth,
                loop_jumps,
                labeled_jumps,
                loop_branches,
            } => (
                "tangled-control-flow",
                Report::new(
                    if *labeled_jumps > 0 {
                        format!(
                            "function has tangled cyclic control flow ({loop_branches} branches in loops, {labeled_jumps} labeled jump(s), max loop depth {max_loop_depth})"
                        )
                    } else {
                        format!(
                            "function has tangled cyclic control flow ({loop_branches} branches in loops, {loop_jumps} loop jumps, max loop depth {max_loop_depth})"
                        )
                    },
                    *span,
                    "non-linear cyclic control flow",
                )
                .help("Flatten nested loops or labeled jumps into helper functions or an explicit state machine."),
            ),
            CompilerEvidence::DestructiveTakeOnRetry { field, fallible } => {
                let report = Report::new(
                    format!(
                        "`mem::take` clears `self.{field}` before a fallible operation without restoring it on error"
                    ),
                    *span,
                    "field cleared before fallible step",
                )
                .help("Borrow or clone before the fallible step, or restore the field on the error path so a retry does not observe the default value.");
                (
                    "destructive-take-on-retry",
                    label_sites(report, std::slice::from_ref(fallible)),
                )
            }
            CompilerEvidence::FirstOnlyListHeader { header, method } => (
                "first-only-list-header",
                Report::new(
                    format!("`HeaderMap::{method}` reads only the first `{header}` field line"),
                    *span,
                    "ignores subsequent header lines",
                )
                .help("Use `HeaderMap::get_all` so multiple header lines are combined rather than silently dropped."),
            ),
            CompilerEvidence::UncompiledRustSource { path } => (
                "uncompiled-rust-source",
                Report::new(
                    format!("`{path}` is present under the source root but not compiled by this crate"),
                    *span,
                    "crate root has no `mod` or `include!` edge to this file",
                )
                .help("Wire the file into the module tree or delete it so dead code and tests do not silently escape compilation."),
            ),
            CompilerEvidence::OrphanRegressionFixture { path } => (
                "orphan-regression-fixture",
                Report::new(
                    format!("regression fixture `{path}` does not match any test in this crate"),
                    *span,
                    "unreferenced regression fixture",
                )
                .help("Rename the fixture to match its test path or remove the stale fixture."),
            ),
            CompilerEvidence::UnboundedAcceptErrorRetry => (
                "unbounded-accept-error-retry",
                Report::new(
                    "listener `accept` loop immediately retries catch-all errors without backoff or error-kind handling",
                    *span,
                    "tight spin-retry on persistent accept error",
                )
                .help("Classify `io::ErrorKind` (transient connection reset vs resource exhaustion vs fatal) and back off on resource errors."),
            ),
            CompilerEvidence::AmbientInputInSimulation { api, entry } => (
                "ambient-input-in-simulation",
                Report::new(
                    format!("ambient `{api}` is reachable from deterministic simulation `{entry}`"),
                    *span,
                    "nondeterministic ambient input",
                )
                .help("Inject time, IDs, or seeded randomness from the simulation harness instead of reading host ambient state."),
            ),
            CompilerEvidence::PanickingFromImpl { source_ty } => (
                "panicking-from-impl",
                Report::new(
                    format!("`From<{source_ty}>` implementation can panic"),
                    *span,
                    "panicking path inside infallible `From`",
                )
                .help("Implement `TryFrom` instead of panicking in `From`."),
            ),
            CompilerEvidence::MapErrWildcard { error_ty } => (
                "map-err-wildcard",
                Report::new(
                    format!("`map_err(|_| ...)` collapses multi-variant error `{error_ty}`"),
                    *span,
                    "ignores distinct error variants",
                )
                .help("Match the error variants explicitly so fatal or simulated faults are not masked as routine errors."),
            ),
            CompilerEvidence::DefaultedPersistenceLoad { trait_name, method } => (
                "defaulted-persistence-load",
                Report::new(
                    format!("`{trait_name}::{method}` defaults to an empty `Ok` value"),
                    *span,
                    "empty default load implementation",
                )
                .help("Make the load method required on the trait so new store implementations cannot silently skip persisted state."),
            ),
            CompilerEvidence::SilentZeroRepair { owner, field } => (
                "silent-zero-repair",
                Report::new(
                    format!("`{owner}::{field}` is silently repaired with `.max(1)`"),
                    *span,
                    "silent zero clamp",
                )
                .help("Type the field as `NonZero*` so invalid zero values are rejected at the boundary."),
            ),
            CompilerEvidence::NarrowingAsCastOnConst { from_ty, to_ty } => (
                "narrowing-as-cast-on-const",
                Report::new(
                    format!("`as {to_ty}` on constant of type `{from_ty}` can silently truncate or wrap"),
                    *span,
                    "unchecked narrowing cast on constant",
                )
                .help("Use `TryFrom` or add a compile-time `const` assertion guarding the range."),
            ),
            CompilerEvidence::WildcardArmOnLocalEnum { enum_name } => (
                "wildcard-arm-on-local-enum",
                Report::new(
                    format!("wildcard `_` arm on local enum `{enum_name}` hides future variants"),
                    *span,
                    "catch-all on exhaustive local enum",
                )
                .help("List the remaining variants explicitly so adding a new variant produces a compile error here."),
            ),
            CompilerEvidence::BoolArmedDropGuard { owner, field } => (
                "bool-armed-drop-guard",
                Report::new(
                    format!("`Drop` guard `{owner}` tracks armed state with boolean field `{field}`"),
                    *span,
                    "boolean armed flag",
                )
                .help("Store the guarded resource in an `Option` (taking it on disarm) or use a typed state enum."),
            ),
            CompilerEvidence::GuardDisarmedBeforeResult { method } => (
                "guard-disarmed-before-result",
                Report::new(
                    format!("guard is disarmed via `{method}` before a subsequent fallible step"),
                    *span,
                    "disarmed before error path",
                )
                .help("Disarm the guard only after all fallible steps succeed."),
            ),
            CompilerEvidence::JoinHandleDetachedOnErrorPath => (
                "join-handle-detached-on-error-path",
                Report::new(
                    "owned `JoinHandle` is detached on an early error return before being joined",
                    *span,
                    "handle leaked on early return",
                )
                .help("Join or abort the task on the error path, or track it in a `JoinSet`."),
            ),
            CompilerEvidence::WorkerErrorMaskedByChannelClose => (
                "worker-error-masked-by-channel-close",
                Report::new(
                    "returning `?` on a channel error before joining the worker masks the worker's failure",
                    *span,
                    "channel error returned before worker join",
                )
                .help("Join the worker handle first when the channel closes so the underlying worker error or panic is surfaced."),
            ),
            CompilerEvidence::PoolConnHeldAcrossPoolAcquire => (
                "pool-conn-held-across-pool-acquire",
                Report::new(
                    "acquiring a second pool connection while holding one can deadlock small pools",
                    *span,
                    "nested pool acquisition",
                )
                .help("Drop the first connection guard or pass the existing connection/transaction into the callee."),
            ),
            CompilerEvidence::LockGuardOutlivesUseInArm { guard_ty } => (
                "lock-guard-outlives-use-in-arm",
                Report::new(
                    format!("lock guard `{guard_ty}` stays live across an `.await` point"),
                    *span,
                    "guard held across await",
                )
                .help("Drop the lock guard before awaiting so the lock is not held across suspension."),
            ),
            CompilerEvidence::SyncDbCallOnAsyncThread { method } => (
                "sync-db-call-on-async-thread",
                Report::new(
                    format!("synchronous database call `{method}` runs directly inside an `async fn`"),
                    *span,
                    "blocking DB call on async executor",
                )
                .help("Offload synchronous SQLite/DB work to `spawn_blocking` or a dedicated DB thread."),
            ),
            CompilerEvidence::RusqliteUncachedStatement => (
                "rusqlite-uncached-statement",
                Report::new(
                    "`prepare` recompiles SQL on every call instead of using `prepare_cached`",
                    *span,
                    "uncached SQLite statement",
                )
                .help("Use `prepare_cached` for repeated queries."),
            ),
            CompilerEvidence::ZipCompareWithoutLengthCheck => (
                "zip-compare-without-length-check",
                Report::new(
                    "`zip` comparison checks paired elements without asserting equal collection lengths",
                    *span,
                    "zip silently truncates to the shorter slice",
                )
                .help("Assert `left.len() == right.len()` before zipping."),
            ),
            CompilerEvidence::OkQuestionOnDecode { callee } => (
                "ok-question-on-decode",
                Report::new(
                    format!("`.ok()?` on `{callee}` turns decode/parse errors into `None`"),
                    *span,
                    "parse failure collapsed to absence",
                )
                .help("Propagate the parse error in `Result` instead of erasing it into `Option`."),
            ),
            CompilerEvidence::BinMainDiscardsServerResult { callee } => (
                "bin-main-discards-server-result",
                Report::new(
                    format!("`main` discards the `Result` returned by `{callee}`"),
                    *span,
                    "server/runner error discarded",
                )
                .help("Propagate or log and exit non-zero on failure."),
            ),
            CompilerEvidence::BoolRoundtripEnum { enum_name } => (
                "bool-roundtrip-enum",
                Report::new(
                    format!("local enum `{enum_name}` implements `From<bool>`, recreating boolean state"),
                    *span,
                    "boolean roundtrip conversion",
                )
                .help("Construct the domain enum directly at the boundary instead of converting from `bool`."),
            ),
            CompilerEvidence::AmbientEntropyInProduction { api } => (
                "ambient-entropy-in-production",
                Report::new(
                    format!("ambient `{api}` called in a library crate that depends on `turmoil`"),
                    *span,
                    "uninjected ambient time/entropy",
                )
                .help("Inject a clock or RNG through configuration so simulations stay deterministic."),
            ),
            CompilerEvidence::HashIterationInDeterministicPath { collection, entry } => (
                "hash-iteration-in-deterministic-path",
                Report::new(
                    format!("iterating `{collection}` in deterministic path `{entry}` has randomized order"),
                    *span,
                    "nondeterministic hash iteration",
                )
                .help("Use `BTreeMap`/`BTreeSet`, `IndexMap`, or sort keys before iterating."),
            ),
            CompilerEvidence::MutuallyExclusiveSiblingMaps {
                owner,
                first,
                second,
            } => (
                "mutually-exclusive-sibling-maps",
                Report::new(
                    format!("`{owner}::{first}` and `{owner}::{second}` have paired insert/remove transitions"),
                    *span,
                    "mutually exclusive sibling collections",
                )
                .help("Combine both collections into one map whose value enum represents the state."),
            ),
            CompilerEvidence::SqlStatementInUnboundedLoop { method } => (
                "sql-statement-in-unbounded-loop",
                Report::new(
                    format!("database `{method}` runs inside a loop"),
                    *span,
                    "per-item SQL inside loop",
                )
                .help("Batch the reads or writes into a single statement or set-based query."),
            ),
            CompilerEvidence::GateReadOutsideTransaction => (
                "gate-read-outside-transaction",
                Report::new(
                    "decision query runs before beginning a transaction",
                    *span,
                    "TOCTOU gate read outside transaction",
                )
                .help("Move the read inside the transaction or re-check it after `begin()`."),
            ),
            CompilerEvidence::SpawnBeforeCommitSideEffect { effect } => (
                "spawn-before-commit-side-effect",
                Report::new(
                    format!("side effect `{effect}` runs before the transaction commits"),
                    *span,
                    "side effect ordered before commit",
                )
                .help("Trigger spawns, notifications, or external sends only after `commit()` succeeds."),
            ),
            CompilerEvidence::CacheInvalidationOrder => (
                "cache-invalidation-order",
                Report::new(
                    "cache invalidation runs before the database write or commit",
                    *span,
                    "invalidation races with inflight cache fill",
                )
                .help("Invalidate the cache after the database write commits."),
            ),
            CompilerEvidence::StrictWireEnumParse { enum_name } => (
                "strict-wire-enum-parse",
                Report::new(
                    format!("wire parser for `{enum_name}` returns `Option` and drops unknown values to `None`"),
                    *span,
                    "unknown wire value silently dropped",
                )
                .help("Return `Result` (or an explicit `Unknown` variant) so unrecognized wire values fail loudly."),
            ),
            CompilerEvidence::LenOnlyResultAssert => (
                "len-only-result-assert",
                Report::new(
                    "test asserts only the length of a `Result`/response collection without checking element outcomes",
                    *span,
                    "length-only assertion on fallible results",
                )
                .help("Assert that every element succeeded rather than only checking `.len()`."),
            ),
            CompilerEvidence::OneSidedExpectedCheck => (
                "one-sided-expected-check",
                Report::new(
                    "verifier checks expected keys with `.get()` without asserting equal collection lengths",
                    *span,
                    "extra actual entries are not detected",
                )
                .help("Assert `actual.len() == expected.len()` alongside the per-key check."),
            ),
            CompilerEvidence::VacuousOracleSkip => (
                "vacuous-oracle-skip",
                Report::new(
                    "test or oracle `Err(_)` arm skips verification without checking the error",
                    *span,
                    "vacuous skip on error",
                )
                .help("Assert the expected error variant or record coverage instead of silently skipping."),
            ),
            CompilerEvidence::StringMatchedErrorInTest { error_ty } => (
                "string-matched-error-in-test",
                Report::new(
                    format!("test matches formatted text of structured error `{error_ty}`"),
                    *span,
                    "string-matched error assertion",
                )
                .help("Match the error enum variant directly instead of asserting on `.to_string().contains(...)`."),
            ),
            CompilerEvidence::OptionBoundary { parameter, chain } => {
                let mut report = Report::new("optionality passes through this call chain", *span, format!("`{parameter}` reaches the absence decision unchanged"))
                    .help("Handle absence at the outer boundary and pass the payload through these operations.");
                for origin in chain { report = report.related(origin.clone()); }
                ("option-plumbing", report)
            }
            CompilerEvidence::CorrelatedState { relation } => ("correlated-state", Report::new("these independently stored fields have a construction invariant", *span, relation)
                .note("All modeled constructions and returns preserve this implication; private fields and mutation checks bound this conclusion. This is an inferred representation constraint, not a proven failing call.")
                .help("Use variants carrying the fields permitted in each state.")),
            CompilerEvidence::SerializationDetour { origin } => ("serialization-detour", Report::new("a typed value is serialized and immediately reconstructed", *span, "deserializes back into the original type")
                .related(origin.clone())
                .note("The serialized value reaches this decoder without an intervening mutation or external operation.")
                .help("Pass the typed value directly unless this conversion deliberately normalizes data or tests a codec contract.")),
            CompilerEvidence::UnusedCapability { parameter, supplied, callers } => {
                let mut report = Report::new("no analyzed caller exercises this parameter's alternatives", *span, format!("`{parameter}` is always {supplied}"))
                    .note("The declared analysis boundary covers the callers, the function does not escape it, and all resolved callers agree.")
                    .help("Remove unused plumbing or make the missing production producer explicit.");
                for caller in callers { report = report.related(caller.clone()); }
                ("unused-capability", report)
            }
            CompilerEvidence::BorrowedClone { uses } => {
                let mut report = Report::new("this clone is used only through shared borrows", *span, "the original value can supply these reads")
                    .note("Recognized buffer or handle cloning feeds only modeled read operations; no automatic rewrite is applied.")
                    .help("Borrow the original value instead of creating a temporary clone.");
                for usage in uses { report = report.related(usage.clone()); }
                ("clone-only-to-borrow", report)
            }
            CompilerEvidence::DiscardedValidation { condition, origin } => ("discarded-validation", Report::new("an earlier validator already establishes this recovery condition", *span, condition)
                .related(origin.clone())
                .help("Return a value that carries the validated invariant and consume it without revalidation.")),
            CompilerEvidence::ProtocolBypass { protocol, origin } => ("protocol-bypass", Report::new(format!("a path bypasses the required `{protocol}` operation"), *span, "this operation can follow invalidation without re-establishing the guarantee")
                .related(origin.clone())
                .note("This follows an explicitly declared protocol on the same tracked resource.")
                .help("Establish the guarantee on every path, or encode it in the resource type before this operation.")),
            CompilerEvidence::UnnecessaryFallibility => ("unnecessary-fallibility", Report::new("this function has no modeled error return", *span, "every normal return is Ok")
                .note("All reachable return alternatives were resolved; this does not claim the function cannot panic or diverge.")
                .help("Consider returning the successful value directly and removing the unnecessary error handling at callers.")),
            CompilerEvidence::UnnecessaryOptionality { parameter, callers } => {
                let mut report = Report::new("every caller supplies the optional payload", *span, format!("`{parameter}` is always Some"))
                    .help("Accept the payload directly and remove the Some wrappers at the callers.");
                for caller in callers { report = report.related(caller.clone()); }
                ("unnecessary-optionality", report)
            }
            CompilerEvidence::InvalidatedValidation { condition, mutation } => ("invalidated-validation", Report::new("a mutation invalidated the earlier validation", *span, format!("requires {condition} after the mutation"))
                .related(mutation.clone())
                .note("This identifies a lost guarantee, not proof that the operation fails.")
                .help("Establish the requirement after the mutation, or move the mutation before validation.")),
            CompilerEvidence::DuplicatedState { relation } => ("duplicated-state", Report::new("these fields encode the same state", *span, relation)
                .note("Every modeled construction establishes this relation; the fields are private and no mutable escape or transition was observed.")
                .help("Keep the payload in one state representation and derive the redundant fact from it.")),
            CompilerEvidence::LoopInvariantCheck { condition } => ("loop-invariant-check", Report::new("this loop repeats a check whose inputs do not change", *span, condition)
                .note("The modeled loop writes do not affect this check's inputs.")
                .help("Consider checking once outside the loop; preserve zero-iteration behavior and condition evaluation effects.")),
            CompilerEvidence::EquivalentImplementation { original } => ("equivalent-implementation", Report::new("these implementations have the same modeled behavior", *span, "same typed result for each modeled input")
                .related(original.clone())
                .note("Both implementations are acyclic and have no modeled observable effects or unresolved checks; this comparison includes their branch conditions.")
                .help("Consolidate the shared operation into one implementation.")),
            CompilerEvidence::RedundantCheck { condition, outcome, established, origin } => {
                let mut report = Report::new("incoming facts already decide this check", *span, format!("{condition}: {outcome}"))
                    .note(established)
                    .help("Keep validation at the boundary that owns the requirement; preserve any evaluation effects when simplifying.");
                if let Some(origin) = origin {
                    report = report.related(origin.clone())
                        .note("This conclusion applies to this call. Other callers may still need the callee's check.");
                }
                ("redundant-check", report)
            }
            CompilerEvidence::PayloadPredicate { method } => (
                "option-result-predicate",
                Report::new(
                    format!("`{method}` tests a variant that this branch immediately extracts"),
                    *span,
                    "the branch extracts the same local",
                )
                .help("Bind the payload or error in the pattern and use that binding in the branch."),
            ),
            CompilerEvidence::Fallback { method } => (
                "silent-default",
                Report::new(
                    format!("`{method}` replaces an error with a successful fallback"),
                    *span,
                    "this error becomes Ok",
                )
                .help("Use the original Result here to preserve the error. If this boundary always supplies a fallback, carry the plain payload in its API."),
            ),
            CompilerEvidence::InvalidPrecondition { operation, requirement, origin: _ } => (
                "invalid-state-use", Report::new(operation, *span, requirement)
                    .help("Correct the construction or transition before this operation."),
            ),
            CompilerEvidence::UnencodedPrecondition { owner, consumer, requirement, witness } => (
                "unencoded-precondition",
                Report::new(format!("`{owner}` permits values that violate a consumer requirement"), *span, format!("requires {requirement}"))
                    .note(format!("Representable counterexample: {witness}"))
                    .note(format!("Required by {consumer}"))
                    .note("This compares representable fields with the consumer requirement; it does not prove a reachable violating call.")
                    .help("Own the relationship in a constructor with private fields or a narrower type."),
            ),
            CompilerEvidence::UnprovenPrecondition { explanation, operation, requirement, origin: _ } => (
                "unproven-precondition", Report::new(operation, *span, requirement)
                    .note(explanation)
                    .note("Shapelint has not established that this operation fails."),
            ),
            CompilerEvidence::AnalysisIncomplete { operation, origin } => (
                "analysis-incomplete",
                Report::new("shapelint could not analyze this check", *span, operation)
                    .related(origin.clone())
                    .note("This reports a limitation of shapelint, not a defect in this code."),
            ),
            CompilerEvidence::Duplicate { original } => (
                "duplicate-control-flow",
                Report::new("regions have matching typed control flow", *span, "appears to duplicate the implementation above")
                    .related(original.clone())
                    .note("Compared before MIR optimization, including execution, cleanup, and suspension edges.")
                    .help("Consider moving the shared operation into one implementation."),
            ),
            CompilerEvidence::InvalidVariant { observed, required } => (
                "invalid-variant-access",
                Report::new("variant extraction conflicts with the incoming MIR facts", *span, required)
                    .note(format!("Known incoming state: {observed}"))
                    .help("Handle the actual variant or correct the transition that produced it."),
            ),
            CompilerEvidence::UnencodedInvariant { guard, required } => (
                "unencoded-state-invariant",
                Report::new("a sibling-field guard does not establish the required variant", *span, required)
                    .note(format!("Guarded state: {guard}"))
                    .note("This is an inferred consumer assumption, not a declared domain invariant.")
                    .help("Put the payload in the state variant, or match the payload at the boundary."),
            ),
            CompilerEvidence::InconsistentConstruction { assumption, consumer } => (
                "inconsistent-state-construction",
                Report::new("returned fields contradict an observed consumer assumption", *span, assumption)
                    .note(format!("Consumer requiring this relationship: {consumer}"))
                    .note("The relationship is inferred from that consumer; this is not a proof of a reachable domain bug.")
                    .help("Unify construction and consumption around a type that encodes the relationship."),
            ),
        };
        let origin = match evidence {
            CompilerEvidence::InvalidPrecondition { origin, .. }
            | CompilerEvidence::UnprovenPrecondition { origin, .. } => origin.as_ref(),
            _ => None,
        };
        let report = match origin {
            Some(origin) => report.related(origin.clone()),
            None => report,
        };
        sink.emit(rule, *item_span, item, report);
    }
    sink.finish()
}
