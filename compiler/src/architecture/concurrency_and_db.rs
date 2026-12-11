use rustc_data_structures::fx::FxHashMap;
use rustc_hir::def::{DefKind, Res};
use rustc_hir::def_id::LocalDefId;
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{
    Block, ClosureKind, CoroutineDesugaring, CoroutineKind, Expr, ExprKind, HirId, MatchSource,
    PatKind, Stmt, StmtKind, YieldSource,
};
use rustc_middle::ty::{self, TyCtxt, TypeckResults};
use rustc_span::Span;
use shapelint::{CompilerEvidence, LintError};

use crate::architecture::{Site, local, visible_sites};
use crate::diagnostics::{self, Located, Sources};
use crate::hir_rules;

pub(crate) fn findings(tcx: TyCtxt<'_>, sources: &Sources) -> Result<Vec<Located>, LintError> {
    let mut hits: Vec<FindingRecord> = Vec::new();
    let crate_uses_turmoil = tcx
        .crates(())
        .iter()
        .any(|&cnum| tcx.crate_name(cnum).as_str() == "turmoil")
        .then_some(());

    let sim_reachable = collect_sim_reachable(tcx);

    for def in tcx.hir_body_owners() {
        let Some(body) = tcx.hir_maybe_body_owned_by(def) else {
            continue;
        };
        let root = tcx.typeck_root_def_id(def.to_def_id()).expect_local();
        let typeck = tcx.typeck(root);
        let in_async = match tcx.coroutine_kind(def) {
            Some(CoroutineKind::Desugared(CoroutineDesugaring::Async, _)) => Some(()),
            _ => is_async_body(body),
        };
        let sim_entry = sim_reachable.get(&def).copied();

        let mut visitor = ConcurrencyDbVisitor {
            tcx,
            typeck,
            def,
            in_async,
            loop_depth: 0,
            crate_uses_turmoil,
            sim_entry,
            hits: &mut hits,
        };
        visitor.visit_body(body);
    }

    let mut suppressions = FxHashMap::default();
    let mut reports = Vec::new();
    let mut grouped: FxHashMap<&'static str, Vec<FindingRecord>> = FxHashMap::default();
    for record in hits {
        grouped.entry(record.rule).or_default().push(record);
    }
    for (rule, group) in grouped {
        let visible = visible_sites(tcx, sources, &mut suppressions, rule, group, |record| {
            Site {
                def: record.def,
                span: record.span,
            }
        })?;
        for record in visible {
            reports.push(Located {
                def: record.def,
                item_span: tcx.def_span(tcx.typeck_root_def_id(record.def.to_def_id())),
                span: record.span,
                evidence: record.evidence,
            });
        }
    }
    Ok(reports)
}

struct FindingRecord {
    rule: &'static str,
    def: LocalDefId,
    span: Span,
    evidence: CompilerEvidence,
}

fn is_async_body(body: &rustc_hir::Body<'_>) -> Option<()> {
    let ExprKind::Closure(closure) = body.value.kind else {
        return None;
    };
    match closure.kind {
        ClosureKind::Coroutine(CoroutineKind::Desugared(CoroutineDesugaring::Async, _)) => Some(()),
        _ => None,
    }
}

fn collect_sim_reachable(tcx: TyCtxt<'_>) -> FxHashMap<LocalDefId, LocalDefId> {
    let mut call_graph: FxHashMap<LocalDefId, Vec<LocalDefId>> = FxHashMap::default();
    hir_rules::function_uses(tcx, |callee, usage| {
        if let (Some(callee_local), Some(call)) = (callee.as_local(), usage) {
            call_graph.entry(call.owner).or_default().push(callee_local);
        }
    });
    let mut entries = Vec::new();
    for def in tcx.hir_body_owners() {
        let path = tcx.def_path_str(def);
        if path.contains("simulation") || path.contains("turmoil") || path.contains("deterministic")
        {
            entries.push(def);
        }
    }
    let mut reachable = FxHashMap::default();
    for entry in entries {
        let mut stack = vec![entry];
        while let Some(current) = stack.pop() {
            if reachable.contains_key(&current) {
                continue;
            }
            reachable.insert(current, entry);
            if let Some(callees) = call_graph.get(&current) {
                stack.extend(callees.iter().copied());
            }
        }
    }
    reachable
}

struct ConcurrencyDbVisitor<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    def: LocalDefId,
    in_async: Option<()>,
    loop_depth: usize,
    crate_uses_turmoil: Option<()>,
    sim_entry: Option<LocalDefId>,
    hits: &'a mut Vec<FindingRecord>,
}

impl<'tcx> ConcurrencyDbVisitor<'_, 'tcx> {
    fn check_block_ordering(&mut self, block: &'tcx Block<'tcx>) {
        let mut live_join_handle: Option<(HirId, Span)> = None;
        let mut live_pool_conn: Option<(HirId, Span)> = None;
        let mut live_lock_guard: Option<(HirId, String, Span)> = None;
        let mut saw_gate_read: Option<Span> = None;
        let mut tx_open: Option<Span> = None;
        let mut cache_invalidated: Option<Span> = None;

        for stmt in block.stmts {
            // Check drop(local)
            if let StmtKind::Semi(expr) | StmtKind::Expr(expr) = stmt.kind
                && let ExprKind::Call(callee, [arg]) = expr.peel_drop_temps().kind
                && let ExprKind::Path(ref path) = callee.kind
                && let Res::Def(DefKind::Fn, def) = self.typeck.qpath_res(path, callee.hir_id)
                && self.tcx.item_name(def).as_str() == "drop"
                && let Some(dropped) = local(self.typeck, arg.peel_drop_temps())
            {
                if live_pool_conn.map(|(id, _)| id) == Some(dropped) {
                    live_pool_conn = None;
                }
                if live_lock_guard.as_ref().map(|(id, _, _)| *id) == Some(dropped) {
                    live_lock_guard = None;
                }
                if live_join_handle.map(|(id, _)| id) == Some(dropped) {
                    live_join_handle = None;
                }
            }

            // 1. Live lock guard across `.await`
            if let Some((_, ref guard_ty, _)) = live_lock_guard
                && let Some(await_span) = stmt_first_await(stmt)
            {
                self.hits.push(FindingRecord {
                    rule: "lock-guard-outlives-use-in-arm",
                    def: self.def,
                    span: await_span,
                    evidence: CompilerEvidence::LockGuardOutlivesUseInArm {
                        guard_ty: guard_ty.clone(),
                    },
                });
                live_lock_guard = None;
            }

            // 2. JoinHandle detached on `?` or worker error masked by channel `?`
            if let Some((handle_id, _)) = live_join_handle {
                if let Some(()) = stmt_joins_local(self.typeck, stmt, handle_id) {
                    live_join_handle = None;
                } else if let Some(chan_try_span) = stmt_channel_try(stmt) {
                    self.hits.push(FindingRecord {
                        rule: "worker-error-masked-by-channel-close",
                        def: self.def,
                        span: chan_try_span,
                        evidence: CompilerEvidence::WorkerErrorMaskedByChannelClose,
                    });
                    live_join_handle = None;
                } else if let Some(try_span) = stmt_try_span(stmt) {
                    self.hits.push(FindingRecord {
                        rule: "join-handle-detached-on-error-path",
                        def: self.def,
                        span: try_span,
                        evidence: CompilerEvidence::JoinHandleDetachedOnErrorPath,
                    });
                    live_join_handle = None;
                }
            }

            // 3. Pool conn held across another pool acquire
            if let Some(_) = live_pool_conn
                && let Some(acquire_span) = stmt_pool_acquire(self.tcx, self.typeck, stmt)
            {
                self.hits.push(FindingRecord {
                    rule: "pool-conn-held-across-pool-acquire",
                    def: self.def,
                    span: acquire_span,
                    evidence: CompilerEvidence::PoolConnHeldAcrossPoolAcquire,
                });
                live_pool_conn = None;
            }

            // 4. Gate read outside transaction
            if let Some(gate_span) = saw_gate_read
                && let Some(_) = stmt_tx_begin(self.tcx, self.typeck, stmt)
            {
                self.hits.push(FindingRecord {
                    rule: "gate-read-outside-transaction",
                    def: self.def,
                    span: gate_span,
                    evidence: CompilerEvidence::GateReadOutsideTransaction,
                });
                saw_gate_read = None;
            }

            // 5. Spawn / side effect before tx commit
            if let Some(_) = tx_open {
                if let Some(_) = stmt_tx_commit(stmt) {
                    tx_open = None;
                } else if let Some((effect, span)) = stmt_side_effect_call(self.tcx, self.typeck, stmt)
                {
                    self.hits.push(FindingRecord {
                        rule: "spawn-before-commit-side-effect",
                        def: self.def,
                        span,
                        evidence: CompilerEvidence::SpawnBeforeCommitSideEffect { effect },
                    });
                }
            }

            // 6. Cache invalidation before DB write/commit
            if let Some(inv_span) = cache_invalidated
                && let Some(_) = stmt_db_write_or_commit(stmt)
            {
                self.hits.push(FindingRecord {
                    rule: "cache-invalidation-order",
                    def: self.def,
                    span: inv_span,
                    evidence: CompilerEvidence::CacheInvalidationOrder,
                });
                cache_invalidated = None;
            }

            // Update state from this statement
            if let StmtKind::Let(binding) = stmt.kind
                && let Some(init) = binding.init
                && let PatKind::Binding(_, id, _, None) = binding.pat.kind
            {
                let ty = self.typeck.expr_ty(init);
                if let ty::Adt(adt, _) = ty.kind() {
                    let name = self.tcx.item_name(adt.did());
                    match name.as_str() {
                        "JoinHandle" => live_join_handle = Some((id, binding.span)),
                        "PoolConnection" | "PooledConnection" => {
                            live_pool_conn = Some((id, binding.span));
                        }
                        "MutexGuard" | "RwLockReadGuard" | "RwLockWriteGuard" => {
                            live_lock_guard = Some((id, name.to_string(), binding.span));
                        }
                        _ => {}
                    }
                }
            }
            if let Some(span) = stmt_gate_db_read(stmt) {
                saw_gate_read = Some(span);
            }
            if let Some(span) = stmt_tx_begin(self.tcx, self.typeck, stmt) {
                tx_open = Some(span);
            }
            if let Some(span) = stmt_cache_invalidate(self.tcx, self.typeck, stmt) {
                cache_invalidated = Some(span);
            }
        }
    }

    fn check_expr_rules(&mut self, expr: &'tcx Expr<'tcx>) {
        if let ExprKind::MethodCall(segment, receiver, _, _) = expr.kind {
            let method = segment.ident.name.as_str();
            let recv_ty = self.typeck.expr_ty(receiver).peel_refs();
            if let ty::Adt(adt, _) = recv_ty.kind() {
                let adt_name = self.tcx.item_name(adt.did());
                let adt_path = self.tcx.def_path_str(adt.did());
                let is_rusqlite_conn =
                    (adt_name.as_str() == "Connection" || adt_name.as_str() == "Transaction")
                        && adt_path.contains("rusqlite");
                if is_rusqlite_conn && method == "prepare" {
                    self.hits.push(FindingRecord {
                        rule: "rusqlite-uncached-statement",
                        def: self.def,
                        span: expr.span,
                        evidence: CompilerEvidence::RusqliteUncachedStatement,
                    });
                }
                if let Some(()) = self.in_async
                    && is_rusqlite_conn
                    && let "execute" | "prepare" | "prepare_cached" | "query_row" | "transaction" =
                        method
                {
                    self.hits.push(FindingRecord {
                        rule: "sync-db-call-on-async-thread",
                        def: self.def,
                        span: expr.span,
                        evidence: CompilerEvidence::SyncDbCallOnAsyncThread {
                            method: method.to_owned(),
                        },
                    });
                }
                let is_db_handle = adt_name.as_str().contains("Connection")
                    || adt_name.as_str().contains("Transaction")
                    || adt_name.as_str() == "Tx"
                    || adt_name.as_str().contains("Pool")
                    || adt_name.as_str().contains("Statement");
                if self.loop_depth > 0
                    && is_db_handle
                    && let "execute" | "query" | "query_row" | "fetch_one" | "fetch_all" = method
                {
                    self.hits.push(FindingRecord {
                        rule: "sql-statement-in-unbounded-loop",
                        def: self.def,
                        span: expr.span,
                        evidence: CompilerEvidence::SqlStatementInUnboundedLoop {
                            method: method.to_owned(),
                        },
                    });
                }
                if let Some(entry) = self.sim_entry
                    && let "HashMap" | "HashSet" | "FxHashMap" | "FxHashSet" = adt_name.as_str()
                    && let "iter" | "into_iter" | "keys" | "values" = method
                {
                    self.hits.push(FindingRecord {
                        rule: "hash-iteration-in-deterministic-path",
                        def: self.def,
                        span: expr.span,
                        evidence: CompilerEvidence::HashIterationInDeterministicPath {
                            collection: adt_name.to_string(),
                            entry: diagnostics::item(self.tcx, entry.to_def_id()),
                        },
                    });
                }
            }
        }

        if let Some(()) = self.crate_uses_turmoil
            && let ExprKind::Call(callee, _) = expr.kind
            && let ExprKind::Path(ref path) = callee.kind
            && let Res::Def(DefKind::Fn | DefKind::AssocFn, fn_def) =
                self.typeck.qpath_res(path, callee.hir_id)
        {
            let full = self.tcx.def_path_str(fn_def);
            if full.ends_with("SystemTime::now")
                || full.ends_with("std::time::Instant::now")
                || full == "std::process::id"
                || full.ends_with("::getrandom")
                || full.ends_with("::thread_rng")
            {
                self.hits.push(FindingRecord {
                    rule: "ambient-entropy-in-production",
                    def: self.def,
                    span: expr.span,
                    evidence: CompilerEvidence::AmbientEntropyInProduction { api: full },
                });
            }
        }
    }
}

impl<'tcx> Visitor<'tcx> for ConcurrencyDbVisitor<'_, 'tcx> {
    fn visit_block(&mut self, block: &'tcx Block<'tcx>) {
        self.check_block_ordering(block);
        intravisit::walk_block(self, block);
    }

    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        let entered_loop = match expr.kind {
            ExprKind::Loop(..) => {
                self.loop_depth += 1;
                Some(())
            }
            _ => None,
        };
        if !expr.span.from_expansion() {
            self.check_expr_rules(expr);
        }
        intravisit::walk_expr(self, expr);
        if let Some(()) = entered_loop {
            self.loop_depth -= 1;
        }
    }
}

fn stmt_first_await(stmt: &Stmt<'_>) -> Option<Span> {
    struct AwaitFinder {
        found: Option<Span>,
    }
    impl<'tcx> Visitor<'tcx> for AwaitFinder {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(_) = self.found {
                return;
            }
            if let ExprKind::Yield(_, YieldSource::Await { .. }) = expr.kind {
                self.found = Some(expr.span.source_callsite());
                return;
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut finder = AwaitFinder { found: None };
    finder.visit_stmt(stmt);
    finder.found
}

fn stmt_try_span(stmt: &Stmt<'_>) -> Option<Span> {
    struct TryFinder {
        found: Option<Span>,
    }
    impl<'tcx> Visitor<'tcx> for TryFinder {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(_) = self.found {
                return;
            }
            if let ExprKind::Match(_, _, MatchSource::TryDesugar(_)) = expr.kind {
                self.found = Some(expr.span.source_callsite());
                return;
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut finder = TryFinder { found: None };
    finder.visit_stmt(stmt);
    finder.found
}

fn stmt_channel_try(stmt: &Stmt<'_>) -> Option<Span> {
    struct ChanTryFinder {
        found: Option<Span>,
    }
    impl<'tcx> Visitor<'tcx> for ChanTryFinder {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(_) = self.found {
                return;
            }
            if let ExprKind::Match(scrutinee, _, MatchSource::TryDesugar(_)) = expr.kind {
                let inner = match scrutinee.kind {
                    ExprKind::Call(_, [arg]) => arg.peel_drop_temps(),
                    _ => scrutinee.peel_drop_temps(),
                };
                let inner = match inner.kind {
                    ExprKind::Match(s, _, MatchSource::AwaitDesugar) => match s.kind {
                        ExprKind::Call(_, [arg]) => arg.peel_drop_temps(),
                        _ => s.peel_drop_temps(),
                    },
                    _ => inner,
                };
                if let ExprKind::MethodCall(segment, _, _, _) = inner.kind
                    && let "send" | "recv" | "try_send" | "try_recv" = segment.ident.name.as_str()
                {
                    self.found = Some(expr.span.source_callsite());
                    return;
                }
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut finder = ChanTryFinder { found: None };
    finder.visit_stmt(stmt);
    finder.found
}

fn stmt_joins_local<'tcx>(
    typeck: &'tcx TypeckResults<'tcx>,
    stmt: &'tcx Stmt<'tcx>,
    handle_id: HirId,
) -> Option<()> {
    struct JoinFinder<'tcx> {
        typeck: &'tcx TypeckResults<'tcx>,
        handle_id: HirId,
        found: Option<()>,
    }
    impl<'tcx> Visitor<'tcx> for JoinFinder<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(()) = self.found {
                return;
            }
            if let Some(id) = local(self.typeck, expr)
                && id == self.handle_id
            {
                self.found = Some(());
                return;
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut finder = JoinFinder {
        typeck,
        handle_id,
        found: None,
    };
    finder.visit_stmt(stmt);
    finder.found
}

fn stmt_pool_acquire<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    stmt: &'tcx Stmt<'tcx>,
) -> Option<Span> {
    struct AcquireFinder<'tcx> {
        tcx: TyCtxt<'tcx>,
        typeck: &'tcx TypeckResults<'tcx>,
        found: Option<Span>,
    }
    impl<'tcx> Visitor<'tcx> for AcquireFinder<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(_) = self.found {
                return;
            }
            if !expr.span.from_expansion()
                && let ExprKind::MethodCall(segment, receiver, _, _) = expr.kind
                && let "acquire" | "get" = segment.ident.name.as_str()
                && let ty::Adt(adt, _) = self.typeck.expr_ty(receiver).peel_refs().kind()
                && self.tcx.item_name(adt.did()).as_str().contains("Pool")
            {
                self.found = Some(expr.span);
                return;
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut finder = AcquireFinder {
        tcx,
        typeck,
        found: None,
    };
    finder.visit_stmt(stmt);
    finder.found
}

fn stmt_gate_db_read(stmt: &Stmt<'_>) -> Option<Span> {
    let (StmtKind::Expr(expr) | StmtKind::Semi(expr)) = stmt.kind else {
        return None;
    };
    let ExprKind::If(cond, _, _) = expr.kind else {
        return None;
    };
    struct ReadFinder {
        found: Option<Span>,
    }
    impl<'tcx> Visitor<'tcx> for ReadFinder {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(_) = self.found {
                return;
            }
            if let ExprKind::MethodCall(segment, _, _, _) = expr.kind
                && let "fetch_one" | "fetch_optional" | "query_row" = segment.ident.name.as_str()
            {
                self.found = Some(expr.span);
                return;
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut finder = ReadFinder { found: None };
    finder.visit_expr(cond);
    finder.found
}

fn stmt_tx_begin<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    stmt: &'tcx Stmt<'tcx>,
) -> Option<Span> {
    struct BeginFinder<'tcx> {
        tcx: TyCtxt<'tcx>,
        typeck: &'tcx TypeckResults<'tcx>,
        found: Option<Span>,
    }
    impl<'tcx> Visitor<'tcx> for BeginFinder<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(_) = self.found {
                return;
            }
            if !expr.span.from_expansion()
                && let ExprKind::MethodCall(segment, receiver, _, _) = expr.kind
                && let "begin" | "transaction" = segment.ident.name.as_str()
                && let ty::Adt(adt, _) = self.typeck.expr_ty(receiver).peel_refs().kind()
            {
                let name = self.tcx.item_name(adt.did());
                if name.as_str().contains("Pool")
                    || name.as_str().contains("Connection")
                    || name.as_str().contains("Db")
                {
                    self.found = Some(expr.span);
                    return;
                }
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut finder = BeginFinder {
        tcx,
        typeck,
        found: None,
    };
    finder.visit_stmt(stmt);
    finder.found
}

fn stmt_tx_commit(stmt: &Stmt<'_>) -> Option<Span> {
    struct CommitFinder {
        found: Option<Span>,
    }
    impl<'tcx> Visitor<'tcx> for CommitFinder {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(_) = self.found {
                return;
            }
            if let ExprKind::MethodCall(segment, _, _, _) = expr.kind
                && segment.ident.name.as_str() == "commit"
            {
                self.found = Some(expr.span);
                return;
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut finder = CommitFinder { found: None };
    finder.visit_stmt(stmt);
    finder.found
}

fn stmt_side_effect_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    stmt: &'tcx Stmt<'tcx>,
) -> Option<(String, Span)> {
    struct EffectFinder<'tcx> {
        tcx: TyCtxt<'tcx>,
        typeck: &'tcx TypeckResults<'tcx>,
        found: Option<(String, Span)>,
    }
    impl<'tcx> Visitor<'tcx> for EffectFinder<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(_) = self.found {
                return;
            }
            if !expr.span.from_expansion() {
                match expr.kind {
                    ExprKind::Call(callee, _) => {
                        if let ExprKind::Path(ref path) = callee.kind
                            && let Res::Def(DefKind::Fn | DefKind::AssocFn, def) =
                                self.typeck.qpath_res(path, callee.hir_id)
                        {
                            let name = self.tcx.item_name(def);
                            if let "spawn" | "publish" | "notify" = name.as_str() {
                                self.found = Some((name.to_string(), expr.span));
                                return;
                            }
                        }
                    }
                    ExprKind::MethodCall(segment, _, _, _) => {
                        let name = segment.ident.name.as_str();
                        if let "publish" | "notify" | "spawn" = name {
                            self.found = Some((name.to_owned(), expr.span));
                            return;
                        }
                    }
                    _ => {}
                }
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut finder = EffectFinder {
        tcx,
        typeck,
        found: None,
    };
    finder.visit_stmt(stmt);
    finder.found
}

fn stmt_cache_invalidate<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    stmt: &'tcx Stmt<'tcx>,
) -> Option<Span> {
    struct InvFinder<'tcx> {
        tcx: TyCtxt<'tcx>,
        typeck: &'tcx TypeckResults<'tcx>,
        found: Option<Span>,
    }
    impl<'tcx> Visitor<'tcx> for InvFinder<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(_) = self.found {
                return;
            }
            if !expr.span.from_expansion()
                && let ExprKind::MethodCall(segment, receiver, _, _) = expr.kind
                && let "invalidate" | "evict" = segment.ident.name.as_str()
                && let ty::Adt(adt, _) = self.typeck.expr_ty(receiver).peel_refs().kind()
                && self.tcx.item_name(adt.did()).as_str().contains("Cache")
            {
                self.found = Some(expr.span);
                return;
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut finder = InvFinder {
        tcx,
        typeck,
        found: None,
    };
    finder.visit_stmt(stmt);
    finder.found
}

fn stmt_db_write_or_commit(stmt: &Stmt<'_>) -> Option<Span> {
    struct WriteFinder {
        found: Option<Span>,
    }
    impl<'tcx> Visitor<'tcx> for WriteFinder {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(_) = self.found {
                return;
            }
            if let ExprKind::MethodCall(segment, _, _, _) = expr.kind
                && let "execute" | "commit" = segment.ident.name.as_str()
            {
                self.found = Some(expr.span);
                return;
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut finder = WriteFinder { found: None };
    finder.visit_stmt(stmt);
    finder.found
}
