use rustc_data_structures::fx::FxHashMap;
use rustc_hir::def::{CtorOf, DefKind, Res};
use rustc_hir::def_id::LocalDefId;
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{
    Expr, ExprKind, HirId, MatchSource, Node, Pat, PatKind, StmtKind,
};
use rustc_middle::ty::{self, TyCtxt, TypeckResults};
use rustc_span::Span;
use shapelint::{CompilerEvidence, LintError};

use crate::architecture::{Site, local, visible_sites};
use crate::diagnostics::{Located, Sources};

pub(crate) fn findings(tcx: TyCtxt<'_>, sources: &Sources) -> Result<Vec<Located>, LintError> {
    let mut spawns = Vec::new();
    let mut watch_drops = Vec::new();
    let mut try_cleanups = Vec::new();

    for def in tcx.hir_body_owners() {
        let Some(body) = tcx.hir_maybe_body_owned_by(def) else {
            continue;
        };
        let root = tcx.typeck_root_def_id(def.to_def_id()).expect_local();
        let typeck = tcx.typeck(root);

        let mut visitor = AsyncVisitor {
            tcx,
            typeck,
            def,
            spawns: &mut spawns,
            watch_drops: &mut watch_drops,
            try_cleanups: &mut try_cleanups,
        };
        visitor.visit_body(body);
    }

    let mut suppressions = FxHashMap::default();
    let mut reports = Vec::new();

    let visible_spawns = visible_sites(
        tcx,
        sources,
        &mut suppressions,
        "unsupervised-spawn",
        spawns,
        |hit| Site {
            def: hit.def,
            span: hit.span,
        },
    )?;
    for hit in visible_spawns {
        reports.push(Located {
            def: hit.def,
            item_span: tcx.def_span(tcx.typeck_root_def_id(hit.def.to_def_id())),
            span: hit.span,
            evidence: CompilerEvidence::UnsupervisedSpawn { call: hit.call },
        });
    }

    let visible_watches = visible_sites(
        tcx,
        sources,
        &mut suppressions,
        "watch-drop-skips-final-value",
        watch_drops,
        |hit| Site {
            def: hit.def,
            span: hit.span,
        },
    )?;
    for hit in visible_watches {
        reports.push(Located {
            def: hit.def,
            item_span: tcx.def_span(tcx.typeck_root_def_id(hit.def.to_def_id())),
            span: hit.span,
            evidence: CompilerEvidence::WatchDropSkipsFinalValue,
        });
    }

    let visible_cleanups = visible_sites(
        tcx,
        sources,
        &mut suppressions,
        "concurrent-try-drops-cleanup",
        try_cleanups,
        |hit| Site {
            def: hit.def,
            span: hit.span,
        },
    )?;
    for hit in visible_cleanups {
        let cleanup = Site {
            def: hit.def,
            span: hit.cleanup_span,
        }
        .related(tcx, sources, "async cleanup bypassed if sibling errors".into())?;
        reports.push(Located {
            def: hit.def,
            item_span: tcx.def_span(tcx.typeck_root_def_id(hit.def.to_def_id())),
            span: hit.span,
            evidence: CompilerEvidence::ConcurrentTryDropsCleanup {
                combinator: hit.combinator,
                cleanup,
            },
        });
    }

    Ok(reports)
}

struct SpawnHit {
    def: LocalDefId,
    span: Span,
    call: String,
}

struct WatchHit {
    def: LocalDefId,
    span: Span,
}

struct TryCleanupHit {
    def: LocalDefId,
    span: Span,
    combinator: String,
    cleanup_span: Span,
}

struct AsyncVisitor<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    def: LocalDefId,
    spawns: &'a mut Vec<SpawnHit>,
    watch_drops: &'a mut Vec<WatchHit>,
    try_cleanups: &'a mut Vec<TryCleanupHit>,
}

impl<'tcx> AsyncVisitor<'_, 'tcx> {
    fn check_unsupervised_spawn(&mut self, expr: &'tcx Expr<'tcx>) {
        let callee_name = match expr.kind {
            ExprKind::Call(callee, _) => {
                let ExprKind::Path(ref path) = callee.kind else {
                    return;
                };
                let Res::Def(DefKind::Fn | DefKind::AssocFn, def) =
                    self.typeck.qpath_res(path, callee.hir_id)
                else {
                    return;
                };
                self.tcx.item_name(def)
            }
            ExprKind::MethodCall(segment, _, _, _) => segment.ident.name,
            _ => return,
        };
        let ("spawn" | "spawn_blocking" | "spawn_local") = callee_name.as_str() else {
            return;
        };
        let ty::Adt(ret_adt, _) = self.typeck.expr_ty(expr).kind() else {
            return;
        };
        if self.tcx.item_name(ret_adt.did()).as_str() != "JoinHandle" {
            return;
        }
        let Some(()) = result_is_discarded(self.tcx, expr.hir_id) else {
            return;
        };
        self.spawns.push(SpawnHit {
            def: self.def,
            span: expr.span,
            call: callee_name.to_string(),
        });
    }

    fn check_watch_changed(&mut self, expr: &'tcx Expr<'tcx>) {
        match expr.kind {
            ExprKind::Match(scrutinee, _, MatchSource::TryDesugar(_)) => {
                let inner = match scrutinee.kind {
                    ExprKind::Call(_, [arg]) => arg,
                    _ => scrutinee,
                };
                if let Some(_) = watch_changed_receiver(self.tcx, self.typeck, inner) {
                    self.watch_drops.push(WatchHit {
                        def: self.def,
                        span: expr.span.source_callsite(),
                    });
                }
            }
            ExprKind::Match(scrutinee, arms, MatchSource::Normal) => {
                let Some(receiver) = watch_changed_receiver(self.tcx, self.typeck, scrutinee)
                else {
                    return;
                };
                for arm in arms {
                    if let Some(()) = pat_is_err(self.tcx, self.typeck, arm.pat)
                        && let None = calls_borrow_on(self.typeck, arm.body, receiver)
                    {
                        self.watch_drops.push(WatchHit {
                            def: self.def,
                            span: arm.span.source_callsite(),
                        });
                    }
                }
            }
            _ => {}
        }
    }

    fn check_concurrent_try(&mut self, expr: &'tcx Expr<'tcx>) {
        let (combinator, args) = match expr.kind {
            ExprKind::MethodCall(segment, _, args, _)
                if segment.ident.name.as_str() == "try_for_each_concurrent" =>
            {
                ("try_for_each_concurrent", args)
            }
            ExprKind::Call(callee, args) => {
                let ExprKind::Path(ref path) = callee.kind else {
                    return;
                };
                let Res::Def(DefKind::Fn | DefKind::AssocFn, def) =
                    self.typeck.qpath_res(path, callee.hir_id)
                else {
                    return;
                };
                let name = self.tcx.item_name(def);
                match name.as_str() {
                    "try_join_all" => ("try_join_all", args),
                    "try_for_each_concurrent" => ("try_for_each_concurrent", args),
                    _ => return,
                }
            }
            _ => return,
        };
        for arg in args {
            if let Some(cleanup_span) = find_async_cleanup_call(self.tcx, self.typeck, arg) {
                self.try_cleanups.push(TryCleanupHit {
                    def: self.def,
                    span: expr.span,
                    combinator: combinator.to_owned(),
                    cleanup_span,
                });
                return;
            }
        }
    }
}

impl<'tcx> Visitor<'tcx> for AsyncVisitor<'_, 'tcx> {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        if !expr.span.from_expansion() {
            self.check_unsupervised_spawn(expr);
            self.check_concurrent_try(expr);
        }
        self.check_watch_changed(expr);
        intravisit::walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &'tcx rustc_hir::Stmt<'tcx>) {
        if !stmt.span.from_expansion()
            && let StmtKind::Let(binding) = stmt.kind
            && let (Some(init), Some(els)) = (binding.init, binding.els)
            && let Some(receiver) = watch_changed_receiver(self.tcx, self.typeck, init)
            && let None = calls_borrow_in_block(self.typeck, els, receiver)
        {
            self.watch_drops.push(WatchHit {
                def: self.def,
                span: els.span.source_callsite(),
            });
        }
        intravisit::walk_stmt(self, stmt);
    }
}

fn result_is_discarded(tcx: TyCtxt<'_>, mut id: HirId) -> Option<()> {
    loop {
        match tcx.parent_hir_node(id) {
            Node::Expr(parent) => match parent.kind {
                ExprKind::DropTemps(_) => id = parent.hir_id,
                _ => return None,
            },
            Node::Stmt(stmt) => match stmt.kind {
                StmtKind::Semi(_) => return Some(()),
                StmtKind::Let(binding) => match binding.pat.kind {
                    PatKind::Wild => return Some(()),
                    _ => return None,
                },
                _ => return None,
            },
            Node::LetStmt(binding) => match binding.pat.kind {
                PatKind::Wild => return Some(()),
                _ => return None,
            },
            _ => return None,
        }
    }
}

fn watch_changed_receiver<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    expr: &'tcx Expr<'tcx>,
) -> Option<HirId> {
    let inner = peel_await(expr);
    let ExprKind::MethodCall(segment, receiver, [], _) = inner.kind else {
        return None;
    };
    if segment.ident.name.as_str() != "changed" {
        return None;
    }
    let receiver_ty = typeck.expr_ty(receiver).peel_refs();
    let ty::Adt(adt, _) = receiver_ty.kind() else {
        return None;
    };
    if tcx.item_name(adt.did()).as_str() != "Receiver" {
        return None;
    }
    let path = tcx.def_path_str(adt.did());
    if !path.contains("watch") {
        return None;
    }
    local(typeck, receiver.peel_borrows())
}

fn peel_await<'tcx>(mut expr: &'tcx Expr<'tcx>) -> &'tcx Expr<'tcx> {
    loop {
        expr = expr.peel_drop_temps();
        match expr.kind {
            ExprKind::Match(scrutinee, _, MatchSource::AwaitDesugar) => {
                expr = match scrutinee.kind {
                    ExprKind::Call(_, [arg]) => arg,
                    _ => scrutinee,
                };
            }
            _ => return expr,
        }
    }
}

fn pat_is_err<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    pat: &'tcx Pat<'tcx>,
) -> Option<()> {
    match pat.kind {
        PatKind::TupleStruct(ref path, _, _) => {
            let Res::Def(DefKind::Ctor(CtorOf::Variant, _), ctor) =
                typeck.qpath_res(path, pat.hir_id)
            else {
                return None;
            };
            if Some(tcx.parent(ctor)) == tcx.lang_items().result_err_variant() {
                Some(())
            } else {
                None
            }
        }
        PatKind::Ref(inner, _, _) => pat_is_err(tcx, typeck, inner),
        _ => None,
    }
}

fn calls_borrow_on<'tcx>(
    typeck: &'tcx TypeckResults<'tcx>,
    expr: &'tcx Expr<'tcx>,
    receiver: HirId,
) -> Option<()> {
    struct BorrowFinder<'tcx> {
        typeck: &'tcx TypeckResults<'tcx>,
        receiver: HirId,
        found: Option<()>,
    }
    impl<'tcx> Visitor<'tcx> for BorrowFinder<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(()) = self.found {
                return;
            }
            if let ExprKind::MethodCall(segment, target, [], _) = expr.kind
                && let "borrow" | "borrow_and_update" = segment.ident.name.as_str()
                && local(self.typeck, target.peel_borrows()) == Some(self.receiver)
            {
                self.found = Some(());
                return;
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut finder = BorrowFinder {
        typeck,
        receiver,
        found: None,
    };
    finder.visit_expr(expr);
    finder.found
}

fn calls_borrow_in_block<'tcx>(
    typeck: &'tcx TypeckResults<'tcx>,
    block: &'tcx rustc_hir::Block<'tcx>,
    receiver: HirId,
) -> Option<()> {
    for stmt in block.stmts {
        match stmt.kind {
            StmtKind::Expr(expr) | StmtKind::Semi(expr) => {
                if let Some(()) = calls_borrow_on(typeck, expr, receiver) {
                    return Some(());
                }
            }
            StmtKind::Let(binding) => {
                if let Some(init) = binding.init
                    && let Some(()) = calls_borrow_on(typeck, init, receiver)
                {
                    return Some(());
                }
            }
            StmtKind::Item(_) => {}
        }
    }
    block
        .expr
        .and_then(|expr| calls_borrow_on(typeck, expr, receiver))
}

fn find_async_cleanup_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    expr: &'tcx Expr<'tcx>,
) -> Option<Span> {
    struct CleanupFinder<'tcx> {
        tcx: TyCtxt<'tcx>,
        typeck: &'tcx TypeckResults<'tcx>,
        found: Option<Span>,
    }
    impl<'tcx> Visitor<'tcx> for CleanupFinder<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(_) = self.found {
                return;
            }
            if let ExprKind::Closure(closure) = expr.kind {
                let body = self.tcx.hir_body(closure.body);
                self.visit_expr(body.value);
                return;
            }
            if let ExprKind::Match(scrutinee, _, MatchSource::AwaitDesugar) = expr.kind {
                let inner = match scrutinee.kind {
                    ExprKind::Call(_, [arg]) => arg,
                    _ => scrutinee,
                };
                if let Some(span) = cleanup_call_span(self.tcx, self.typeck, inner) {
                    self.found = Some(span);
                    return;
                }
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut finder = CleanupFinder {
        tcx,
        typeck,
        found: None,
    };
    finder.visit_expr(expr);
    finder.found
}

fn cleanup_call_span<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    expr: &'tcx Expr<'tcx>,
) -> Option<Span> {
    let expr = expr.peel_drop_temps();
    let name = match expr.kind {
        ExprKind::MethodCall(segment, _, _, _) => segment.ident.name,
        ExprKind::Call(callee, _) => {
            let ExprKind::Path(ref path) = callee.kind else {
                return None;
            };
            let Res::Def(DefKind::Fn | DefKind::AssocFn, def) =
                typeck.qpath_res(path, callee.hir_id)
            else {
                return None;
            };
            tcx.item_name(def)
        }
        _ => return None,
    };
    let text = name.as_str();
    if text.starts_with("abort")
        || text.starts_with("delete")
        || text.starts_with("release")
        || text.starts_with("cleanup")
    {
        Some(expr.span.source_callsite())
    } else {
        None
    }
}
