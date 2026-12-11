use rustc_ast::ast::LitKind;
use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def::{CtorOf, DefKind, Res};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{Body, Expr, ExprKind, HirId, MatchSource, Node, Pat, PatKind};
use rustc_middle::ty::{self, TyCtxt, TypeckResults};
use rustc_span::{Span, kw, sym};
use shapelint::{CompilerEvidence, LintError};

use crate::architecture::{Field, Site, local, visible_sites};
use crate::diagnostics::{self, Located, Sources};
use crate::hir_rules;

pub(crate) fn findings(tcx: TyCtxt<'_>, sources: &Sources) -> Result<Vec<Located>, LintError> {
    let mut takes = Vec::new();
    let mut headers = Vec::new();
    let mut accepts = Vec::new();

    for def in tcx.hir_body_owners() {
        let Some(body) = tcx.hir_maybe_body_owned_by(def) else {
            continue;
        };
        let root = tcx.typeck_root_def_id(def.to_def_id()).expect_local();
        let typeck = tcx.typeck(root);

        if let Some(self_id) = mut_self_fallible_method(tcx, def, body) {
            collect_destructive_takes(tcx, typeck, def, self_id, body, &mut takes);
        }

        let mut visitor = IoVisitor {
            tcx,
            typeck,
            def,
            loop_depth: 0,
            headers: &mut headers,
            accepts: &mut accepts,
        };
        visitor.visit_body(body);
    }

    let ambients = collect_ambient_inputs_in_simulations(tcx);

    let mut suppressions = FxHashMap::default();
    let mut reports = Vec::new();

    let visible_takes = visible_sites(
        tcx,
        sources,
        &mut suppressions,
        "destructive-take-on-retry",
        takes,
        |hit| Site {
            def: hit.def,
            span: hit.take_span,
        },
    )?;
    for hit in visible_takes {
        let fallible = Site {
            def: hit.def,
            span: hit.fallible_span,
        }
        .related(tcx, sources, "error path can exit with default left in field".into())?;
        reports.push(Located {
            def: hit.def,
            item_span: tcx.def_span(tcx.typeck_root_def_id(hit.def.to_def_id())),
            span: hit.take_span,
            evidence: CompilerEvidence::DestructiveTakeOnRetry {
                field: tcx.item_name(hit.field).to_string(),
                fallible,
            },
        });
    }

    let visible_headers = visible_sites(
        tcx,
        sources,
        &mut suppressions,
        "first-only-list-header",
        headers,
        |hit| Site {
            def: hit.def,
            span: hit.span,
        },
    )?;
    for hit in visible_headers {
        reports.push(Located {
            def: hit.def,
            item_span: tcx.def_span(tcx.typeck_root_def_id(hit.def.to_def_id())),
            span: hit.span,
            evidence: CompilerEvidence::FirstOnlyListHeader {
                header: hit.header,
                method: hit.method,
            },
        });
    }

    let visible_accepts = visible_sites(
        tcx,
        sources,
        &mut suppressions,
        "unbounded-accept-error-retry",
        accepts,
        |hit| Site {
            def: hit.def,
            span: hit.span,
        },
    )?;
    for hit in visible_accepts {
        reports.push(Located {
            def: hit.def,
            item_span: tcx.def_span(tcx.typeck_root_def_id(hit.def.to_def_id())),
            span: hit.span,
            evidence: CompilerEvidence::UnboundedAcceptErrorRetry,
        });
    }

    let visible_ambients = visible_sites(
        tcx,
        sources,
        &mut suppressions,
        "ambient-input-in-simulation",
        ambients,
        |hit| Site {
            def: hit.def,
            span: hit.span,
        },
    )?;
    for hit in visible_ambients {
        reports.push(Located {
            def: hit.def,
            item_span: tcx.def_span(tcx.typeck_root_def_id(hit.def.to_def_id())),
            span: hit.span,
            evidence: CompilerEvidence::AmbientInputInSimulation {
                api: hit.api,
                entry: diagnostics::item(tcx, hit.entry.to_def_id()),
            },
        });
    }

    Ok(reports)
}

struct TakeHit {
    def: LocalDefId,
    field: DefId,
    take_span: Span,
    fallible_span: Span,
}

struct HeaderHit {
    def: LocalDefId,
    span: Span,
    header: String,
    method: String,
}

struct AcceptHit {
    def: LocalDefId,
    span: Span,
}

struct AmbientHit {
    def: LocalDefId,
    entry: LocalDefId,
    span: Span,
    api: String,
}

fn mut_self_fallible_method<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    body: &'tcx Body<'tcx>,
) -> Option<HirId> {
    let DefKind::AssocFn = tcx.def_kind(def) else {
        return None;
    };
    let sig = tcx.fn_sig(def).instantiate_identity().skip_binder();
    let first_input = sig.inputs().first()?;
    let ty::Ref(_, _, ty::Mutability::Mut) = first_input.kind() else {
        return None;
    };
    let output = sig.output();
    let is_result = match output.kind() {
        ty::Adt(adt, _) => tcx.is_diagnostic_item(sym::Result, adt.did()),
        ty::Coroutine(_, args) => match args.as_coroutine().return_ty().kind() {
            ty::Adt(adt, _) => tcx.is_diagnostic_item(sym::Result, adt.did()),
            _ => false,
        },
        _ => false,
    };
    if !is_result {
        return None;
    }
    let param = body.params.first()?;
    match param.pat.kind {
        PatKind::Binding(_, id, ident, None) if ident.name == kw::SelfLower => Some(id),
        _ => None,
    }
}

fn collect_destructive_takes<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    def: LocalDefId,
    self_id: HirId,
    body: &'tcx Body<'tcx>,
    out: &mut Vec<TakeHit>,
) {
    struct TakeVisitor<'tcx> {
        tcx: TyCtxt<'tcx>,
        typeck: &'tcx TypeckResults<'tcx>,
        self_id: HirId,
        taken_fields: Vec<(DefId, Span)>,
        restored_fields: FxHashSet<DefId>,
        fallible_exit: Option<Span>,
    }
    impl<'tcx> Visitor<'tcx> for TakeVisitor<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            match expr.kind {
                ExprKind::Call(callee, [arg]) if !expr.span.from_expansion() => {
                    if let ExprKind::Path(ref path) = callee.kind
                        && let Res::Def(DefKind::Fn, fn_def) =
                            self.typeck.qpath_res(path, callee.hir_id)
                        && self.tcx.item_name(fn_def).as_str() == "take"
                        && self.tcx.def_path_str(fn_def).contains("mem::take")
                        && let Some(field) = self_field_from_arg(self.typeck, self.self_id, arg)
                    {
                        self.taken_fields.push((field, expr.span));
                    }
                }
                ExprKind::Assign(lhs, _, _) => {
                    if let Some(field) = self_field_from_arg(self.typeck, self.self_id, lhs) {
                        self.restored_fields.insert(field);
                    }
                }
                ExprKind::Match(_, _, MatchSource::TryDesugar(_)) => {
                    if !self.taken_fields.is_empty() && let None = self.fallible_exit {
                        self.fallible_exit = Some(expr.span.source_callsite());
                    }
                }
                ExprKind::Ret(Some(value)) if !expr.span.from_expansion() => {
                    if !self.taken_fields.is_empty()
                        && let None = self.fallible_exit
                        && let Some(()) = expr_is_err_ctor(self.tcx, self.typeck, value)
                    {
                        self.fallible_exit = Some(expr.span);
                    }
                }
                _ => {}
            }
            intravisit::walk_expr(self, expr);
        }
    }

    let mut visitor = TakeVisitor {
        tcx,
        typeck,
        self_id,
        taken_fields: Vec::new(),
        restored_fields: FxHashSet::default(),
        fallible_exit: None,
    };
    visitor.visit_body(body);

    let Some(fallible_span) = visitor.fallible_exit else {
        return;
    };
    for (field, take_span) in visitor.taken_fields {
        if !visitor.restored_fields.contains(&field) && take_span.hi() <= fallible_span.lo() {
            out.push(TakeHit {
                def,
                field,
                take_span,
                fallible_span,
            });
        }
    }
}

fn self_field_from_arg<'tcx>(
    typeck: &'tcx TypeckResults<'tcx>,
    self_id: HirId,
    expr: &'tcx Expr<'tcx>,
) -> Option<DefId> {
    let expr = expr.peel_drop_temps().peel_borrows();
    let ExprKind::Field(receiver, _) = expr.kind else {
        return None;
    };
    if local(typeck, receiver.peel_borrows()) != Some(self_id) {
        return None;
    }
    let field = Field::projected(typeck, receiver, expr.hir_id)?;
    Some(field.def)
}

fn expr_is_err_ctor<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    expr: &'tcx Expr<'tcx>,
) -> Option<()> {
    let ExprKind::Call(callee, _) = expr.peel_drop_temps().kind else {
        return None;
    };
    let ExprKind::Path(ref path) = callee.kind else {
        return None;
    };
    let Res::Def(DefKind::Ctor(CtorOf::Variant, _), ctor) = typeck.qpath_res(path, callee.hir_id)
    else {
        return None;
    };
    if Some(tcx.parent(ctor)) == tcx.lang_items().result_err_variant() {
        Some(())
    } else {
        None
    }
}

struct IoVisitor<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    def: LocalDefId,
    loop_depth: usize,
    headers: &'a mut Vec<HeaderHit>,
    accepts: &'a mut Vec<AcceptHit>,
}

impl<'tcx> IoVisitor<'_, 'tcx> {
    fn check_list_header(&mut self, expr: &'tcx Expr<'tcx>) {
        let ExprKind::MethodCall(segment, receiver, [arg], _) = expr.kind else {
            return;
        };
        let method = match segment.ident.name.as_str() {
            "get" => "get",
            "remove" => "remove",
            _ => return,
        };
        let receiver_ty = self.typeck.expr_ty(receiver).peel_refs();
        let ty::Adt(adt, _) = receiver_ty.kind() else {
            return;
        };
        if self.tcx.item_name(adt.did()).as_str() != "HeaderMap" {
            return;
        }
        let Some(header) = list_header_name(self.tcx, self.typeck, arg) else {
            return;
        };
        if let Some(()) = result_is_presence_only(self.tcx, expr.hir_id) {
            return;
        }
        self.headers.push(HeaderHit {
            def: self.def,
            span: expr.span,
            header: header.to_owned(),
            method: method.to_owned(),
        });
    }

    fn check_accept_loop(&mut self, expr: &'tcx Expr<'tcx>) {
        if self.loop_depth == 0 {
            return;
        }
        let ExprKind::Match(scrutinee, arms, MatchSource::Normal) = expr.kind else {
            return;
        };
        let Some(()) = is_accept_call(scrutinee) else {
            return;
        };
        for arm in arms {
            let Some(()) = pat_is_err_variant(self.tcx, self.typeck, arm.pat) else {
                continue;
            };
            if let None = arm_handles_accept_error(arm.body) {
                self.accepts.push(AcceptHit {
                    def: self.def,
                    span: arm.span.source_callsite(),
                });
            }
        }
    }
}

impl<'tcx> Visitor<'tcx> for IoVisitor<'_, 'tcx> {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        let in_loop = match expr.kind {
            ExprKind::Loop(..) => {
                self.loop_depth += 1;
                Some(())
            }
            _ => None,
        };
        if !expr.span.from_expansion() {
            self.check_list_header(expr);
            self.check_accept_loop(expr);
        }
        intravisit::walk_expr(self, expr);
        if let Some(()) = in_loop {
            self.loop_depth -= 1;
        }
    }
}

fn list_header_name<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    arg: &'tcx Expr<'tcx>,
) -> Option<&'static str> {
    let arg = arg.peel_drop_temps().peel_borrows();
    match arg.kind {
        ExprKind::Lit(lit) => match lit.node {
            LitKind::Str(sym, _) => match sym.as_str().to_ascii_lowercase().as_str() {
                "if-match" => Some("if-match"),
                "if-none-match" => Some("if-none-match"),
                _ => None,
            },
            _ => None,
        },
        ExprKind::Path(ref path) => {
            if let Res::Def(DefKind::Const, def) = typeck.qpath_res(path, arg.hir_id) {
                match tcx.item_name(def).as_str() {
                    "IF_MATCH" => Some("IF_MATCH"),
                    "IF_NONE_MATCH" => Some("IF_NONE_MATCH"),
                    _ => None,
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

fn result_is_presence_only(tcx: TyCtxt<'_>, id: HirId) -> Option<()> {
    let Node::Expr(parent) = tcx.parent_hir_node(id) else {
        return None;
    };
    match parent.kind {
        ExprKind::MethodCall(segment, _, [], _) => match segment.ident.name.as_str() {
            "is_some" | "is_none" => Some(()),
            _ => None,
        },
        _ => None,
    }
}

fn is_accept_call(expr: &Expr<'_>) -> Option<()> {
    let mut current = expr.peel_drop_temps();
    if let ExprKind::Match(scrutinee, _, MatchSource::AwaitDesugar) = current.kind {
        current = match scrutinee.kind {
            ExprKind::Call(_, [arg]) => arg.peel_drop_temps(),
            _ => scrutinee.peel_drop_temps(),
        };
    }
    let ExprKind::MethodCall(segment, _, _, _) = current.kind else {
        return None;
    };
    if segment.ident.name.as_str() == "accept" {
        Some(())
    } else {
        None
    }
}

fn pat_is_err_variant<'tcx>(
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
        PatKind::Ref(inner, _, _) => pat_is_err_variant(tcx, typeck, inner),
        _ => None,
    }
}

fn arm_handles_accept_error(expr: &Expr<'_>) -> Option<()> {
    struct HandlerCheck {
        handled: Option<()>,
    }
    impl<'tcx> Visitor<'tcx> for HandlerCheck {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(()) = self.handled {
                return;
            }
            match expr.kind {
                ExprKind::Break(..) | ExprKind::Ret(..) => {
                    self.handled = Some(());
                    return;
                }
                ExprKind::MethodCall(segment, _, _, _) => {
                    if let "kind" | "raw_os_error" | "sleep" | "backoff" =
                        segment.ident.name.as_str()
                    {
                        self.handled = Some(());
                        return;
                    }
                }
                ExprKind::Call(callee, _) => {
                    if let ExprKind::Path(rustc_hir::QPath::Resolved(_, path)) = callee.kind
                        && let Some(last) = path.segments.last()
                        && let "sleep" | "yield_now" | "sleep_until" = last.ident.name.as_str()
                    {
                        self.handled = Some(());
                        return;
                    }
                }
                ExprKind::AssignOp(..) => {
                    self.handled = Some(());
                    return;
                }
                _ => {}
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut check = HandlerCheck { handled: None };
    check.visit_expr(expr);
    check.handled
}

fn collect_ambient_inputs_in_simulations(tcx: TyCtxt<'_>) -> Vec<AmbientHit> {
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
    if entries.is_empty() {
        return Vec::new();
    }

    let mut reachable_from: FxHashMap<LocalDefId, LocalDefId> = FxHashMap::default();
    for entry in entries {
        let mut stack = vec![entry];
        while let Some(current) = stack.pop() {
            if reachable_from.contains_key(&current) {
                continue;
            }
            reachable_from.insert(current, entry);
            if let Some(callees) = call_graph.get(&current) {
                stack.extend(callees.iter().copied());
            }
        }
    }

    let mut hits = Vec::new();
    for (def, entry) in reachable_from {
        let Some(body) = tcx.hir_maybe_body_owned_by(def) else {
            continue;
        };
        let root = tcx.typeck_root_def_id(def.to_def_id()).expect_local();
        let typeck = tcx.typeck(root);
        let mut finder = AmbientFinder {
            tcx,
            typeck,
            def,
            entry,
            hits: &mut hits,
        };
        finder.visit_body(body);
    }
    hits
}

struct AmbientFinder<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    def: LocalDefId,
    entry: LocalDefId,
    hits: &'a mut Vec<AmbientHit>,
}

impl<'tcx> Visitor<'tcx> for AmbientFinder<'_, 'tcx> {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        if !expr.span.from_expansion()
            && let ExprKind::Call(callee, _) = expr.kind
            && let ExprKind::Path(ref path) = callee.kind
            && let Res::Def(DefKind::Fn | DefKind::AssocFn, fn_def) =
                self.typeck.qpath_res(path, callee.hir_id)
        {
            let full = self.tcx.def_path_str(fn_def);
            let ambient = match full.as_str() {
                "std::time::SystemTime::now" | "std::time::Instant::now" | "std::process::id" => {
                    Some(full)
                }
                _ if full.ends_with("SystemTime::now")
                    || full.ends_with("OsRng::default")
                    || full.ends_with("::thread_rng")
                    || full.ends_with("::getrandom")
                    || full.ends_with("Uuid::new_v4") =>
                {
                    Some(full)
                }
                _ => None,
            };
            if let Some(api) = ambient {
                self.hits.push(AmbientHit {
                    def: self.def,
                    entry: self.entry,
                    span: expr.span,
                    api,
                });
            }
        }
        intravisit::walk_expr(self, expr);
    }
}
