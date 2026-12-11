use rustc_data_structures::fx::FxHashMap;
use rustc_hir::def::{CtorOf, DefKind, Res};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{BinOpKind, Expr, ExprKind, HirId, Pat, PatExprKind, PatKind, StmtKind, UnOp};
use rustc_middle::ty::{self, TyCtxt, TypeckResults};
use rustc_span::{Span, sym};
use shapelint::{CompilerEvidence, LintError};

use crate::architecture::{Field, Site, local, visible_sites};
use crate::diagnostics::{self, Located, Sources};

pub(crate) fn findings(tcx: TyCtxt<'_>, sources: &Sources) -> Result<Vec<Located>, LintError> {
    let mut hits = Vec::new();
    for def in tcx.hir_body_owners() {
        let Some(body) = tcx.hir_maybe_body_owned_by(def) else {
            continue;
        };
        let root = tcx.typeck_root_def_id(def.to_def_id()).expect_local();
        let typeck = tcx.typeck(root);
        let mut finder = CorrelatedFinder {
            tcx,
            typeck,
            def,
            hits: &mut hits,
        };
        finder.visit_body(body);
    }

    let mut suppressions = FxHashMap::default();
    let visible = visible_sites(
        tcx,
        sources,
        &mut suppressions,
        "correlated-option-field",
        hits,
        |hit| Site {
            def: hit.def,
            span: hit.check_span,
        },
    )?;

    let mut reports = Vec::with_capacity(visible.len());
    for hit in visible {
        let mut fields = Vec::new();
        if let Some(option_local) = hit.option_field.as_local() {
            fields.push(
                Site {
                    def: option_local,
                    span: tcx.def_span(option_local),
                }
                .related(tcx, sources, "optional field".into())?,
            );
        }
        if let Some(sibling_local) = hit.sibling_field.as_local() {
            fields.push(
                Site {
                    def: sibling_local,
                    span: tcx.def_span(sibling_local),
                }
                .related(tcx, sources, "sibling field checked when `None`".into())?,
            );
        }
        reports.push(Located {
            def: hit.def,
            item_span: tcx.def_span(tcx.typeck_root_def_id(hit.def.to_def_id())),
            span: hit.check_span,
            evidence: CompilerEvidence::CorrelatedOptionField {
                owner: diagnostics::item(tcx, hit.owner),
                option_field: tcx.item_name(hit.option_field).to_string(),
                sibling_field: tcx.item_name(hit.sibling_field).to_string(),
                fields,
            },
        });
    }
    Ok(reports)
}

struct Hit {
    def: LocalDefId,
    owner: DefId,
    option_field: DefId,
    sibling_field: DefId,
    check_span: Span,
}

struct CorrelatedFinder<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    def: LocalDefId,
    hits: &'a mut Vec<Hit>,
}

struct OptionFieldProjection {
    base: HirId,
    owner: DefId,
    option_field: DefId,
}

struct OptionPredicate {
    projection: OptionFieldProjection,
    branch: Branch,
}

impl<'tcx> CorrelatedFinder<'_, 'tcx> {
    fn inspect_none_branch(
        &mut self,
        projection: OptionFieldProjection,
        branch: &'tcx Expr<'tcx>,
    ) {
        if let Some((sibling_field, check_span)) = find_sibling_emptiness_guard(
            self.tcx,
            self.typeck,
            projection.base,
            projection.owner,
            projection.option_field,
            branch,
        ) {
            self.hits.push(Hit {
                def: self.def,
                owner: projection.owner,
                option_field: projection.option_field,
                sibling_field,
                check_span,
            });
        }
    }

    fn option_field_projection(&self, expr: &'tcx Expr<'tcx>) -> Option<OptionFieldProjection> {
        let mut current = expr.peel_drop_temps().peel_borrows();
        loop {
            match current.kind {
                ExprKind::MethodCall(segment, receiver, [], _)
                    if let "as_ref" | "as_mut" | "as_deref" = segment.ident.name.as_str() =>
                {
                    current = receiver.peel_drop_temps().peel_borrows();
                }
                _ => break,
            }
        }
        let ExprKind::Field(receiver, _) = current.kind else {
            return None;
        };
        let field = Field::projected(self.typeck, receiver, current.hir_id)?;
        let field_ty = self.typeck.expr_ty(current).peel_refs();
        let ty::Adt(field_adt, _) = field_ty.kind() else {
            return None;
        };
        if !self.tcx.is_diagnostic_item(sym::Option, field_adt.did()) {
            return None;
        }
        let base = local(self.typeck, receiver.peel_borrows())?;
        let owner_adt = field.owner.ty_adt_def()?;
        Some(OptionFieldProjection {
            base,
            owner: owner_adt.did(),
            option_field: field.def,
        })
    }
}

impl<'tcx> Visitor<'tcx> for CorrelatedFinder<'_, 'tcx> {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        if !expr.span.from_expansion() {
            match expr.kind {
                ExprKind::Match(scrutinee, arms, _) => {
                    if let Some(projection) = self.option_field_projection(scrutinee) {
                        for arm in arms {
                            if let Some(()) = pat_matches_none(self.tcx, self.typeck, arm.pat) {
                                self.inspect_none_branch(
                                    OptionFieldProjection { ..projection },
                                    arm.body,
                                );
                            }
                        }
                    }
                }
                ExprKind::If(cond, then_expr, else_expr) => {
                    if let ExprKind::Let(let_expr) = cond.peel_drop_temps().kind
                        && let Some(projection) = self.option_field_projection(let_expr.init)
                    {
                        if let Some(()) = pat_matches_none(self.tcx, self.typeck, let_expr.pat) {
                            self.inspect_none_branch(projection, then_expr);
                        } else if let Some(()) =
                            pat_matches_some(self.tcx, self.typeck, let_expr.pat)
                            && let Some(else_branch) = else_expr
                        {
                            self.inspect_none_branch(projection, else_branch);
                        }
                    } else if let Some(predicate) = option_predicate_call(self, cond) {
                        match (predicate.branch, else_expr) {
                            (Branch::Then, _) => {
                                self.inspect_none_branch(predicate.projection, then_expr);
                            }
                            (Branch::Else, Some(else_branch)) => {
                                self.inspect_none_branch(predicate.projection, else_branch);
                            }
                            (Branch::Else, None) => {}
                        }
                    }
                }
                _ => {}
            }
        }
        intravisit::walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &'tcx rustc_hir::Stmt<'tcx>) {
        if !stmt.span.from_expansion()
            && let StmtKind::Let(binding) = stmt.kind
            && let (Some(init), Some(els)) = (binding.init, binding.els)
            && let Some(projection) = self.option_field_projection(init)
            && let Some(()) = pat_matches_some(self.tcx, self.typeck, binding.pat)
            && let Some((sibling_field, check_span)) = find_sibling_emptiness_guard_in_block(
                self.tcx,
                self.typeck,
                projection.base,
                projection.owner,
                projection.option_field,
                els,
            )
        {
            self.hits.push(Hit {
                def: self.def,
                owner: projection.owner,
                option_field: projection.option_field,
                sibling_field,
                check_span,
            });
        }
        intravisit::walk_stmt(self, stmt);
    }
}

enum Branch {
    Then,
    Else,
}

fn option_predicate_call<'tcx>(
    finder: &CorrelatedFinder<'_, 'tcx>,
    cond: &'tcx Expr<'tcx>,
) -> Option<OptionPredicate> {
    let cond = cond.peel_drop_temps();
    let (inner, negated) = match cond.kind {
        ExprKind::Unary(UnOp::Not, inner) => (inner.peel_drop_temps(), true),
        _ => (cond, false),
    };
    let ExprKind::MethodCall(segment, receiver, [], _) = inner.kind else {
        return None;
    };
    let projection = finder.option_field_projection(receiver)?;
    let branch = match (segment.ident.name.as_str(), negated) {
        ("is_none", false) | ("is_some", true) => Branch::Then,
        ("is_some", false) | ("is_none", true) => Branch::Else,
        _ => return None,
    };
    Some(OptionPredicate { projection, branch })
}

fn pat_matches_none<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    pat: &'tcx Pat<'tcx>,
) -> Option<()> {
    match pat.kind {
        PatKind::Expr(pat_expr) => {
            let PatExprKind::Path(ref path) = pat_expr.kind else {
                return None;
            };
            let Res::Def(DefKind::Ctor(CtorOf::Variant, _), ctor) =
                typeck.qpath_res(path, pat_expr.hir_id)
            else {
                return None;
            };
            if Some(tcx.parent(ctor)) == tcx.lang_items().option_none_variant() {
                Some(())
            } else {
                None
            }
        }
        PatKind::Ref(inner, _, _) => pat_matches_none(tcx, typeck, inner),
        PatKind::Or(pats) => pats
            .iter()
            .find_map(|inner| pat_matches_none(tcx, typeck, inner)),
        _ => None,
    }
}

fn pat_matches_some<'tcx>(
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
            if Some(tcx.parent(ctor)) == tcx.lang_items().option_some_variant() {
                Some(())
            } else {
                None
            }
        }
        PatKind::Ref(inner, _, _) => pat_matches_some(tcx, typeck, inner),
        _ => None,
    }
}

fn find_sibling_emptiness_guard<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    base: HirId,
    owner: DefId,
    option_field: DefId,
    expr: &'tcx Expr<'tcx>,
) -> Option<(DefId, Span)> {
    struct GuardSearch<'tcx> {
        tcx: TyCtxt<'tcx>,
        typeck: &'tcx TypeckResults<'tcx>,
        base: HirId,
        owner: DefId,
        option_field: DefId,
        found: Option<(DefId, Span)>,
    }
    impl<'tcx> Visitor<'tcx> for GuardSearch<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(_) = self.found {
                return;
            }
            if let ExprKind::If(cond, then_expr, else_expr) = expr.kind
                && let Some(sibling) = sibling_emptiness_check(
                    self.typeck,
                    self.base,
                    self.owner,
                    self.option_field,
                    cond,
                )
            {
                let then_fails = is_error_or_panic_branch(self.tcx, self.typeck, then_expr);
                let else_fails = else_expr
                    .and_then(|branch| is_error_or_panic_branch(self.tcx, self.typeck, branch));
                if let (Some(()), _) | (_, Some(())) = (then_fails, else_fails) {
                    self.found = Some((sibling, expr.span.source_callsite()));
                    return;
                }
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut search = GuardSearch {
        tcx,
        typeck,
        base,
        owner,
        option_field,
        found: None,
    };
    search.visit_expr(expr);
    search.found
}

fn find_sibling_emptiness_guard_in_block<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    base: HirId,
    owner: DefId,
    option_field: DefId,
    block: &'tcx rustc_hir::Block<'tcx>,
) -> Option<(DefId, Span)> {
    for stmt in block.stmts {
        if let StmtKind::Expr(expr) | StmtKind::Semi(expr) = stmt.kind
            && let Some(hit) =
                find_sibling_emptiness_guard(tcx, typeck, base, owner, option_field, expr)
        {
            return Some(hit);
        }
    }
    block
        .expr
        .and_then(|expr| find_sibling_emptiness_guard(tcx, typeck, base, owner, option_field, expr))
}

fn sibling_emptiness_check<'tcx>(
    typeck: &'tcx TypeckResults<'tcx>,
    base: HirId,
    owner: DefId,
    option_field: DefId,
    cond: &'tcx Expr<'tcx>,
) -> Option<DefId> {
    let cond = cond.peel_drop_temps();
    match cond.kind {
        ExprKind::Unary(UnOp::Not, inner) => {
            sibling_emptiness_check(typeck, base, owner, option_field, inner)
        }
        ExprKind::MethodCall(segment, receiver, [], _)
            if segment.ident.name.as_str() == "is_empty" =>
        {
            sibling_field_of(typeck, base, owner, option_field, receiver)
        }
        ExprKind::Binary(op, lhs, rhs)
            if match op.node {
                BinOpKind::Eq
                | BinOpKind::Ne
                | BinOpKind::Gt
                | BinOpKind::Lt
                | BinOpKind::Ge
                | BinOpKind::Le => true,
                _ => false,
            } =>
        {
            sibling_len_call(typeck, base, owner, option_field, lhs)
                .or_else(|| sibling_len_call(typeck, base, owner, option_field, rhs))
        }
        _ => None,
    }
}

fn sibling_len_call<'tcx>(
    typeck: &'tcx TypeckResults<'tcx>,
    base: HirId,
    owner: DefId,
    option_field: DefId,
    expr: &'tcx Expr<'tcx>,
) -> Option<DefId> {
    let ExprKind::MethodCall(segment, receiver, [], _) = expr.peel_drop_temps().kind else {
        return None;
    };
    if segment.ident.name.as_str() != "len" {
        return None;
    }
    sibling_field_of(typeck, base, owner, option_field, receiver)
}

fn sibling_field_of<'tcx>(
    typeck: &'tcx TypeckResults<'tcx>,
    base: HirId,
    owner: DefId,
    option_field: DefId,
    expr: &'tcx Expr<'tcx>,
) -> Option<DefId> {
    let expr = expr.peel_drop_temps().peel_borrows();
    let ExprKind::Field(receiver, _) = expr.kind else {
        return None;
    };
    if local(typeck, receiver.peel_borrows()) != Some(base) {
        return None;
    }
    let field = Field::projected(typeck, receiver, expr.hir_id)?;
    let field_owner = field.owner.ty_adt_def()?.did();
    if field_owner == owner && field.def != option_field {
        Some(field.def)
    } else {
        None
    }
}

fn is_error_or_panic_branch<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    expr: &'tcx Expr<'tcx>,
) -> Option<()> {
    let mut current = expr;
    while let ExprKind::Block(block, _) = current.kind {
        match (block.stmts, block.expr) {
            ([], Some(tail)) => current = tail,
            ([stmt], None) => match stmt.kind {
                StmtKind::Expr(inner) | StmtKind::Semi(inner) => current = inner,
                _ => break,
            },
            _ => break,
        }
    }
    let inner = match current.kind {
        ExprKind::Ret(Some(value)) => value.peel_drop_temps(),
        ExprKind::Ret(None) | ExprKind::Break(..) | ExprKind::Continue(..) => return None,
        _ => {
            if typeck.expr_ty(current).is_never() {
                return Some(());
            }
            current.peel_drop_temps()
        }
    };
    let ExprKind::Call(callee, _) = inner.kind else {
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
