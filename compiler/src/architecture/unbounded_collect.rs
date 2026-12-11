use rustc_data_structures::fx::FxHashMap;
use rustc_hir::def_id::LocalDefId;
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{BinOpKind, Block, Expr, ExprKind, StmtKind};
use rustc_middle::ty::{self, Ty, TyCtxt, TypeckResults};
use rustc_span::Span;
use shapelint::{CompilerEvidence, LintError};

use crate::architecture::{Site, visible_sites};
use crate::diagnostics::{Located, Sources};

pub(crate) fn findings(tcx: TyCtxt<'_>, sources: &Sources) -> Result<Vec<Located>, LintError> {
    let mut hits = Vec::new();
    for def in tcx.hir_body_owners() {
        let Some(body) = tcx.hir_maybe_body_owned_by(def) else {
            continue;
        };
        let root = tcx.typeck_root_def_id(def.to_def_id()).expect_local();
        let typeck = tcx.typeck(root);
        let mut finder = CollectFinder {
            tcx,
            typeck,
            def,
            has_size_guard: None,
            hits: &mut hits,
        };
        finder.visit_body(body);
    }

    let mut suppressions = FxHashMap::default();
    let visible = visible_sites(
        tcx,
        sources,
        &mut suppressions,
        "unbounded-body-collect",
        hits,
        |hit| Site {
            def: hit.def,
            span: hit.span,
        },
    )?;

    let mut reports = Vec::with_capacity(visible.len());
    for hit in visible {
        reports.push(Located {
            def: hit.def,
            item_span: tcx.def_span(tcx.typeck_root_def_id(hit.def.to_def_id())),
            span: hit.span,
            evidence: CompilerEvidence::UnboundedBodyCollect { method: hit.method },
        });
    }
    Ok(reports)
}

struct Hit {
    def: LocalDefId,
    span: Span,
    method: String,
}

struct CollectFinder<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    def: LocalDefId,
    has_size_guard: Option<()>,
    hits: &'a mut Vec<Hit>,
}

impl<'tcx> Visitor<'tcx> for CollectFinder<'_, 'tcx> {
    fn visit_block(&mut self, block: &'tcx Block<'tcx>) {
        let previous = self.has_size_guard;
        for stmt in block.stmts {
            self.visit_stmt(stmt);
            if let StmtKind::Expr(expr) | StmtKind::Semi(expr) = stmt.kind
                && let ExprKind::If(cond, then_expr, None) = expr.kind
                && self.typeck.expr_ty(then_expr).is_never()
                && let Some(()) = cond_checks_size(cond)
            {
                self.has_size_guard = Some(());
            }
        }
        if let Some(expr) = block.expr {
            self.visit_expr(expr);
        }
        self.has_size_guard = previous;
    }

    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        if !expr.span.from_expansion()
            && let ExprKind::If(cond, then_expr, else_expr) = expr.kind
            && let Some(()) = cond_checks_size(cond)
        {
            self.visit_expr(cond);
            let previous = self.has_size_guard;
            self.has_size_guard = Some(());
            self.visit_expr(then_expr);
            self.has_size_guard = previous;
            if let Some(else_branch) = else_expr {
                self.visit_expr(else_branch);
            }
            return;
        }
        if !expr.span.from_expansion()
            && let None = self.has_size_guard
            && let ExprKind::MethodCall(segment, receiver, _, _) = expr.kind
        {
            let method = segment.ident.name.as_str();
            let receiver_ty = self.typeck.expr_ty(receiver).peel_refs();
            if let Some(name) =
                unbounded_collect_method(self.tcx, self.typeck, expr, method, receiver_ty)
            {
                self.hits.push(Hit {
                    def: self.def,
                    span: expr.span,
                    method: name.to_owned(),
                });
            }
        }
        intravisit::walk_expr(self, expr);
    }
}

fn unbounded_collect_method<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    expr: &'tcx Expr<'tcx>,
    method: &str,
    receiver_ty: Ty<'tcx>,
) -> Option<&'static str> {
    match method {
        "read_to_end" => {
            if let Some(()) = bounded_or_in_memory_reader(tcx, receiver_ty) {
                return None;
            }
            Some("read_to_end")
        }
        "read_to_string" => {
            if let Some(()) = bounded_or_in_memory_reader(tcx, receiver_ty) {
                return None;
            }
            Some("read_to_string")
        }
        "bytes" => {
            let ty::Adt(adt, _) = receiver_ty.kind() else {
                return None;
            };
            if tcx.item_name(adt.did()).as_str() == "GetResult" {
                Some("GetResult::bytes")
            } else {
                None
            }
        }
        "collect" => {
            if let Some(()) = bounded_or_in_memory_reader(tcx, receiver_ty) {
                return None;
            }
            let def = typeck.type_dependent_def_id(expr.hir_id)?;
            let trait_def = tcx.trait_of_assoc(def)?;
            if tcx.item_name(trait_def).as_str() == "BodyExt" {
                Some("BodyExt::collect")
            } else {
                None
            }
        }
        _ => None,
    }
}

fn bounded_or_in_memory_reader<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<()> {
    match ty.kind() {
        ty::Slice(_) | ty::Array(..) | ty::Str => Some(()),
        ty::Adt(adt, _) => match tcx.item_name(adt.did()).as_str() {
            "Take" | "Limited" | "Cursor" | "VecDeque" | "Bytes" => Some(()),
            _ => None,
        },
        _ => None,
    }
}

fn cond_checks_size(expr: &Expr<'_>) -> Option<()> {
    struct SizeCheck {
        found: Option<()>,
    }
    impl<'tcx> Visitor<'tcx> for SizeCheck {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(()) = self.found {
                return;
            }
            if let ExprKind::Binary(op, lhs, rhs) = expr.kind
                && let BinOpKind::Lt
                | BinOpKind::Le
                | BinOpKind::Gt
                | BinOpKind::Ge
                | BinOpKind::Eq
                | BinOpKind::Ne = op.node
                && let Some(()) = mentions_size(lhs).or_else(|| mentions_size(rhs))
            {
                self.found = Some(());
                return;
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut check = SizeCheck { found: None };
    check.visit_expr(expr);
    check.found
}

fn mentions_size(expr: &Expr<'_>) -> Option<()> {
    struct NameFinder {
        found: Option<()>,
    }
    impl<'tcx> Visitor<'tcx> for NameFinder {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(()) = self.found {
                return;
            }
            match expr.kind {
                ExprKind::Field(_, ident) => {
                    if let "size" | "len" | "length" | "content_length" = ident.name.as_str() {
                        self.found = Some(());
                        return;
                    }
                }
                ExprKind::MethodCall(segment, _, _, _) => {
                    if let "size" | "len" | "content_length" | "size_hint" | "upper" =
                        segment.ident.name.as_str()
                    {
                        self.found = Some(());
                        return;
                    }
                }
                _ => {}
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut finder = NameFinder { found: None };
    finder.visit_expr(expr);
    finder.found
}
