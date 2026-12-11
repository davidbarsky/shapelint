use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def::{CtorOf, DefKind, Res};
use rustc_hir::def_id::LocalDefId;
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{Body, Expr, ExprKind, HirId, MatchSource, Pat, PatKind, StmtKind};
use rustc_middle::ty::{self, TyCtxt, TypeckResults};
use rustc_span::{Span, sym};
use shapelint::{CompilerEvidence, LintError};

use crate::architecture::{Site, local, visible_sites};
use crate::diagnostics::{self, Located, Sources};

pub(crate) fn findings(tcx: TyCtxt<'_>, sources: &Sources) -> Result<Vec<Located>, LintError> {
    let mut hits: Vec<FindingRecord> = Vec::new();

    for def in tcx.hir_body_owners() {
        let Some(body) = tcx.hir_maybe_body_owned_by(def) else {
            continue;
        };
        let root = tcx.typeck_root_def_id(def.to_def_id()).expect_local();
        let typeck = tcx.typeck(root);
        let in_test_or_verify = is_test_or_verifier(tcx, def);

        check_zip_without_len(typeck, def, body, &mut hits);
        if let Some(()) = in_test_or_verify {
            check_len_only_result_assert(tcx, typeck, def, body, &mut hits);
            check_one_sided_expected(typeck, def, body, &mut hits);
            check_vacuous_oracle_skip(tcx, typeck, def, body, &mut hits);
            check_string_matched_error(tcx, typeck, def, body, &mut hits);
        }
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

fn is_test_or_verifier(tcx: TyCtxt<'_>, def: LocalDefId) -> Option<()> {
    let name = tcx.opt_item_name(def)?;
    let text = name.as_str();
    if text.starts_with("test_")
        || text.starts_with("verify")
        || text.contains("oracle")
        || text.starts_with("check_")
    {
        return Some(());
    }
    let path = tcx.def_path_str(def);
    if path.contains("::tests::") {
        return Some(());
    }
    None
}

fn check_zip_without_len<'tcx>(
    _typeck: &'tcx TypeckResults<'tcx>,
    def: LocalDefId,
    body: &'tcx Body<'tcx>,
    hits: &mut Vec<FindingRecord>,
) {
    struct ZipCheck {
        has_len_call: Option<()>,
        compared_zips: Vec<Span>,
    }
    impl<'tcx> Visitor<'tcx> for ZipCheck {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            match expr.kind {
                ExprKind::MethodCall(segment, receiver, args, _) => {
                    let method = segment.ident.name.as_str();
                    if method == "len" {
                        self.has_len_call = Some(());
                    } else if let "all" | "any" = method
                        && let Some(zip_span) = expr_contains_zip(receiver)
                        && let [arg] = args
                        && let Some(()) = expr_has_equality(arg)
                    {
                        self.compared_zips.push(zip_span);
                    }
                }
                ExprKind::Match(scrutinee, [arm], MatchSource::ForLoopDesugar) => {
                    if let Some(zip_span) = expr_contains_zip(scrutinee)
                        && let Some(()) = expr_has_equality(arm.body)
                    {
                        self.compared_zips.push(zip_span);
                    }
                }
                _ => {}
            }
            intravisit::walk_expr(self, expr);
        }
    }

    let mut check = ZipCheck {
        has_len_call: None,
        compared_zips: Vec::new(),
    };
    check.visit_body(body);
    if let None = check.has_len_call {
        for span in check.compared_zips {
            hits.push(FindingRecord {
                rule: "zip-compare-without-length-check",
                def,
                span,
                evidence: CompilerEvidence::ZipCompareWithoutLengthCheck,
            });
        }
    }
}

fn expr_contains_zip(expr: &Expr<'_>) -> Option<Span> {
    struct ZipFinder {
        found: Option<Span>,
    }
    impl<'tcx> Visitor<'tcx> for ZipFinder {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(_) = self.found {
                return;
            }
            if !expr.span.from_expansion()
                && let ExprKind::MethodCall(segment, _, _, _) = expr.kind
                && segment.ident.name.as_str() == "zip"
            {
                self.found = Some(expr.span);
                return;
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut finder = ZipFinder { found: None };
    finder.visit_expr(expr);
    finder.found
}

fn expr_has_equality(expr: &Expr<'_>) -> Option<()> {
    struct EqFinder {
        found: Option<()>,
    }
    impl<'tcx> Visitor<'tcx> for EqFinder {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(()) = self.found {
                return;
            }
            if let ExprKind::Binary(op, _, _) = expr.kind
                && let rustc_hir::BinOpKind::Eq | rustc_hir::BinOpKind::Ne = op.node
            {
                self.found = Some(());
                return;
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut finder = EqFinder { found: None };
    finder.visit_expr(expr);
    finder.found
}

fn body_has_equality_or_assert(body: &Body<'_>) -> Option<()> {
    struct EqFinder {
        found: Option<()>,
    }
    impl<'tcx> Visitor<'tcx> for EqFinder {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(()) = self.found {
                return;
            }
            if let ExprKind::Binary(op, _, _) = expr.kind
                && let rustc_hir::BinOpKind::Eq | rustc_hir::BinOpKind::Ne = op.node
            {
                self.found = Some(());
                return;
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut finder = EqFinder { found: None };
    finder.visit_body(body);
    finder.found
}

fn check_len_only_result_assert<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    def: LocalDefId,
    body: &'tcx Body<'tcx>,
    hits: &mut Vec<FindingRecord>,
) {
    struct LenResultCheck<'tcx> {
        tcx: TyCtxt<'tcx>,
        typeck: &'tcx TypeckResults<'tcx>,
        len_checked: Vec<(HirId, Span)>,
        iterated: FxHashSet<HirId>,
    }
    impl<'tcx> Visitor<'tcx> for LenResultCheck<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let ExprKind::MethodCall(segment, receiver, _, _) = expr.kind {
                let method = segment.ident.name.as_str();
                if let Some(binding) = local(self.typeck, receiver.peel_drop_temps().peel_borrows())
                {
                    if method == "len"
                        && let Some(()) = is_vec_of_result(self.tcx, self.typeck.expr_ty(receiver))
                    {
                        self.len_checked.push((binding, expr.span.source_callsite()));
                    } else if let "iter" | "into_iter" | "all" | "any" = method {
                        self.iterated.insert(binding);
                    }
                }
            }
            intravisit::walk_expr(self, expr);
        }
    }

    let mut check = LenResultCheck {
        tcx,
        typeck,
        len_checked: Vec::new(),
        iterated: FxHashSet::default(),
    };
    check.visit_body(body);
    for (binding, span) in check.len_checked {
        if !check.iterated.contains(&binding) {
            hits.push(FindingRecord {
                rule: "len-only-result-assert",
                def,
                span,
                evidence: CompilerEvidence::LenOnlyResultAssert,
            });
        }
    }
}

fn is_vec_of_result<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>) -> Option<()> {
    let inner = match ty.peel_refs().kind() {
        ty::Slice(elem) | ty::Array(elem, _) => *elem,
        ty::Adt(adt, args) if tcx.item_name(adt.did()).as_str() == "Vec" => {
            args.types().next()?
        }
        _ => return None,
    };
    let ty::Adt(elem_adt, _) = inner.peel_refs().kind() else {
        return None;
    };
    if tcx.is_diagnostic_item(sym::Result, elem_adt.did()) {
        Some(())
    } else {
        None
    }
}

fn check_one_sided_expected<'tcx>(
    typeck: &'tcx TypeckResults<'tcx>,
    def: LocalDefId,
    body: &'tcx Body<'tcx>,
    hits: &mut Vec<FindingRecord>,
) {
    struct ExpectedCheck<'tcx> {
        typeck: &'tcx TypeckResults<'tcx>,
        loop_depth: usize,
        has_len: Option<()>,
        gets_in_loop: Vec<Span>,
    }
    impl<'tcx> Visitor<'tcx> for ExpectedCheck<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            let entered = match expr.kind {
                ExprKind::Loop(..) => {
                    self.loop_depth += 1;
                    Some(())
                }
                _ => None,
            };
            if let ExprKind::MethodCall(segment, receiver, _, _) = expr.kind {
                match segment.ident.name.as_str() {
                    "len" => self.has_len = Some(()),
                    "get" if self.loop_depth > 0 && !expr.span.from_expansion() => {
                        if let ty::Adt(_, _) = self.typeck.expr_ty(receiver).peel_refs().kind() {
                            self.gets_in_loop.push(expr.span);
                        }
                    }
                    _ => {}
                }
            }
            intravisit::walk_expr(self, expr);
            if let Some(()) = entered {
                self.loop_depth -= 1;
            }
        }
    }

    let mut check = ExpectedCheck {
        typeck,
        loop_depth: 0,
        has_len: None,
        gets_in_loop: Vec::new(),
    };
    check.visit_body(body);
    if let None = check.has_len
        && let Some(&first_get) = check.gets_in_loop.first()
        && let Some(()) = body_has_equality_or_assert(body)
    {
        hits.push(FindingRecord {
            rule: "one-sided-expected-check",
            def,
            span: first_get,
            evidence: CompilerEvidence::OneSidedExpectedCheck,
        });
    }
}

fn check_vacuous_oracle_skip<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    def: LocalDefId,
    body: &'tcx Body<'tcx>,
    hits: &mut Vec<FindingRecord>,
) {
    struct SkipFinder<'tcx> {
        tcx: TyCtxt<'tcx>,
        typeck: &'tcx TypeckResults<'tcx>,
        skips: Vec<Span>,
    }
    impl<'tcx> Visitor<'tcx> for SkipFinder<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if !expr.span.from_expansion()
                && let ExprKind::Match(_, arms, MatchSource::Normal) = expr.kind
            {
                for arm in arms {
                    if let Some(()) = pat_is_err_wild(self.tcx, self.typeck, arm.pat)
                        && let Some(()) = is_vacuous_skip_body(arm.body)
                    {
                        self.skips.push(arm.span);
                    }
                }
            }
            intravisit::walk_expr(self, expr);
        }
    }

    let mut finder = SkipFinder {
        tcx,
        typeck,
        skips: Vec::new(),
    };
    finder.visit_body(body);
    for span in finder.skips {
        hits.push(FindingRecord {
            rule: "vacuous-oracle-skip",
            def,
            span,
            evidence: CompilerEvidence::VacuousOracleSkip,
        });
    }
}

fn pat_is_err_wild<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    pat: &'tcx Pat<'tcx>,
) -> Option<()> {
    let PatKind::TupleStruct(ref path, [inner], _) = pat.kind else {
        return None;
    };
    let PatKind::Wild = inner.kind else {
        return None;
    };
    let Res::Def(DefKind::Ctor(CtorOf::Variant, _), ctor) = typeck.qpath_res(path, pat.hir_id)
    else {
        return None;
    };
    if Some(tcx.parent(ctor)) == tcx.lang_items().result_err_variant() {
        Some(())
    } else {
        None
    }
}

fn is_vacuous_skip_body(expr: &Expr<'_>) -> Option<()> {
    let mut current = expr;
    while let ExprKind::Block(block, _) = current.kind {
        match (block.stmts, block.expr) {
            ([], None) => return Some(()),
            ([], Some(tail)) => current = tail,
            ([stmt], None) => match stmt.kind {
                StmtKind::Expr(inner) | StmtKind::Semi(inner) => current = inner,
                _ => return None,
            },
            _ => return None,
        }
    }
    match current.kind {
        ExprKind::Ret(None) | ExprKind::Continue(_) | ExprKind::Tup([]) => Some(()),
        _ => None,
    }
}

fn check_string_matched_error<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    def: LocalDefId,
    body: &'tcx Body<'tcx>,
    hits: &mut Vec<FindingRecord>,
) {
    struct StrErrFinder<'tcx> {
        tcx: TyCtxt<'tcx>,
        typeck: &'tcx TypeckResults<'tcx>,
        found: Vec<(Span, String)>,
    }
    impl<'tcx> Visitor<'tcx> for StrErrFinder<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if !expr.span.from_expansion()
                && let ExprKind::MethodCall(outer, receiver, _, _) = expr.kind
                && outer.ident.name.as_str() == "contains"
                && let ExprKind::MethodCall(inner, err_expr, [], _) =
                    receiver.peel_drop_temps().kind
                && inner.ident.name.as_str() == "to_string"
                && let ty::Adt(adt, _) = self.typeck.expr_ty(err_expr).peel_refs().kind()
                && adt.is_enum()
                && adt.did().is_local()
            {
                self.found
                    .push((expr.span, diagnostics::item(self.tcx, adt.did())));
            }
            intravisit::walk_expr(self, expr);
        }
    }

    let mut finder = StrErrFinder {
        tcx,
        typeck,
        found: Vec::new(),
    };
    finder.visit_body(body);
    for (span, error_ty) in finder.found {
        hits.push(FindingRecord {
            rule: "string-matched-error-in-test",
            def,
            span,
            evidence: CompilerEvidence::StringMatchedErrorInTest { error_ty },
        });
    }
}
