use rustc_ast::ast::LitKind;
use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def::{CtorOf, DefKind, Res};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{
    Block, Body, Expr, ExprKind, HirId, MatchSource, Node, Pat, PatKind, StmtKind,
};
use rustc_middle::ty::{self, IntTy, Ty, TyCtxt, TypeckResults, UintTy};
use rustc_span::{Span, kw, sym};
use shapelint::{CompilerEvidence, LintError};

use crate::architecture::{Field, Site, local, visible_sites};
use crate::diagnostics::{self, Located, Sources};

pub(crate) fn findings(tcx: TyCtxt<'_>, sources: &Sources) -> Result<Vec<Located>, LintError> {
    let mut hits: Vec<FindingRecord> = Vec::new();

    collect_item_level_findings(tcx, &mut hits);

    for def in tcx.hir_body_owners() {
        let Some(body) = tcx.hir_maybe_body_owned_by(def) else {
            continue;
        };
        let root = tcx.typeck_root_def_id(def.to_def_id()).expect_local();
        let typeck = tcx.typeck(root);

        check_panicking_from_impl(tcx, typeck, def, body, &mut hits);
        check_defaulted_persistence_load(tcx, typeck, def, body, &mut hits);
        check_mutually_exclusive_maps(tcx, typeck, def, body, &mut hits);
        check_strict_wire_enum_parse(tcx, typeck, def, body, &mut hits);

        let entry = if tcx.def_kind(def) == DefKind::Fn && tcx.item_name(def).as_str() == "main" {
            EntryPoint::Main
        } else {
            EntryPoint::Other
        };
        let mut visitor = BodyVisitor {
            tcx,
            typeck,
            def,
            entry,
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

fn collect_item_level_findings(tcx: TyCtxt<'_>, hits: &mut Vec<FindingRecord>) {
    let free_items = tcx.hir_crate_items(()).free_items();
    for local_def in free_items {
        let def = local_def.owner_id.def_id;
        let DefKind::Impl { of_trait: true } = tcx.def_kind(def) else {
            continue;
        };
        let Some(trait_def) = tcx.impl_opt_trait_id(def) else {
            continue;
        };
        if tcx.lang_items().drop_trait() == Some(trait_def) {
            let self_ty = tcx.type_of(def).instantiate_identity().skip_normalization();
            if let ty::Adt(adt, _) = self_ty.kind()
                && adt.is_struct()
                && let Some(struct_local) = adt.did().as_local()
            {
                for field in &adt.non_enum_variant().fields {
                    let field_ty = tcx
                        .type_of(field.did)
                        .instantiate_identity()
                        .skip_normalization();
                    if field_ty.is_bool() {
                        hits.push(FindingRecord {
                            rule: "bool-armed-drop-guard",
                            def: struct_local,
                            span: tcx.def_span(field.did),
                            evidence: CompilerEvidence::BoolArmedDropGuard {
                                owner: diagnostics::item(tcx, adt.did()),
                                field: tcx.item_name(field.did).to_string(),
                            },
                        });
                    }
                }
            }
        }
        if tcx.is_diagnostic_item(sym::From, trait_def) {
            let trait_ref = tcx
                .impl_trait_ref(def)
                .instantiate_identity()
                .skip_normalization();
            let self_ty = trait_ref.self_ty();
            let Some(from_ty) = trait_ref.args.types().nth(1) else {
                continue;
            };
            if let ty::Adt(adt, _) = self_ty.kind()
                && adt.is_enum()
                && adt.did().is_local()
                && let Some(()) = contains_bool_ty(from_ty)
            {
                hits.push(FindingRecord {
                    rule: "bool-roundtrip-enum",
                    def,
                    span: tcx.def_span(def),
                    evidence: CompilerEvidence::BoolRoundtripEnum {
                        enum_name: diagnostics::item(tcx, adt.did()),
                    },
                });
            }
        }
    }
}

fn contains_bool_ty(ty: Ty<'_>) -> Option<()> {
    match ty.kind() {
        ty::Bool => Some(()),
        ty::Tuple(elems) if elems.iter().any(|elem| elem.is_bool()) => Some(()),
        _ => None,
    }
}

fn check_panicking_from_impl<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    def: LocalDefId,
    body: &'tcx Body<'tcx>,
    hits: &mut Vec<FindingRecord>,
) {
    let DefKind::AssocFn = tcx.def_kind(def) else {
        return;
    };
    let parent = tcx.local_parent(def);
    let DefKind::Impl { of_trait: true } = tcx.def_kind(parent) else {
        return;
    };
    let Some(trait_def) = tcx.impl_opt_trait_id(parent) else {
        return;
    };
    if !tcx.is_diagnostic_item(sym::From, trait_def) {
        return;
    }
    let trait_ref = tcx
        .impl_trait_ref(parent)
        .instantiate_identity()
        .skip_normalization();
    let Some(source_ty) = trait_ref.args.types().nth(1) else {
        return;
    };
    let is_external_or_raw = match source_ty.peel_refs().kind() {
        ty::Adt(adt, _) => !adt.did().is_local(),
        ty::Str | ty::Slice(_) => true,
        _ => false,
    };
    if !is_external_or_raw {
        return;
    }

    struct PanicFinder<'tcx> {
        tcx: TyCtxt<'tcx>,
        typeck: &'tcx TypeckResults<'tcx>,
        found: Option<Span>,
    }
    impl<'tcx> Visitor<'tcx> for PanicFinder<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(_) = self.found {
                return;
            }
            if !expr.span.from_expansion()
                && let ExprKind::MethodCall(segment, _, _, _) = expr.kind
                && let "unwrap" | "expect" = segment.ident.name.as_str()
            {
                self.found = Some(expr.span);
                return;
            }
            if self.typeck.expr_ty(expr).is_never()
                && let Some(()) = span_is_panic_macro(self.tcx, expr.span)
            {
                self.found = Some(expr.span.source_callsite());
                return;
            }
            intravisit::walk_expr(self, expr);
        }
    }

    let mut finder = PanicFinder {
        tcx,
        typeck,
        found: None,
    };
    finder.visit_body(body);
    if let Some(span) = finder.found {
        hits.push(FindingRecord {
            rule: "panicking-from-impl",
            def,
            span,
            evidence: CompilerEvidence::PanickingFromImpl {
                source_ty: source_ty.to_string(),
            },
        });
    }
}

fn span_is_panic_macro(tcx: TyCtxt<'_>, span: Span) -> Option<()> {
    let mut ctxt = span.ctxt();
    while !ctxt.is_root() {
        let data = ctxt.outer_expn_data();
        if let Some(macro_def) = data.macro_def_id
            && let "panic" | "unreachable" = tcx.item_name(macro_def).as_str()
        {
            return Some(());
        }
        ctxt = data.call_site.ctxt();
    }
    None
}

fn check_defaulted_persistence_load<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    def: LocalDefId,
    body: &'tcx Body<'tcx>,
    hits: &mut Vec<FindingRecord>,
) {
    let DefKind::AssocFn = tcx.def_kind(def) else {
        return;
    };
    let parent = tcx.local_parent(def);
    let DefKind::Trait = tcx.def_kind(parent) else {
        return;
    };
    let trait_name = tcx.item_name(parent).to_string();
    let persistence_trait = trait_name.contains("Store")
        || trait_name.contains("Repo")
        || trait_name.contains("Storage")
        || trait_name.contains("Persistence")
        || trait_name.contains("Db")
        || trait_name.contains("Backend");
    if !persistence_trait {
        return;
    }
    let method_name = tcx.item_name(def).to_string();
    if !method_name.starts_with("load")
        && !method_name.starts_with("read")
        && !method_name.starts_with("get")
        && !method_name.starts_with("list")
    {
        return;
    }
    let expr = peel_single_block_expr(body.value);
    let ExprKind::Call(callee, [arg]) = expr.kind else {
        return;
    };
    let ExprKind::Path(ref path) = callee.kind else {
        return;
    };
    let Res::Def(DefKind::Ctor(CtorOf::Variant, _), ctor) =
        typeck.qpath_res(path, callee.hir_id)
    else {
        return;
    };
    if Some(tcx.parent(ctor)) != tcx.lang_items().result_ok_variant() {
        return;
    }
    if let Some(()) = is_empty_default_expr(tcx, typeck, arg) {
        hits.push(FindingRecord {
            rule: "defaulted-persistence-load",
            def,
            span: tcx.def_span(def),
            evidence: CompilerEvidence::DefaultedPersistenceLoad {
                trait_name,
                method: method_name,
            },
        });
    }
}

fn peel_single_block_expr<'tcx>(mut expr: &'tcx Expr<'tcx>) -> &'tcx Expr<'tcx> {
    while let ExprKind::Block(block, _) = expr.kind {
        if block.stmts.is_empty()
            && let Some(tail) = block.expr
        {
            expr = tail;
        } else {
            break;
        }
    }
    expr.peel_drop_temps()
}

fn is_empty_default_expr<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    expr: &'tcx Expr<'tcx>,
) -> Option<()> {
    let expr = expr.peel_drop_temps();
    match expr.kind {
        ExprKind::Path(ref path) => {
            if let Res::Def(DefKind::Ctor(CtorOf::Variant, _), ctor) =
                typeck.qpath_res(path, expr.hir_id)
                && Some(tcx.parent(ctor)) == tcx.lang_items().option_none_variant()
            {
                return Some(());
            }
            None
        }
        ExprKind::Call(callee, []) => {
            let ExprKind::Path(ref path) = callee.kind else {
                return None;
            };
            let Res::Def(DefKind::AssocFn | DefKind::Fn, def) =
                typeck.qpath_res(path, callee.hir_id)
            else {
                return None;
            };
            if let "new" | "default" = tcx.item_name(def).as_str() {
                Some(())
            } else {
                None
            }
        }
        _ => None,
    }
}

fn check_mutually_exclusive_maps<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    def: LocalDefId,
    body: &'tcx Body<'tcx>,
    hits: &mut Vec<FindingRecord>,
) {
    let DefKind::AssocFn = tcx.def_kind(def) else {
        return;
    };
    let Some(param) = body.params.first() else {
        return;
    };
    let PatKind::Binding(_, self_id, ident, None) = param.pat.kind else {
        return;
    };
    if ident.name != kw::SelfLower {
        return;
    }

    struct MapOps<'tcx> {
        tcx: TyCtxt<'tcx>,
        typeck: &'tcx TypeckResults<'tcx>,
        self_id: HirId,
        inserts: Vec<(DefId, DefId, Span)>,
        removes: Vec<(DefId, DefId, Span)>,
    }
    impl<'tcx> Visitor<'tcx> for MapOps<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if !expr.span.from_expansion()
                && let ExprKind::MethodCall(segment, receiver, _, _) = expr.kind
            {
                let method = segment.ident.name.as_str();
                if let "insert" | "remove" = method
                    && let ExprKind::Field(base, _) = receiver.peel_drop_temps().peel_borrows().kind
                    && local(self.typeck, base.peel_borrows()) == Some(self.self_id)
                    && let Some(field) =
                        Field::projected(self.typeck, base, receiver.peel_drop_temps().peel_borrows().hir_id)
                    && let ty::Adt(field_adt, _) = self.typeck.expr_ty(receiver).peel_refs().kind()
                    && let "HashMap" | "BTreeMap" | "HashSet" | "BTreeSet" | "FxHashMap"
                    | "FxHashSet" | "IndexMap" | "IndexSet" =
                        self.tcx.item_name(field_adt.did()).as_str()
                    && let Some(owner_adt) = field.owner.ty_adt_def()
                {
                    if method == "insert" {
                        self.inserts.push((owner_adt.did(), field.def, expr.span));
                    } else {
                        self.removes.push((owner_adt.did(), field.def, expr.span));
                    }
                }
            }
            intravisit::walk_expr(self, expr);
        }
    }

    let mut ops = MapOps {
        tcx,
        typeck,
        self_id,
        inserts: Vec::new(),
        removes: Vec::new(),
    };
    ops.visit_body(body);

    let mut emitted = FxHashSet::default();
    for (owner, ins_field, ins_span) in &ops.inserts {
        for (rem_owner, rem_field, _) in &ops.removes {
            if owner == rem_owner && ins_field != rem_field && emitted.insert((*ins_field, *rem_field))
            {
                hits.push(FindingRecord {
                    rule: "mutually-exclusive-sibling-maps",
                    def,
                    span: *ins_span,
                    evidence: CompilerEvidence::MutuallyExclusiveSiblingMaps {
                        owner: diagnostics::item(tcx, *owner),
                        first: tcx.item_name(*ins_field).to_string(),
                        second: tcx.item_name(*rem_field).to_string(),
                    },
                });
            }
        }
    }
}

fn check_strict_wire_enum_parse<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    def: LocalDefId,
    body: &'tcx Body<'tcx>,
    hits: &mut Vec<FindingRecord>,
) {
    match tcx.def_kind(def) {
        DefKind::Fn | DefKind::AssocFn => {}
        _ => return,
    }
    let name = tcx.item_name(def);
    let fname = name.as_str();
    if !fname.starts_with("parse_")
        && !fname.starts_with("decode_")
        && !fname.starts_with("from_wire")
        && !fname.starts_with("from_str")
    {
        return;
    }
    let output = tcx.fn_sig(def).instantiate_identity().skip_binder().output();
    let ty::Adt(opt_adt, args) = output.kind() else {
        return;
    };
    if !tcx.is_diagnostic_item(sym::Option, opt_adt.did()) {
        return;
    }
    let Some(inner) = args.types().next() else {
        return;
    };
    let ty::Adt(enum_adt, _) = inner.kind() else {
        return;
    };
    if !enum_adt.is_enum() {
        return;
    }

    struct WireNoneFinder<'tcx> {
        tcx: TyCtxt<'tcx>,
        typeck: &'tcx TypeckResults<'tcx>,
        found: Option<Span>,
    }
    impl<'tcx> Visitor<'tcx> for WireNoneFinder<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(_) = self.found {
                return;
            }
            if !expr.span.from_expansion()
                && let ExprKind::Match(scrutinee, arms, MatchSource::Normal) = expr.kind
            {
                let scrut_ty = self.typeck.expr_ty(scrutinee).peel_refs();
                if scrut_ty.is_str() || scrut_ty.is_integral() {
                    for arm in arms {
                        if let PatKind::Wild = arm.pat.kind
                            && let Some(()) = is_empty_default_expr(self.tcx, self.typeck, arm.body)
                        {
                            self.found = Some(arm.span);
                            return;
                        }
                    }
                }
            }
            intravisit::walk_expr(self, expr);
        }
    }

    let mut finder = WireNoneFinder {
        tcx,
        typeck,
        found: None,
    };
    finder.visit_body(body);
    if let Some(span) = finder.found {
        hits.push(FindingRecord {
            rule: "strict-wire-enum-parse",
            def,
            span,
            evidence: CompilerEvidence::StrictWireEnumParse {
                enum_name: diagnostics::item(tcx, enum_adt.did()),
            },
        });
    }
}

enum EntryPoint {
    Main,
    Other,
}

struct BodyVisitor<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    def: LocalDefId,
    entry: EntryPoint,
    hits: &'a mut Vec<FindingRecord>,
}

impl<'tcx> BodyVisitor<'_, 'tcx> {
    fn check_map_err_wildcard(&mut self, expr: &'tcx Expr<'tcx>) {
        let ExprKind::MethodCall(segment, receiver, [arg], _) = expr.kind else {
            return;
        };
        if segment.ident.name.as_str() != "map_err" {
            return;
        }
        let ExprKind::Closure(closure) = arg.kind else {
            return;
        };
        let closure_body = self.tcx.hir_body(closure.body);
        let [param] = closure_body.params else {
            return;
        };
        let PatKind::Wild = param.pat.kind else {
            return;
        };
        let ty::Adt(res_adt, args) = self.typeck.expr_ty(receiver).peel_refs().kind() else {
            return;
        };
        if !self.tcx.is_diagnostic_item(sym::Result, res_adt.did()) {
            return;
        }
        let Some(err_ty) = args.types().nth(1) else {
            return;
        };
        let ty::Adt(err_adt, _) = err_ty.kind() else {
            return;
        };
        // Exempt `core::fmt::Error`, which is a payload-free marker required by `fmt::Display`.
        if let ty::Adt(out_res, out_args) = self.typeck.expr_ty(expr).kind()
            && self.tcx.is_diagnostic_item(sym::Result, out_res.did())
            && let Some(out_err) = out_args.types().nth(1)
            && let ty::Adt(out_err_adt, _) = out_err.kind()
            && self.tcx.def_path_str(out_err_adt.did()).ends_with("fmt::Error")
        {
            return;
        }
        if err_adt.is_enum() && let Some(_) = err_adt.variants().iter().nth(1) {
            self.hits.push(FindingRecord {
                rule: "map-err-wildcard",
                def: self.def,
                span: expr.span,
                evidence: CompilerEvidence::MapErrWildcard {
                    error_ty: diagnostics::item(self.tcx, err_adt.did()),
                },
            });
        }
    }

    fn check_silent_zero_repair(&mut self, expr: &'tcx Expr<'tcx>) {
        let ExprKind::MethodCall(segment, receiver, [arg], _) = expr.kind else {
            return;
        };
        if segment.ident.name.as_str() != "max" {
            return;
        }
        let ExprKind::Lit(lit) = arg.peel_drop_temps().kind else {
            return;
        };
        let LitKind::Int(val, _) = lit.node else {
            return;
        };
        if val.get() != 1 {
            return;
        }
        let recv = receiver.peel_drop_temps().peel_borrows();
        let ExprKind::Field(base, _) = recv.kind else {
            return;
        };
        let ty::Uint(_) = self.typeck.expr_ty(recv).kind() else {
            return;
        };
        let Some(field) = Field::projected(self.typeck, base, recv.hir_id) else {
            return;
        };
        if !self.tcx.visibility(field.def).is_public() {
            return;
        }
        let Some(owner_adt) = field.owner.ty_adt_def() else {
            return;
        };
        self.hits.push(FindingRecord {
            rule: "silent-zero-repair",
            def: self.def,
            span: expr.span,
            evidence: CompilerEvidence::SilentZeroRepair {
                owner: diagnostics::item(self.tcx, owner_adt.did()),
                field: self.tcx.item_name(field.def).to_string(),
            },
        });
    }

    fn check_narrowing_const_cast(&mut self, expr: &'tcx Expr<'tcx>) {
        let ExprKind::Cast(operand, _) = expr.kind else {
            return;
        };
        let ExprKind::Path(ref path) = operand.peel_drop_temps().kind else {
            return;
        };
        let Res::Def(DefKind::Const | DefKind::AssocConst, const_def) =
            self.typeck.qpath_res(path, operand.hir_id)
        else {
            return;
        };
        let from_ty = self.typeck.expr_ty(operand);
        let to_ty = self.typeck.expr_ty(expr);
        if self.tcx.item_name(const_def).as_str() == "MAX"
            && let Some(()) = is_lossless_non_negative_cast(from_ty, to_ty)
        {
            return;
        }
        if let Some(()) = is_narrowing_or_sign_change(from_ty, to_ty) {
            self.hits.push(FindingRecord {
                rule: "narrowing-as-cast-on-const",
                def: self.def,
                span: expr.span,
                evidence: CompilerEvidence::NarrowingAsCastOnConst {
                    from_ty: from_ty.to_string(),
                    to_ty: to_ty.to_string(),
                },
            });
        }
    }

    fn check_wildcard_local_enum(&mut self, expr: &'tcx Expr<'tcx>) {
        let ExprKind::Match(scrutinee, arms, MatchSource::Normal) = expr.kind else {
            return;
        };
        let Some(_) = arms.get(1) else {
            return;
        };
        let ty::Adt(adt, _) = self.typeck.expr_ty(scrutinee).peel_refs().kind() else {
            return;
        };
        if !adt.is_enum() || !adt.did().is_local() || adt.is_variant_list_non_exhaustive() {
            return;
        }
        let total_variants = adt.variants().len();
        let Some(_) = adt.variants().iter().nth(1) else {
            return;
        };
        let mut explicit_variants = FxHashSet::default();
        for arm in arms {
            if arm.guard.is_none() {
                collect_matched_variants(self.tcx, self.typeck, arm.pat, &mut explicit_variants);
            }
        }
        if explicit_variants.is_empty() {
            return;
        }
        let hidden_variants = total_variants.saturating_sub(explicit_variants.len());
        let majority_explicit = explicit_variants.len() > 1
            && explicit_variants.len().saturating_mul(2) >= total_variants;

        for arm in arms {
            if !arm.span.from_expansion()
                && arm.guard.is_none()
                && let Some(()) = matches_wild_only(arm.pat)
            {
                let single_hidden = hidden_variants == 1;
                let active_majority =
                    majority_explicit && is_passive_wildcard_body(self.tcx, self.typeck, arm.body).is_none();
                if single_hidden || active_majority {
                    self.hits.push(FindingRecord {
                        rule: "wildcard-arm-on-local-enum",
                        def: self.def,
                        span: arm.pat.span,
                        evidence: CompilerEvidence::WildcardArmOnLocalEnum {
                            enum_name: diagnostics::item(self.tcx, adt.did()),
                        },
                    });
                }
            }
        }
    }

    fn check_ok_question_on_decode(&mut self, expr: &'tcx Expr<'tcx>) {
        let ExprKind::Match(scrutinee, _, MatchSource::TryDesugar(_)) = expr.kind else {
            return;
        };
        let inner = match scrutinee.kind {
            ExprKind::Call(_, [arg]) => arg.peel_drop_temps(),
            _ => scrutinee.peel_drop_temps(),
        };
        let ExprKind::MethodCall(segment, receiver, [], _) = inner.kind else {
            return;
        };
        if segment.ident.name.as_str() != "ok" {
            return;
        }
        let recv = receiver.peel_drop_temps();
        let callee_name = match recv.kind {
            ExprKind::MethodCall(seg, _, _, _) => seg.ident.name.to_string(),
            ExprKind::Call(callee, _) => {
                let ExprKind::Path(ref path) = callee.kind else {
                    return;
                };
                let Res::Def(DefKind::Fn | DefKind::AssocFn, def) =
                    self.typeck.qpath_res(path, callee.hir_id)
                else {
                    return;
                };
                self.tcx.item_name(def).to_string()
            }
            _ => return,
        };
        let decode_like = callee_name.starts_with("decode")
            || callee_name.starts_with("parse")
            || callee_name.starts_with("from_slice")
            || callee_name.starts_with("from_bytes")
            || callee_name.starts_with("from_str")
            || callee_name.starts_with("deserialize");
        if decode_like {
            self.hits.push(FindingRecord {
                rule: "ok-question-on-decode",
                def: self.def,
                span: expr.span.source_callsite(),
                evidence: CompilerEvidence::OkQuestionOnDecode {
                    callee: callee_name,
                },
            });
        }
    }

    fn check_main_discards_server_result(&mut self, expr: &'tcx Expr<'tcx>) {
        let EntryPoint::Main = self.entry else {
            return;
        };
        let callee = match expr.kind {
            ExprKind::MethodCall(segment, _, _, _) => segment.ident.name.to_string(),
            ExprKind::Call(callee, _) => {
                let ExprKind::Path(ref path) = callee.kind else {
                    return;
                };
                let Res::Def(DefKind::Fn | DefKind::AssocFn, def) =
                    self.typeck.qpath_res(path, callee.hir_id)
                else {
                    return;
                };
                self.tcx.item_name(def).to_string()
            }
            _ => return,
        };
        if callee != "serve" && callee != "run" && callee != "start" && callee != "listen" {
            return;
        }
        let ty::Adt(adt, _) = self.typeck.expr_ty(expr).kind() else {
            return;
        };
        if !self.tcx.is_diagnostic_item(sym::Result, adt.did()) {
            return;
        }
        if let Some(()) = expr_result_discarded(self.tcx, expr.hir_id) {
            self.hits.push(FindingRecord {
                rule: "bin-main-discards-server-result",
                def: self.def,
                span: expr.span,
                evidence: CompilerEvidence::BinMainDiscardsServerResult { callee },
            });
        }
    }

    fn check_guard_disarmed_in_block(&mut self, block: &'tcx Block<'tcx>) {
        let mut disarmed: Option<(Span, String)> = None;
        for stmt in block.stmts {
            if let Some((span, ref method)) = disarmed
                && let Some(()) = stmt_has_try_or_err_return(self.tcx, self.typeck, stmt)
            {
                self.hits.push(FindingRecord {
                    rule: "guard-disarmed-before-result",
                    def: self.def,
                    span,
                    evidence: CompilerEvidence::GuardDisarmedBeforeResult {
                        method: method.clone(),
                    },
                });
                return;
            }
            if let StmtKind::Expr(expr) | StmtKind::Semi(expr) = stmt.kind
                && !expr.span.from_expansion()
                && let ExprKind::MethodCall(segment, _, _, _) = expr.peel_drop_temps().kind
                && let "disarm" | "defuse" = segment.ident.name.as_str()
            {
                disarmed = Some((expr.span, segment.ident.name.to_string()));
            }
        }
    }
}

impl<'tcx> Visitor<'tcx> for BodyVisitor<'_, 'tcx> {
    fn visit_block(&mut self, block: &'tcx Block<'tcx>) {
        self.check_guard_disarmed_in_block(block);
        intravisit::walk_block(self, block);
    }

    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        if !expr.span.from_expansion() {
            self.check_map_err_wildcard(expr);
            self.check_silent_zero_repair(expr);
            self.check_narrowing_const_cast(expr);
            self.check_wildcard_local_enum(expr);
            self.check_main_discards_server_result(expr);
        }
        self.check_ok_question_on_decode(expr);
        intravisit::walk_expr(self, expr);
    }
}

fn matches_wild_only(pat: &Pat<'_>) -> Option<()> {
    match pat.kind {
        PatKind::Wild => Some(()),
        _ => None,
    }
}

fn pat_is_irrefutable(pat: &Pat<'_>) -> Option<()> {
    match pat.kind {
        PatKind::Wild | PatKind::Binding(_, _, _, None) => Some(()),
        PatKind::Binding(_, _, _, Some(inner)) | PatKind::Ref(inner, _, _) => {
            pat_is_irrefutable(inner)
        }
        PatKind::Tuple(elems, _) => {
            for elem in elems {
                pat_is_irrefutable(elem)?;
            }
            Some(())
        }
        _ => None,
    }
}

fn collect_matched_variants<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    pat: &'tcx Pat<'tcx>,
    out: &mut FxHashSet<DefId>,
) {
    match pat.kind {
        PatKind::Expr(pat_expr) => {
            if let rustc_hir::PatExprKind::Path(ref path) = pat_expr.kind
                && let Res::Def(DefKind::Ctor(CtorOf::Variant, _), ctor) =
                    typeck.qpath_res(path, pat_expr.hir_id)
            {
                out.insert(tcx.parent(ctor));
            }
        }
        PatKind::TupleStruct(ref path, subpats, _) => {
            if subpats.iter().all(|p| pat_is_irrefutable(p).is_some())
                && let Res::Def(DefKind::Ctor(CtorOf::Variant, _), ctor) =
                    typeck.qpath_res(path, pat.hir_id)
            {
                out.insert(tcx.parent(ctor));
            }
        }
        PatKind::Struct(ref path, fields, _) => {
            if fields.iter().all(|f| pat_is_irrefutable(f.pat).is_some())
                && let Res::Def(DefKind::Variant, variant) = typeck.qpath_res(path, pat.hir_id)
            {
                out.insert(variant);
            }
        }
        PatKind::Ref(inner, _, _) => collect_matched_variants(tcx, typeck, inner, out),
        PatKind::Binding(_, _, _, Some(inner)) => collect_matched_variants(tcx, typeck, inner, out),
        PatKind::Or(pats) => {
            for inner in pats {
                collect_matched_variants(tcx, typeck, inner, out);
            }
        }
        _ => {}
    }
}

fn is_passive_wildcard_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    expr: &'tcx Expr<'tcx>,
) -> Option<()> {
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
    let current = current.peel_drop_temps();
    match current.kind {
        ExprKind::Tup([]) | ExprKind::Continue(_) | ExprKind::Break(..) | ExprKind::Ret(None) => {
            Some(())
        }
        ExprKind::Lit(lit) if let LitKind::Bool(false) = lit.node => Some(()),
        ExprKind::Ret(Some(inner)) => is_passive_wildcard_body(tcx, typeck, inner),
        ExprKind::Path(ref path) => {
            if let Res::Def(DefKind::Ctor(CtorOf::Variant, _), ctor) =
                typeck.qpath_res(path, current.hir_id)
                && Some(tcx.parent(ctor)) == tcx.lang_items().option_none_variant()
            {
                Some(())
            } else {
                None
            }
        }
        ExprKind::Call(callee, _) => {
            let ExprKind::Path(ref path) = callee.kind else {
                return None;
            };
            let Res::Def(DefKind::Ctor(CtorOf::Variant, _), ctor) =
                typeck.qpath_res(path, callee.hir_id)
            else {
                return None;
            };
            if Some(tcx.parent(ctor)) == tcx.lang_items().result_err_variant() {
                Some(())
            } else {
                None
            }
        }
        _ => None,
    }
}

fn is_lossless_non_negative_cast(from: Ty<'_>, to: Ty<'_>) -> Option<()> {
    let width = |ty: Ty<'_>| -> Option<(bool, u16)> {
        match ty.kind() {
            ty::Int(IntTy::I8) => Some((true, 8)),
            ty::Int(IntTy::I16) => Some((true, 16)),
            ty::Int(IntTy::I32) => Some((true, 32)),
            ty::Int(IntTy::I64) => Some((true, 64)),
            ty::Int(IntTy::I128) => Some((true, 128)),
            ty::Int(IntTy::Isize) => Some((true, 64)),
            ty::Uint(UintTy::U8) => Some((false, 8)),
            ty::Uint(UintTy::U16) => Some((false, 16)),
            ty::Uint(UintTy::U32) => Some((false, 32)),
            ty::Uint(UintTy::U64) => Some((false, 64)),
            ty::Uint(UintTy::U128) => Some((false, 128)),
            ty::Uint(UintTy::Usize) => Some((false, 64)),
            _ => None,
        }
    };
    let (from_signed, from_bits) = width(from)?;
    let (to_signed, to_bits) = width(to)?;
    if from_signed && !to_signed && to_bits >= from_bits {
        Some(())
    } else {
        None
    }
}

fn is_narrowing_or_sign_change(from: Ty<'_>, to: Ty<'_>) -> Option<()> {
    let width = |ty: Ty<'_>| -> Option<(bool, u16)> {
        match ty.kind() {
            ty::Int(IntTy::I8) => Some((true, 8)),
            ty::Int(IntTy::I16) => Some((true, 16)),
            ty::Int(IntTy::I32) => Some((true, 32)),
            ty::Int(IntTy::I64) => Some((true, 64)),
            ty::Int(IntTy::I128) => Some((true, 128)),
            ty::Int(IntTy::Isize) => Some((true, 64)),
            ty::Uint(UintTy::U8) => Some((false, 8)),
            ty::Uint(UintTy::U16) => Some((false, 16)),
            ty::Uint(UintTy::U32) => Some((false, 32)),
            ty::Uint(UintTy::U64) => Some((false, 64)),
            ty::Uint(UintTy::U128) => Some((false, 128)),
            ty::Uint(UintTy::Usize) => Some((false, 64)),
            _ => None,
        }
    };
    let (from_signed, from_bits) = width(from)?;
    let (to_signed, to_bits) = width(to)?;
    if to_bits < from_bits || from_signed != to_signed {
        Some(())
    } else {
        None
    }
}

fn expr_result_discarded(tcx: TyCtxt<'_>, mut id: HirId) -> Option<()> {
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

fn stmt_has_try_or_err_return<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    stmt: &'tcx rustc_hir::Stmt<'tcx>,
) -> Option<()> {
    struct TryFinder<'tcx> {
        tcx: TyCtxt<'tcx>,
        typeck: &'tcx TypeckResults<'tcx>,
        found: Option<()>,
    }
    impl<'tcx> Visitor<'tcx> for TryFinder<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(()) = self.found {
                return;
            }
            match expr.kind {
                ExprKind::Match(_, _, MatchSource::TryDesugar(_)) => {
                    self.found = Some(());
                    return;
                }
                ExprKind::Ret(Some(value)) => {
                    if let ExprKind::Call(callee, _) = value.peel_drop_temps().kind
                        && let ExprKind::Path(ref path) = callee.kind
                        && let Res::Def(DefKind::Ctor(CtorOf::Variant, _), ctor) =
                            self.typeck.qpath_res(path, callee.hir_id)
                        && Some(self.tcx.parent(ctor)) == self.tcx.lang_items().result_err_variant()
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
    let mut finder = TryFinder {
        tcx,
        typeck,
        found: None,
    };
    finder.visit_stmt(stmt);
    finder.found
}
