use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def::{CtorOf, DefKind, Res};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{Expr, ExprKind, Pat, PatExprKind, PatKind, StmtKind};
use rustc_middle::ty::{self, Ty, TyCtxt, TypeckResults};
use rustc_span::Span;
use shapelint::{CompilerEvidence, LintError};

use crate::architecture::{Site, visible_sites};
use crate::diagnostics::{self, Located, Sources};

pub(crate) fn findings(tcx: TyCtxt<'_>, sources: &Sources) -> Result<Vec<Located>, LintError> {
    let mut constructions: FxHashMap<DefId, Vec<Site>> = FxHashMap::default();
    let mut arms = Vec::new();

    for def in tcx.hir_body_owners() {
        let Some(body) = tcx.hir_maybe_body_owned_by(def) else {
            continue;
        };
        let root = tcx.typeck_root_def_id(def.to_def_id()).expect_local();
        let typeck = tcx.typeck(root);
        let mut collector = PhaseCollector {
            tcx,
            typeck,
            def,
            constructions: &mut constructions,
            arms: &mut arms,
        };
        collector.visit_body(body);
    }

    let mut candidates = Vec::new();
    for arm in arms {
        let adt = tcx.adt_def(arm.enum_def);
        let Some(_) = adt.variants().iter().nth(1) else {
            continue;
        };
        let variant = adt.variant_with_id(arm.variant_def);
        let inaccessible_payload = variant.fields.iter().find_map(|field| {
            inaccessible_adt(
                tcx,
                tcx.type_of(field.did)
                    .instantiate_identity()
                    .skip_normalization(),
                arm.fn_def,
            )
        });

        if let Some(payload_def) = inaccessible_payload {
            let ctors = constructions
                .get(&arm.variant_def)
                .cloned()
                .unwrap_or_default();
            candidates.push(Candidate {
                fn_def: arm.fn_def,
                enum_def: arm.enum_def,
                variant_def: arm.variant_def,
                arm_span: arm.arm_span,
                reason: format!(
                    "variant carries `{}`, which is inaccessible in this scope",
                    diagnostics::item(tcx, payload_def)
                ),
                constructors: ctors,
            });
            continue;
        }

        if tcx.visibility(arm.enum_def).is_public() {
            continue;
        }
        let Some(macro_name) = arm.unreachable_macro else {
            continue;
        };
        let Some(ctors) = constructions.get(&arm.variant_def) else {
            continue;
        };
        if ctors.is_empty() {
            continue;
        }
        if ctors.iter().any(|site| site.def == arm.fn_def) {
            continue;
        }
        candidates.push(Candidate {
            fn_def: arm.fn_def,
            enum_def: arm.enum_def,
            variant_def: arm.variant_def,
            arm_span: arm.arm_span,
            reason: format!(
                "arm calls `{macro_name}!()` because this variant is only constructed in another phase"
            ),
            constructors: ctors.clone(),
        });
    }

    let mut suppressions = FxHashMap::default();
    let visible = visible_sites(
        tcx,
        sources,
        &mut suppressions,
        "phase-bleed-variant",
        candidates,
        |candidate| Site {
            def: candidate.fn_def,
            span: candidate.arm_span,
        },
    )?;

    let mut reports = Vec::with_capacity(visible.len());
    for candidate in visible {
        let mut constructors = Vec::new();
        let mut seen = FxHashSet::default();
        for site in candidate.constructors {
            let source_span = site.span.source_callsite();
            if seen.insert((site.def, source_span)) {
                constructors.push(
                    Site {
                        def: site.def,
                        span: source_span,
                    }
                    .related(tcx, sources, "constructed in another phase here".into())?,
                );
            }
        }
        reports.push(Located {
            def: candidate.fn_def,
            item_span: tcx.def_span(tcx.typeck_root_def_id(candidate.fn_def.to_def_id())),
            span: candidate.arm_span,
            evidence: CompilerEvidence::PhaseBleedVariant {
                owner: diagnostics::item(tcx, candidate.enum_def.to_def_id()),
                variant: tcx.item_name(candidate.variant_def).to_string(),
                reason: candidate.reason,
                constructors,
            },
        });
    }
    Ok(reports)
}

struct VariantArm {
    fn_def: LocalDefId,
    enum_def: LocalDefId,
    variant_def: DefId,
    arm_span: Span,
    unreachable_macro: Option<&'static str>,
}

struct Candidate {
    fn_def: LocalDefId,
    enum_def: LocalDefId,
    variant_def: DefId,
    arm_span: Span,
    reason: String,
    constructors: Vec<Site>,
}

struct PhaseCollector<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    def: LocalDefId,
    constructions: &'a mut FxHashMap<DefId, Vec<Site>>,
    arms: &'a mut Vec<VariantArm>,
}

impl<'tcx> Visitor<'tcx> for PhaseCollector<'_, 'tcx> {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        match expr.kind {
            ExprKind::Path(ref path) => {
                if let Res::Def(DefKind::Ctor(CtorOf::Variant, _), ctor) =
                    self.typeck.qpath_res(path, expr.hir_id)
                {
                    let variant = self.tcx.parent(ctor);
                    if variant.is_local() {
                        self.constructions.entry(variant).or_default().push(Site {
                            def: self.def,
                            span: expr.span,
                        });
                    }
                }
            }
            ExprKind::Struct(ref path, _, _) => {
                if let Res::Def(DefKind::Variant, variant) =
                    self.typeck.qpath_res(path, expr.hir_id)
                    && variant.is_local()
                {
                    self.constructions.entry(variant).or_default().push(Site {
                        def: self.def,
                        span: expr.span,
                    });
                }
            }
            ExprKind::Match(_, arms, _) if !expr.span.from_expansion() => {
                for arm in arms {
                    if arm.span.from_expansion() || arm.guard.is_some() {
                        continue;
                    }
                    let unreachable_macro = unreachable_macro_name(self.tcx, self.typeck, arm.body);
                    let mut variants = Vec::new();
                    collect_pattern_variants(self.tcx, self.typeck, arm.pat, &mut variants);
                    for (enum_def, variant_def) in variants {
                        self.arms.push(VariantArm {
                            fn_def: self.def,
                            enum_def,
                            variant_def,
                            arm_span: arm.pat.span,
                            unreachable_macro,
                        });
                    }
                }
            }
            _ => {}
        }
        intravisit::walk_expr(self, expr);
    }
}

fn collect_pattern_variants<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    pat: &'tcx Pat<'tcx>,
    out: &mut Vec<(LocalDefId, DefId)>,
) {
    match pat.kind {
        PatKind::Expr(pat_expr) => {
            if let PatExprKind::Path(ref path) = pat_expr.kind
                && let Res::Def(DefKind::Ctor(CtorOf::Variant, _), ctor) =
                    typeck.qpath_res(path, pat_expr.hir_id)
            {
                let variant = tcx.parent(ctor);
                if let Some(enum_local) = tcx.parent(variant).as_local() {
                    out.push((enum_local, variant));
                }
            }
        }
        PatKind::TupleStruct(ref path, _, _) => {
            if let Res::Def(DefKind::Ctor(CtorOf::Variant, _), ctor) =
                typeck.qpath_res(path, pat.hir_id)
            {
                let variant = tcx.parent(ctor);
                if let Some(enum_local) = tcx.parent(variant).as_local() {
                    out.push((enum_local, variant));
                }
            }
        }
        PatKind::Struct(ref path, _, _) => {
            if let Res::Def(DefKind::Variant, variant) = typeck.qpath_res(path, pat.hir_id)
                && let Some(enum_local) = tcx.parent(variant).as_local()
            {
                out.push((enum_local, variant));
            }
        }
        PatKind::Ref(inner, _, _) => collect_pattern_variants(tcx, typeck, inner, out),
        PatKind::Binding(_, _, _, Some(inner)) => collect_pattern_variants(tcx, typeck, inner, out),
        PatKind::Or(pats) => {
            for inner in pats {
                collect_pattern_variants(tcx, typeck, inner, out);
            }
        }
        _ => {}
    }
}

fn unreachable_macro_name<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    expr: &'tcx Expr<'tcx>,
) -> Option<&'static str> {
    if !typeck.expr_ty(expr).is_never() {
        return None;
    }
    let mut current = expr;
    while let ExprKind::Block(block, _) = current.kind {
        if let Some(name) = span_unreachable_macro(tcx, current.span) {
            return Some(name);
        }
        match (block.stmts, block.expr) {
            ([], Some(tail)) => current = tail,
            ([stmt], None) => match stmt.kind {
                StmtKind::Expr(inner) | StmtKind::Semi(inner) => current = inner,
                _ => break,
            },
            _ => break,
        }
    }
    span_unreachable_macro(tcx, current.span)
}

fn span_unreachable_macro(tcx: TyCtxt<'_>, span: Span) -> Option<&'static str> {
    let mut ctxt = span.ctxt();
    while !ctxt.is_root() {
        let data = ctxt.outer_expn_data();
        if let Some(macro_def) = data.macro_def_id {
            match tcx.item_name(macro_def).as_str() {
                "unreachable" => return Some("unreachable"),
                "panic" => return Some("panic"),
                _ => {}
            }
        }
        ctxt = data.call_site.ctxt();
    }
    None
}

fn path_inaccessible(tcx: TyCtxt<'_>, def: DefId, from: LocalDefId) -> Option<()> {
    let Some(local) = def.as_local() else {
        return None;
    };
    if let Some(eff) = tcx.effective_visibilities(()).effective_vis(local) {
        if eff
            .at_level(rustc_middle::middle::privacy::Level::Reexported)
            .is_accessible_from(from.to_def_id(), tcx)
        {
            return None;
        }
        return Some(());
    }
    let mut current = def;
    while let Some(local) = current.as_local() {
        if !tcx
            .visibility(current)
            .is_accessible_from(from.to_def_id(), tcx)
        {
            return Some(());
        }
        let Some(parent) = tcx.opt_local_parent(local) else {
            break;
        };
        current = parent.to_def_id();
    }
    None
}

fn inaccessible_adt<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, from: LocalDefId) -> Option<DefId> {
    let ty = ty.peel_refs();
    match ty.kind() {
        ty::Adt(adt, args) => {
            if adt.did().is_local()
                && let Some(()) = path_inaccessible(tcx, adt.did(), from)
            {
                return Some(adt.did());
            }
            for inner in args.types() {
                if let Some(found) = inaccessible_adt(tcx, inner, from) {
                    return Some(found);
                }
            }
            None
        }
        ty::Tuple(elems) => elems
            .iter()
            .find_map(|elem| inaccessible_adt(tcx, elem, from)),
        ty::Slice(elem) | ty::Array(elem, _) => inaccessible_adt(tcx, *elem, from),
        _ => None,
    }
}
