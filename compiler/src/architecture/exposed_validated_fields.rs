use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def::{CtorOf, DefKind, Res};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{Body, Expr, ExprKind, HirId, Pat, PatKind, StmtKind};
use rustc_middle::ty::{self, AdtDef, TyCtxt, TypeckResults};
use rustc_span::{Span, Symbol, sym};
use shapelint::{CompilerEvidence, LintError};

use crate::architecture::{Site, local, visible_sites};
use crate::diagnostics::{self, Located, Sources};

pub(crate) fn findings(tcx: TyCtxt<'_>, sources: &Sources) -> Result<Vec<Located>, LintError> {
    let mut candidates: FxHashMap<LocalDefId, Candidate> = FxHashMap::default();
    for def in tcx.hir_body_owners() {
        let Some((struct_def, adt)) = fallible_constructor_target(tcx, def) else {
            continue;
        };
        let Some(body) = tcx.hir_maybe_body_owned_by(def) else {
            continue;
        };
        let typeck = tcx.typeck(def);
        let validated = collect_validated_locals(tcx, typeck, body);
        if validated.is_empty() {
            continue;
        }
        let aliases = collect_local_aliases(typeck, body);
        let constructed = collect_constructed_fields(typeck, body, adt);
        let struct_mod = tcx.parent_module_from_def_id(struct_def).to_def_id();
        let struct_vis = tcx.visibility(struct_def);
        let variant = adt.non_enum_variant();
        for (field_index, field_locals) in constructed {
            let field = &variant.fields[field_index];
            let Some(field_local) = field.did.as_local() else {
                continue;
            };
            let None = field_exposed_beyond_module(tcx, field.did, struct_vis, struct_mod) else {
                if let Some(guard_span) =
                    find_guard_for_locals(&field_locals, &validated, &aliases)
                {
                    candidates.entry(field_local).or_insert(Candidate {
                        struct_def,
                        field_def: field_local,
                        constructor: def,
                        guard_span,
                    });
                }
                continue;
            };
        }
    }

    let mut suppressions = FxHashMap::default();
    let entries: Vec<_> = candidates.into_values().collect();
    let visible = visible_sites(
        tcx,
        sources,
        &mut suppressions,
        "exposed-validated-field",
        entries,
        |candidate| Site {
            def: candidate.field_def,
            span: tcx.def_span(candidate.field_def),
        },
    )?;

    let mut reports = Vec::with_capacity(visible.len());
    for candidate in visible {
        let validation = Site {
            def: candidate.constructor,
            span: candidate.guard_span,
        }
        .related(tcx, sources, "validated in fallible constructor".into())?;
        reports.push(Located {
            def: candidate.struct_def,
            item_span: tcx.def_span(candidate.struct_def),
            span: tcx.def_span(candidate.field_def),
            evidence: CompilerEvidence::ExposedValidatedField {
                owner: diagnostics::item(tcx, candidate.struct_def.to_def_id()),
                field: tcx.item_name(candidate.field_def.to_def_id()).to_string(),
                constructor: diagnostics::item(tcx, candidate.constructor.to_def_id()),
                validation,
            },
        });
    }
    Ok(reports)
}

struct Candidate {
    struct_def: LocalDefId,
    field_def: LocalDefId,
    constructor: LocalDefId,
    guard_span: Span,
}

fn fallible_constructor_target<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
) -> Option<(LocalDefId, AdtDef<'tcx>)> {
    let DefKind::AssocFn = tcx.def_kind(def) else {
        return None;
    };
    let parent = tcx.local_parent(def);
    let DefKind::Impl { .. } = tcx.def_kind(parent) else {
        return None;
    };
    if let Some(trait_def) = tcx.impl_opt_trait_id(parent)
        && !tcx.is_diagnostic_item(sym::TryFrom, trait_def)
        && !tcx.is_diagnostic_item(Symbol::intern("FromStr"), trait_def)
    {
        return None;
    }
    let output = tcx
        .fn_sig(def)
        .instantiate_identity()
        .skip_binder()
        .output();
    let ty::Adt(wrapper, args) = output.kind() else {
        return None;
    };
    if !tcx.is_diagnostic_item(sym::Result, wrapper.did())
        && !tcx.is_diagnostic_item(sym::Option, wrapper.did())
    {
        return None;
    }
    let inner = args.types().next()?;
    let ty::Adt(adt, _) = inner.kind() else {
        return None;
    };
    if !adt.is_struct() {
        return None;
    }
    let local_struct = adt.did().as_local()?;
    Some((local_struct, *adt))
}

fn field_exposed_beyond_module(
    tcx: TyCtxt<'_>,
    field_def: DefId,
    struct_vis: ty::Visibility<rustc_hir::def_id::ModId>,
    struct_mod: DefId,
) -> Option<()> {
    let field_vis = tcx.visibility(field_def);
    if field_vis.is_public() && struct_vis.is_public() {
        return Some(());
    }
    let is_module_private = |vis: ty::Visibility<rustc_hir::def_id::ModId>| match vis {
        ty::Visibility::Restricted(module) => module.to_def_id() == struct_mod,
        ty::Visibility::Public => false,
    };
    if !is_module_private(field_vis) && !is_module_private(struct_vis) {
        Some(())
    } else {
        None
    }
}

fn collect_validated_locals<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    body: &'tcx Body<'tcx>,
) -> FxHashMap<HirId, Span> {
    struct GuardCollector<'tcx> {
        tcx: TyCtxt<'tcx>,
        typeck: &'tcx TypeckResults<'tcx>,
        validated: FxHashMap<HirId, Span>,
    }

    impl<'tcx> Visitor<'tcx> for GuardCollector<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if !expr.span.from_expansion()
                && let ExprKind::If(cond, then_expr, else_expr) = expr.kind
            {
                let then_fails = branch_returns_failure(self.tcx, self.typeck, then_expr);
                let else_fails = else_expr
                    .and_then(|branch| branch_returns_failure(self.tcx, self.typeck, branch));
                if let (Some(()), None) | (None, Some(())) = (then_fails, else_fails) {
                    let mut locals = Vec::new();
                    collect_referenced_locals(self.typeck, cond, &mut locals);
                    for binding in locals {
                        self.validated.entry(binding).or_insert(cond.span);
                    }
                }
            }
            intravisit::walk_expr(self, expr);
        }
    }

    let mut collector = GuardCollector {
        tcx,
        typeck,
        validated: FxHashMap::default(),
    };
    collector.visit_body(body);
    collector.validated
}

fn branch_returns_failure<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    expr: &'tcx Expr<'tcx>,
) -> Option<()> {
    let expr = peel_single_block(expr);
    match expr.kind {
        ExprKind::Ret(Some(value)) => is_failure_value(tcx, typeck, value),
        _ => is_failure_value(tcx, typeck, expr),
    }
}

fn peel_single_block<'tcx>(mut expr: &'tcx Expr<'tcx>) -> &'tcx Expr<'tcx> {
    while let ExprKind::Block(block, _) = expr.kind {
        match (block.stmts, block.expr) {
            ([], Some(tail)) => expr = tail,
            ([stmt], None) => match stmt.kind {
                StmtKind::Expr(inner) | StmtKind::Semi(inner) => expr = inner,
                _ => break,
            },
            _ => break,
        }
    }
    expr
}

fn is_failure_value<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    expr: &'tcx Expr<'tcx>,
) -> Option<()> {
    let expr = expr.peel_drop_temps();
    match expr.kind {
        ExprKind::Call(callee, _) => {
            let ExprKind::Path(ref path) = callee.kind else {
                return None;
            };
            let Res::Def(DefKind::Ctor(CtorOf::Variant, _), ctor) =
                typeck.qpath_res(path, callee.hir_id)
            else {
                return None;
            };
            let variant = tcx.parent(ctor);
            if Some(variant) == tcx.lang_items().result_err_variant() {
                Some(())
            } else {
                None
            }
        }
        ExprKind::Path(ref path) => {
            let Res::Def(DefKind::Ctor(CtorOf::Variant, _), ctor) =
                typeck.qpath_res(path, expr.hir_id)
            else {
                return None;
            };
            let variant = tcx.parent(ctor);
            if Some(variant) == tcx.lang_items().option_none_variant() {
                Some(())
            } else {
                None
            }
        }
        _ => None,
    }
}

fn collect_referenced_locals<'tcx>(
    typeck: &'tcx TypeckResults<'tcx>,
    expr: &'tcx Expr<'tcx>,
    out: &mut Vec<HirId>,
) {
    struct LocalCollector<'a, 'tcx> {
        typeck: &'tcx TypeckResults<'tcx>,
        out: &'a mut Vec<HirId>,
    }
    impl<'tcx> Visitor<'tcx> for LocalCollector<'_, 'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(binding) = local(self.typeck, expr) {
                self.out.push(binding);
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut collector = LocalCollector { typeck, out };
    collector.visit_expr(expr);
}

fn collect_local_aliases<'tcx>(
    typeck: &'tcx TypeckResults<'tcx>,
    body: &'tcx Body<'tcx>,
) -> FxHashMap<HirId, Vec<HirId>> {
    struct AliasCollector<'tcx> {
        typeck: &'tcx TypeckResults<'tcx>,
        aliases: FxHashMap<HirId, Vec<HirId>>,
    }
    impl<'tcx> Visitor<'tcx> for AliasCollector<'tcx> {
        fn visit_stmt(&mut self, stmt: &'tcx rustc_hir::Stmt<'tcx>) {
            if let StmtKind::Let(binding) = stmt.kind
                && let Some(init) = binding.init
                && let Some(dst) = single_binding_pat(binding.pat)
            {
                let mut srcs = Vec::new();
                collect_referenced_locals(self.typeck, init, &mut srcs);
                if !srcs.is_empty() {
                    self.aliases.entry(dst).or_default().extend(srcs);
                }
            }
            intravisit::walk_stmt(self, stmt);
        }
    }
    let mut collector = AliasCollector {
        typeck,
        aliases: FxHashMap::default(),
    };
    collector.visit_body(body);
    collector.aliases
}

fn single_binding_pat(pat: &Pat<'_>) -> Option<HirId> {
    match pat.kind {
        PatKind::Binding(_, id, _, None) => Some(id),
        _ => None,
    }
}

fn collect_constructed_fields<'tcx>(
    typeck: &'tcx TypeckResults<'tcx>,
    body: &'tcx Body<'tcx>,
    target: AdtDef<'tcx>,
) -> FxHashMap<rustc_abi::FieldIdx, Vec<HirId>> {
    struct StructCollector<'tcx> {
        typeck: &'tcx TypeckResults<'tcx>,
        target: AdtDef<'tcx>,
        fields: FxHashMap<rustc_abi::FieldIdx, Vec<HirId>>,
    }
    impl<'tcx> Visitor<'tcx> for StructCollector<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let ExprKind::Struct(_, fields, _) = expr.kind
                && self.typeck.expr_ty(expr).ty_adt_def() == Some(self.target)
            {
                for field in fields {
                    let Some(index) = self.typeck.opt_field_index(field.hir_id) else {
                        continue;
                    };
                    let mut locals = Vec::new();
                    collect_referenced_locals(self.typeck, field.expr, &mut locals);
                    self.fields.entry(index).or_default().extend(locals);
                }
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut collector = StructCollector {
        typeck,
        target,
        fields: FxHashMap::default(),
    };
    collector.visit_body(body);
    collector.fields
}

fn find_guard_for_locals(
    roots: &[HirId],
    validated: &FxHashMap<HirId, Span>,
    aliases: &FxHashMap<HirId, Vec<HirId>>,
) -> Option<Span> {
    let mut visited = FxHashSet::default();
    let mut pending: Vec<HirId> = roots.to_vec();
    while let Some(binding) = pending.pop() {
        if !visited.insert(binding) {
            continue;
        }
        if let Some(&span) = validated.get(&binding) {
            return Some(span);
        }
        if let Some(sources) = aliases.get(&binding) {
            pending.extend(sources.iter().copied());
        }
    }
    None
}
