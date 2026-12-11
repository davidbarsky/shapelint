use rustc_ast::ast::LitKind;
use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def::{CtorOf, DefKind, Res};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{BinOpKind, Block, Body, Expr, ExprKind, HirId, Pat, PatKind, Stmt, StmtKind, UnOp};
use rustc_middle::ty::{self, TyCtxt, TypeckResults};
use rustc_span::Span;
use shapelint::{CompilerEvidence, LintError};

use crate::architecture::{Field, Site, local, visible_sites};
use crate::diagnostics::{self, Located, Sources};
use crate::hir_rules;

pub(crate) fn findings(tcx: TyCtxt<'_>, sources: &Sources) -> Result<Vec<Located>, LintError> {
    let mut uses: FxHashMap<LocalDefId, CalleeUses<'_>> = FxHashMap::default();
    hir_rules::function_uses(tcx, |def, usage| {
        let Some(callee) = def.as_local() else {
            return;
        };
        let entry = uses.entry(callee).or_default();
        let Some(call) = usage else {
            entry.escaped = Some(());
            return;
        };
        let receiver = match call.expr.kind {
            ExprKind::MethodCall(_, receiver, _, _) => Some(receiver),
            _ => None,
        };
        entry.calls.push(CallSite {
            owner: call.owner,
            typeck: call.typeck,
            expr_id: call.expr.hir_id,
            span: call.expr.span,
            receiver,
            arguments: call.arguments,
            first_parameter: call.first_parameter,
        });
    });

    let mut candidates = Vec::new();
    for (callee, usage) in uses {
        if let Some(()) = usage.escaped {
            continue;
        }
        if usage.calls.is_empty() {
            continue;
        }
        let Some(()) = module_private_fn(tcx, callee) else {
            continue;
        };
        let Some(body) = tcx.hir_maybe_body_owned_by(callee) else {
            continue;
        };
        let typeck = tcx.typeck(callee);
        let guards = extract_early_guards(tcx, typeck, body);
        if guards.is_empty() {
            continue;
        }
        for guard in guards {
            let mut proving_sites = Vec::with_capacity(usage.calls.len());
            let mut all_proved = true;
            for call in &usage.calls {
                let Some(mapped) = map_predicate_to_caller(tcx, call, &guard.required) else {
                    all_proved = false;
                    break;
                };
                if let Some(proof_span) = caller_proves_predicate(tcx, call, &mapped) {
                    proving_sites.push(Site {
                        def: call.owner,
                        span: proof_span,
                    });
                } else {
                    all_proved = false;
                    break;
                }
            }
            if all_proved {
                candidates.push(Candidate {
                    callee,
                    guard_span: guard.span,
                    call_count: usage.calls.len(),
                    proving_sites,
                });
            }
        }
    }

    let mut suppressions = FxHashMap::default();
    let visible = visible_sites(
        tcx,
        sources,
        &mut suppressions,
        "redundant-private-guard",
        candidates,
        |candidate| Site {
            def: candidate.callee,
            span: candidate.guard_span,
        },
    )?;

    let mut reports = Vec::with_capacity(visible.len());
    for candidate in visible {
        let mut callers = Vec::with_capacity(candidate.proving_sites.len());
        for site in candidate.proving_sites {
            callers.push(site.related(tcx, sources, "already established here".into())?);
        }
        reports.push(Located {
            def: candidate.callee,
            item_span: tcx.def_span(candidate.callee),
            span: candidate.guard_span,
            evidence: CompilerEvidence::RedundantPrivateGuard {
                callee: diagnostics::item(tcx, candidate.callee.to_def_id()),
                call_count: candidate.call_count,
                callers,
            },
        });
    }
    Ok(reports)
}

#[derive(Default)]
struct CalleeUses<'tcx> {
    calls: Vec<CallSite<'tcx>>,
    escaped: Option<()>,
}

struct CallSite<'tcx> {
    owner: LocalDefId,
    typeck: &'tcx TypeckResults<'tcx>,
    expr_id: HirId,
    span: Span,
    receiver: Option<&'tcx Expr<'tcx>>,
    arguments: &'tcx [Expr<'tcx>],
    first_parameter: usize,
}

impl<'tcx> CallSite<'tcx> {
    fn argument(&self, parameter: usize) -> Option<&'tcx Expr<'tcx>> {
        if parameter == 0 && self.first_parameter == 1 {
            return self.receiver;
        }
        self.arguments
            .get(parameter.checked_sub(self.first_parameter)?)
    }
}

struct Candidate {
    callee: LocalDefId,
    guard_span: Span,
    call_count: usize,
    proving_sites: Vec<Site>,
}

struct Guard {
    span: Span,
    required: Predicate<ParamPlace>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Projection {
    Field(DefId),
    Len,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct ParamPlace {
    param: usize,
    projections: Vec<Projection>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct CallerPlace {
    root: HirId,
    projections: Vec<Projection>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Operand<P> {
    Place(P),
    Int(i128),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum CmpOp {
    Lt,
    Le,
    Eq,
    Ne,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Emptiness {
    Empty,
    NonEmpty,
}

impl Emptiness {
    fn invert(self) -> Self {
        match self {
            Self::Empty => Self::NonEmpty,
            Self::NonEmpty => Self::Empty,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Predicate<P> {
    Cmp {
        lhs: Operand<P>,
        op: CmpOp,
        rhs: Operand<P>,
    },
    IsEmpty {
        target: P,
        emptiness: Emptiness,
    },
}

impl<P: Clone> Predicate<P> {
    fn negate(&self) -> Self {
        match self {
            Self::Cmp { lhs, op, rhs } => match op {
                CmpOp::Lt => Self::Cmp {
                    lhs: rhs.clone(),
                    op: CmpOp::Le,
                    rhs: lhs.clone(),
                },
                CmpOp::Le => Self::Cmp {
                    lhs: rhs.clone(),
                    op: CmpOp::Lt,
                    rhs: lhs.clone(),
                },
                CmpOp::Eq => Self::Cmp {
                    lhs: lhs.clone(),
                    op: CmpOp::Ne,
                    rhs: rhs.clone(),
                },
                CmpOp::Ne => Self::Cmp {
                    lhs: lhs.clone(),
                    op: CmpOp::Eq,
                    rhs: rhs.clone(),
                },
            },
            Self::IsEmpty { target, emptiness } => Self::IsEmpty {
                target: target.clone(),
                emptiness: emptiness.invert(),
            },
        }
    }
}

fn module_private_fn(tcx: TyCtxt<'_>, callee: LocalDefId) -> Option<()> {
    match tcx.def_kind(callee) {
        DefKind::Fn | DefKind::AssocFn => {}
        _ => return None,
    }
    if tcx.effective_visibilities(()).is_exported(callee) {
        return None;
    }
    if let Some(_) = tcx
        .trait_of_assoc(callee.to_def_id())
        .or_else(|| tcx.trait_impl_of_assoc(callee.to_def_id()))
    {
        return None;
    }
    let parent_mod = tcx.parent_module_from_def_id(callee).to_def_id();
    match tcx.visibility(callee) {
        ty::Visibility::Restricted(module) if module.to_def_id() == parent_mod => Some(()),
        ty::Visibility::Restricted(_) | ty::Visibility::Public => None,
    }
}

fn extract_early_guards<'tcx>(
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    body: &'tcx Body<'tcx>,
) -> Vec<Guard> {
    let mut params = FxHashMap::default();
    let indexed_params = body.params.iter().enumerate();
    for (index, param) in indexed_params {
        if let Some(binding) = simple_pat_binding(param.pat) {
            params.insert(binding, index);
        }
    }
    let ExprKind::Block(block, _) = body.value.kind else {
        return Vec::new();
    };
    let mut guards = Vec::new();
    for stmt in block.stmts {
        if stmt.span.from_expansion() {
            continue;
        }
        let expr = match stmt.kind {
            StmtKind::Expr(expr) | StmtKind::Semi(expr) => expr,
            StmtKind::Let(_) => continue,
            StmtKind::Item(_) => continue,
        };
        if let ExprKind::If(cond, then_expr, None) = expr.kind
            && let Some(()) = returns_early_failure(tcx, typeck, then_expr)
            && let Some(pred) =
                parse_predicate_with(typeck, cond, &|expr| parse_param_place(typeck, &params, expr))
        {
            guards.push(Guard {
                span: expr.span,
                required: pred.negate(),
            });
        } else if let Some(()) = expr_mutates_any(expr) {
            break;
        }
    }
    guards
}

fn simple_pat_binding(pat: &Pat<'_>) -> Option<HirId> {
    match pat.kind {
        PatKind::Binding(_, id, _, None) => Some(id),
        _ => None,
    }
}

fn returns_early_failure<'tcx>(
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
    let ExprKind::Ret(Some(value)) = current.kind else {
        return None;
    };
    let value = value.peel_drop_temps();
    match value.kind {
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
        ExprKind::Path(ref path) => {
            let Res::Def(DefKind::Ctor(CtorOf::Variant, _), ctor) =
                typeck.qpath_res(path, value.hir_id)
            else {
                return None;
            };
            if Some(tcx.parent(ctor)) == tcx.lang_items().option_none_variant() {
                Some(())
            } else {
                None
            }
        }
        _ => None,
    }
}

fn expr_mutates_any(expr: &Expr<'_>) -> Option<()> {
    struct MutationCheck {
        mutated: Option<()>,
    }
    impl<'tcx> Visitor<'tcx> for MutationCheck {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            if let Some(()) = self.mutated {
                return;
            }
            if let ExprKind::Assign(..) | ExprKind::AssignOp(..) = expr.kind {
                self.mutated = Some(());
                return;
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut check = MutationCheck { mutated: None };
    check.visit_expr(expr);
    check.mutated
}

fn parse_caller_predicate<'tcx>(
    typeck: &'tcx TypeckResults<'tcx>,
    aliases: &FxHashMap<HirId, CallerPlace>,
    expr: &'tcx Expr<'tcx>,
) -> Option<Predicate<CallerPlace>> {
    parse_predicate_with(typeck, expr, &|expr| {
        parse_caller_place(typeck, aliases, expr)
    })
}

fn parse_predicate_with<'tcx, P: Clone>(
    typeck: &'tcx TypeckResults<'tcx>,
    expr: &'tcx Expr<'tcx>,
    parse_place: &impl Fn(&'tcx Expr<'tcx>) -> Option<P>,
) -> Option<Predicate<P>> {
    let expr = expr.peel_drop_temps();
    match expr.kind {
        ExprKind::Unary(UnOp::Not, inner) => {
            parse_predicate_with(typeck, inner, parse_place).map(|pred| pred.negate())
        }
        ExprKind::MethodCall(segment, receiver, [], _)
            if segment.ident.name.as_str() == "is_empty" =>
        {
            Some(Predicate::IsEmpty {
                target: parse_place(receiver)?,
                emptiness: Emptiness::Empty,
            })
        }
        ExprKind::Binary(op, lhs, rhs) => {
            let lhs = parse_operand(lhs, parse_place)?;
            let rhs = parse_operand(rhs, parse_place)?;
            let pred = match op.node {
                BinOpKind::Lt => Predicate::Cmp {
                    lhs,
                    op: CmpOp::Lt,
                    rhs,
                },
                BinOpKind::Le => Predicate::Cmp {
                    lhs,
                    op: CmpOp::Le,
                    rhs,
                },
                BinOpKind::Gt => Predicate::Cmp {
                    lhs: rhs,
                    op: CmpOp::Lt,
                    rhs: lhs,
                },
                BinOpKind::Ge => Predicate::Cmp {
                    lhs: rhs,
                    op: CmpOp::Le,
                    rhs: lhs,
                },
                BinOpKind::Eq => Predicate::Cmp {
                    lhs,
                    op: CmpOp::Eq,
                    rhs,
                },
                BinOpKind::Ne => Predicate::Cmp {
                    lhs,
                    op: CmpOp::Ne,
                    rhs,
                },
                _ => return None,
            };
            Some(pred)
        }
        _ => None,
    }
}

fn parse_operand<'tcx, P>(
    expr: &'tcx Expr<'tcx>,
    parse_place: &impl Fn(&'tcx Expr<'tcx>) -> Option<P>,
) -> Option<Operand<P>> {
    if let Some(value) = int_literal(expr) {
        return Some(Operand::Int(value));
    }
    parse_place(expr).map(Operand::Place)
}

fn int_literal(expr: &Expr<'_>) -> Option<i128> {
    let expr = expr.peel_drop_temps();
    match expr.kind {
        ExprKind::Lit(lit) => match lit.node {
            LitKind::Int(val, _) => {
                let raw = val.get();
                (raw <= i128::MAX as u128).then_some(raw as i128)
            }
            _ => None,
        },
        ExprKind::Unary(UnOp::Neg, inner) => int_literal(inner).and_then(i128::checked_neg),
        _ => None,
    }
}

fn peel_projections<'tcx>(
    typeck: &'tcx TypeckResults<'tcx>,
    mut expr: &'tcx Expr<'tcx>,
) -> Option<(&'tcx Expr<'tcx>, Vec<Projection>)> {
    let mut projections = Vec::new();
    loop {
        expr = expr.peel_drop_temps().peel_borrows();
        match expr.kind {
            ExprKind::Field(receiver, _) => {
                let field = Field::projected(typeck, receiver, expr.hir_id)?;
                projections.push(Projection::Field(field.def));
                expr = receiver;
            }
            ExprKind::MethodCall(segment, receiver, [], _)
                if segment.ident.name.as_str() == "len" =>
            {
                projections.push(Projection::Len);
                expr = receiver;
            }
            _ => break,
        }
    }
    projections.reverse();
    Some((expr, projections))
}

fn parse_param_place<'tcx>(
    typeck: &'tcx TypeckResults<'tcx>,
    params: &FxHashMap<HirId, usize>,
    expr: &'tcx Expr<'tcx>,
) -> Option<ParamPlace> {
    let (root, projections) = peel_projections(typeck, expr)?;
    let binding = local(typeck, root)?;
    let &param = params.get(&binding)?;
    Some(ParamPlace { param, projections })
}

fn parse_caller_place<'tcx>(
    typeck: &'tcx TypeckResults<'tcx>,
    aliases: &FxHashMap<HirId, CallerPlace>,
    expr: &'tcx Expr<'tcx>,
) -> Option<CallerPlace> {
    let (root, mut projections) = peel_projections(typeck, expr)?;
    let binding = local(typeck, root)?;
    if let Some(aliased) = aliases.get(&binding) {
        let mut combined = aliased.projections.clone();
        combined.append(&mut projections);
        Some(CallerPlace {
            root: aliased.root,
            projections: combined,
        })
    } else {
        Some(CallerPlace {
            root: binding,
            projections,
        })
    }
}

fn collect_immutable_aliases<'tcx>(
    typeck: &'tcx TypeckResults<'tcx>,
    body: &'tcx Body<'tcx>,
    mutated: &FxHashSet<HirId>,
) -> FxHashMap<HirId, CallerPlace> {
    struct AliasVisitor<'a, 'tcx> {
        typeck: &'tcx TypeckResults<'tcx>,
        mutated: &'a FxHashSet<HirId>,
        aliases: FxHashMap<HirId, CallerPlace>,
    }
    impl<'tcx> Visitor<'tcx> for AliasVisitor<'_, 'tcx> {
        fn visit_stmt(&mut self, stmt: &'tcx Stmt<'tcx>) {
            if let StmtKind::Let(binding) = stmt.kind
                && let Some(init) = binding.init
                && let Some(dst) = simple_pat_binding(binding.pat)
                && !self.mutated.contains(&dst)
                && let Some(place) = parse_caller_place(self.typeck, &self.aliases, init)
                && !self.mutated.contains(&place.root)
            {
                self.aliases.insert(dst, place);
            }
            intravisit::walk_stmt(self, stmt);
        }
    }
    let mut visitor = AliasVisitor {
        typeck,
        mutated,
        aliases: FxHashMap::default(),
    };
    visitor.visit_body(body);
    visitor.aliases
}

fn collect_mutated_locals<'tcx>(
    typeck: &'tcx TypeckResults<'tcx>,
    body: &'tcx Body<'tcx>,
) -> FxHashSet<HirId> {
    struct MutationVisitor<'tcx> {
        typeck: &'tcx TypeckResults<'tcx>,
        mutated: FxHashSet<HirId>,
    }
    impl<'tcx> Visitor<'tcx> for MutationVisitor<'tcx> {
        fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
            match expr.kind {
                ExprKind::Assign(target, _, _) | ExprKind::AssignOp(_, target, _) => {
                    if let Some((root, _)) = peel_projections(self.typeck, target)
                        && let Some(binding) = local(self.typeck, root)
                    {
                        self.mutated.insert(binding);
                    }
                }
                _ => {}
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut visitor = MutationVisitor {
        typeck,
        mutated: FxHashSet::default(),
    };
    visitor.visit_body(body);
    visitor.mutated
}

fn map_predicate_to_caller<'tcx>(
    tcx: TyCtxt<'tcx>,
    call: &CallSite<'tcx>,
    required: &Predicate<ParamPlace>,
) -> Option<Predicate<CallerPlace>> {
    let body = tcx.hir_maybe_body_owned_by(call.owner)?;
    let mutated = collect_mutated_locals(call.typeck, body);
    let aliases = collect_immutable_aliases(call.typeck, body, &mutated);
    let map_operand = |operand: &Operand<ParamPlace>| -> Option<Operand<CallerPlace>> {
        match operand {
            Operand::Int(val) => Some(Operand::Int(*val)),
            Operand::Place(param_place) => {
                let arg = call.argument(param_place.param)?;
                if let Some(val) = int_literal(arg)
                    && param_place.projections.is_empty()
                {
                    return Some(Operand::Int(val));
                }
                let mut caller_place = parse_caller_place(call.typeck, &aliases, arg)?;
                if mutated.contains(&caller_place.root) {
                    return None;
                }
                caller_place
                    .projections
                    .extend(param_place.projections.iter().cloned());
                Some(Operand::Place(caller_place))
            }
        }
    };
    match required {
        Predicate::Cmp { lhs, op, rhs } => Some(Predicate::Cmp {
            lhs: map_operand(lhs)?,
            op: *op,
            rhs: map_operand(rhs)?,
        }),
        Predicate::IsEmpty { target, emptiness } => {
            let Operand::Place(mapped_target) = map_operand(&Operand::Place(target.clone()))?
            else {
                return None;
            };
            Some(Predicate::IsEmpty {
                target: mapped_target,
                emptiness: *emptiness,
            })
        }
    }
}

fn caller_proves_predicate<'tcx>(
    tcx: TyCtxt<'tcx>,
    call: &CallSite<'tcx>,
    required: &Predicate<CallerPlace>,
) -> Option<Span> {
    if let Some(()) = predicate_always_true(required) {
        return Some(call.span);
    }
    let body = tcx.hir_maybe_body_owned_by(call.owner)?;
    let mutated = collect_mutated_locals(call.typeck, body);
    let aliases = collect_immutable_aliases(call.typeck, body, &mutated);
    let mut facts = Vec::new();
    let Some(()) = collect_dominating_facts(
        call.typeck,
        &aliases,
        body.value,
        call.expr_id,
        &mut facts,
    ) else {
        return None;
    };
    for (fact, span) in facts {
        if let Some(()) = fact_implies(&fact, required) {
            return Some(span);
        }
    }
    None
}

fn predicate_always_true(pred: &Predicate<CallerPlace>) -> Option<()> {
    let Predicate::Cmp {
        lhs: Operand::Int(a),
        op,
        rhs: Operand::Int(b),
    } = pred
    else {
        return None;
    };
    let holds = match op {
        CmpOp::Lt => a < b,
        CmpOp::Le => a <= b,
        CmpOp::Eq => a == b,
        CmpOp::Ne => a != b,
    };
    holds.then_some(())
}

fn fact_implies(fact: &Predicate<CallerPlace>, required: &Predicate<CallerPlace>) -> Option<()> {
    if fact == required {
        return Some(());
    }
    match (fact, required) {
        (
            Predicate::Cmp {
                lhs: f_lhs,
                op: f_op,
                rhs: f_rhs,
            },
            Predicate::Cmp {
                lhs: r_lhs,
                op: r_op,
                rhs: r_rhs,
            },
        ) => {
            if f_lhs == r_lhs && f_rhs == r_rhs {
                return match (f_op, r_op) {
                    (CmpOp::Lt, CmpOp::Le | CmpOp::Ne) | (CmpOp::Eq, CmpOp::Le) => Some(()),
                    _ => None,
                };
            }
            if f_lhs == r_rhs && f_rhs == r_lhs {
                return match (f_op, r_op) {
                    (CmpOp::Eq, CmpOp::Eq | CmpOp::Le)
                    | (CmpOp::Ne, CmpOp::Ne)
                    | (CmpOp::Lt, CmpOp::Ne) => Some(()),
                    _ => None,
                };
            }
            if f_lhs == r_lhs
                && let (Operand::Int(a), Operand::Int(b)) = (f_rhs, r_rhs)
            {
                let holds = match (f_op, r_op) {
                    (CmpOp::Lt, CmpOp::Lt) => a <= b,
                    (CmpOp::Lt, CmpOp::Le) => *a <= b.saturating_add(1),
                    (CmpOp::Le, CmpOp::Le) => a <= b,
                    (CmpOp::Le, CmpOp::Lt) => a < b,
                    (CmpOp::Eq, CmpOp::Lt) => a < b,
                    (CmpOp::Eq, CmpOp::Le) => a <= b,
                    (CmpOp::Eq, CmpOp::Ne) => a != b,
                    _ => false,
                };
                return holds.then_some(());
            }
            None
        }
        _ => None,
    }
}

fn collect_dominating_facts<'tcx>(
    typeck: &'tcx TypeckResults<'tcx>,
    aliases: &FxHashMap<HirId, CallerPlace>,
    expr: &'tcx Expr<'tcx>,
    target: HirId,
    facts: &mut Vec<(Predicate<CallerPlace>, Span)>,
) -> Option<()> {
    if expr.hir_id == target {
        return Some(());
    }
    let mark = facts.len();
    match expr.kind {
        ExprKind::Block(block, _) => {
            if let Some(()) = collect_dominating_in_block(typeck, aliases, block, target, facts) {
                return Some(());
            }
        }
        ExprKind::If(cond, then_expr, else_expr) => {
            if let Some(()) = collect_dominating_facts(typeck, aliases, cond, target, facts) {
                return Some(());
            }
            if let Some(pred) = parse_caller_predicate(typeck, aliases, cond) {
                facts.push((pred, cond.span));
            }
            if let Some(()) = collect_dominating_facts(typeck, aliases, then_expr, target, facts) {
                return Some(());
            }
            facts.truncate(mark);
            if let Some(else_branch) = else_expr {
                if let Some(pred) = parse_caller_predicate(typeck, aliases, cond) {
                    facts.push((pred.negate(), cond.span));
                }
                if let Some(()) =
                    collect_dominating_facts(typeck, aliases, else_branch, target, facts)
                {
                    return Some(());
                }
                facts.truncate(mark);
            }
        }
        ExprKind::Loop(block, _, _, _) => {
            if let Some(()) = collect_dominating_in_block(typeck, aliases, block, target, facts) {
                return Some(());
            }
        }
        ExprKind::Match(scrutinee, arms, _) => {
            if let Some(()) = collect_dominating_facts(typeck, aliases, scrutinee, target, facts) {
                return Some(());
            }
            for arm in arms {
                if let Some(guard) = arm.guard
                    && let Some(()) =
                        collect_dominating_facts(typeck, aliases, guard, target, facts)
                {
                    return Some(());
                }
                if let Some(()) =
                    collect_dominating_facts(typeck, aliases, arm.body, target, facts)
                {
                    return Some(());
                }
            }
        }
        ExprKind::Call(callee, args) => {
            if let Some(()) = collect_dominating_facts(typeck, aliases, callee, target, facts) {
                return Some(());
            }
            for arg in args {
                if let Some(()) = collect_dominating_facts(typeck, aliases, arg, target, facts) {
                    return Some(());
                }
            }
        }
        ExprKind::MethodCall(_, receiver, args, _) => {
            if let Some(()) = collect_dominating_facts(typeck, aliases, receiver, target, facts) {
                return Some(());
            }
            for arg in args {
                if let Some(()) = collect_dominating_facts(typeck, aliases, arg, target, facts) {
                    return Some(());
                }
            }
        }
        ExprKind::Unary(_, inner)
        | ExprKind::DropTemps(inner)
        | ExprKind::AddrOf(_, _, inner)
        | ExprKind::Cast(inner, _)
        | ExprKind::Field(inner, _)
        | ExprKind::Ret(Some(inner))
        | ExprKind::Break(_, Some(inner)) => {
            if let Some(()) = collect_dominating_facts(typeck, aliases, inner, target, facts) {
                return Some(());
            }
        }
        ExprKind::Binary(_, lhs, rhs)
        | ExprKind::Index(lhs, rhs, _)
        | ExprKind::Assign(lhs, rhs, _)
        | ExprKind::AssignOp(_, lhs, rhs) => {
            if let Some(()) = collect_dominating_facts(typeck, aliases, lhs, target, facts)
                .or_else(|| collect_dominating_facts(typeck, aliases, rhs, target, facts))
            {
                return Some(());
            }
        }
        ExprKind::Tup(items) | ExprKind::Array(items) => {
            for item in items {
                if let Some(()) = collect_dominating_facts(typeck, aliases, item, target, facts) {
                    return Some(());
                }
            }
        }
        ExprKind::Struct(_, fields, base) => {
            for field in fields {
                if let Some(()) =
                    collect_dominating_facts(typeck, aliases, field.expr, target, facts)
                {
                    return Some(());
                }
            }
            if let rustc_hir::StructTailExpr::Base(base_expr) = base
                && let Some(()) =
                    collect_dominating_facts(typeck, aliases, base_expr, target, facts)
            {
                return Some(());
            }
        }
        _ => {}
    }
    facts.truncate(mark);
    None
}

fn collect_dominating_in_block<'tcx>(
    typeck: &'tcx TypeckResults<'tcx>,
    aliases: &FxHashMap<HirId, CallerPlace>,
    block: &'tcx Block<'tcx>,
    target: HirId,
    facts: &mut Vec<(Predicate<CallerPlace>, Span)>,
) -> Option<()> {
    let mark = facts.len();
    for stmt in block.stmts {
        match stmt.kind {
            StmtKind::Let(binding) => {
                if let Some(init) = binding.init
                    && let Some(()) = collect_dominating_facts(typeck, aliases, init, target, facts)
                {
                    return Some(());
                }
                if let Some(els) = binding.els
                    && let Some(()) =
                        collect_dominating_in_block(typeck, aliases, els, target, facts)
                {
                    return Some(());
                }
            }
            StmtKind::Expr(expr) | StmtKind::Semi(expr) => {
                if let Some(()) = collect_dominating_facts(typeck, aliases, expr, target, facts) {
                    return Some(());
                }
                if let ExprKind::If(cond, then_expr, None) = expr.kind
                    && typeck.expr_ty(then_expr).is_never()
                    && let Some(pred) = parse_caller_predicate(typeck, aliases, cond)
                {
                    facts.push((pred.negate(), cond.span));
                }
            }
            StmtKind::Item(_) => {}
        }
    }
    if let Some(tail) = block.expr
        && let Some(()) = collect_dominating_facts(typeck, aliases, tail, target, facts)
    {
        return Some(());
    }
    facts.truncate(mark);
    None
}
