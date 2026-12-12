use rustc_data_structures::fx::FxHashMap;
use rustc_hir::def::{DefKind, Res};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{
    BinOpKind, Body, ClosureKind, CoroutineDesugaring, CoroutineKind, Expr, ExprKind, MatchSource,
    YieldSource,
};
use rustc_middle::ty::{self, Ty, TyCtxt, TypeckResults};
use rustc_span::Span;
use shapelint::{CompilerEvidence, LintError};

use crate::architecture::{Site, visible_sites};
use crate::diagnostics::{Located, Sources};

/// Minimum I/O or effect boundaries before flagging tangled I/O + logic.
const MIN_IO_BOUNDARIES: usize = 3;
/// Minimum decision branches in a function before flagging tangled I/O + logic.
const MIN_TANGLED_BRANCHES: usize = 15;
/// Minimum branches inside loops when a function uses labeled non-local loop jumps.
const MIN_LABELED_LOOP_BRANCHES: usize = 10;
/// Minimum nested loop depth for unlabeled cyclic control flow.
const MIN_NESTED_LOOP_DEPTH: usize = 2;
/// Minimum explicit break/continue jumps inside loops for unlabeled cyclic control flow.
const MIN_LOOP_JUMPS: usize = 3;
/// Minimum decision branches inside loops for unlabeled cyclic control flow.
const MIN_NESTED_LOOP_BRANCHES: usize = 15;

pub(crate) fn findings(tcx: TyCtxt<'_>, sources: &Sources) -> Result<Vec<Located>, LintError> {
    let mut io_tangles = Vec::new();
    let mut cf_tangles = Vec::new();

    for def in tcx.hir_body_owners() {
        let Some(body) = tcx.hir_maybe_body_owned_by(def) else {
            continue;
        };
        let Some((expr, typeck)) = fn_body_and_typeck(tcx, def, body) else {
            continue;
        };

        let mut counter = BodyMetrics {
            tcx,
            typeck,
            io_ops: 0,
            branches: 0,
            loop_depth: 0,
            max_loop_depth: 0,
            loop_jumps: 0,
            labeled_jumps: 0,
            loop_branches: 0,
        };
        counter.visit_expr(expr);

        let span = tcx.def_span(def);
        if counter.io_ops >= MIN_IO_BOUNDARIES && counter.branches >= MIN_TANGLED_BRANCHES {
            io_tangles.push(IoTangleHit {
                def,
                span,
                io_ops: counter.io_ops,
                branches: counter.branches,
            });
        }

        let labeled_tangle =
            counter.labeled_jumps >= 1 && counter.loop_branches >= MIN_LABELED_LOOP_BRANCHES;
        let nested_tangle = counter.max_loop_depth >= MIN_NESTED_LOOP_DEPTH
            && counter.loop_jumps >= MIN_LOOP_JUMPS
            && counter.loop_branches >= MIN_NESTED_LOOP_BRANCHES;
        if labeled_tangle || nested_tangle {
            cf_tangles.push(ControlFlowTangleHit {
                def,
                span,
                max_loop_depth: counter.max_loop_depth,
                loop_jumps: counter.loop_jumps,
                labeled_jumps: counter.labeled_jumps,
                loop_branches: counter.loop_branches,
            });
        }
    }

    let mut suppressions = FxHashMap::default();
    let mut reports = Vec::new();

    let visible_io = visible_sites(
        tcx,
        sources,
        &mut suppressions,
        "io-logic-tangle",
        io_tangles,
        |hit| Site {
            def: hit.def,
            span: hit.span,
        },
    )?;
    for hit in visible_io {
        reports.push(Located {
            def: hit.def,
            item_span: hit.span,
            span: hit.span,
            evidence: CompilerEvidence::IoLogicTangle {
                io_ops: hit.io_ops,
                branches: hit.branches,
            },
        });
    }

    let visible_cf = visible_sites(
        tcx,
        sources,
        &mut suppressions,
        "tangled-control-flow",
        cf_tangles,
        |hit| Site {
            def: hit.def,
            span: hit.span,
        },
    )?;
    for hit in visible_cf {
        reports.push(Located {
            def: hit.def,
            item_span: hit.span,
            span: hit.span,
            evidence: CompilerEvidence::TangledControlFlow {
                max_loop_depth: hit.max_loop_depth,
                loop_jumps: hit.loop_jumps,
                labeled_jumps: hit.labeled_jumps,
                loop_branches: hit.loop_branches,
            },
        });
    }

    Ok(reports)
}

struct IoTangleHit {
    def: LocalDefId,
    span: Span,
    io_ops: usize,
    branches: usize,
}

struct ControlFlowTangleHit {
    def: LocalDefId,
    span: Span,
    max_loop_depth: usize,
    loop_jumps: usize,
    labeled_jumps: usize,
    loop_branches: usize,
}

fn fn_body_and_typeck<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    body: &'tcx Body<'tcx>,
) -> Option<(&'tcx Expr<'tcx>, &'tcx TypeckResults<'tcx>)> {
    match tcx.def_kind(def) {
        DefKind::Fn | DefKind::AssocFn => {}
        _ => return None,
    }
    let root = tcx.typeck_root_def_id(def.to_def_id()).expect_local();
    let typeck = tcx.typeck(root);
    if let ExprKind::Closure(closure) = body.value.kind
        && let ClosureKind::Coroutine(CoroutineKind::Desugared(CoroutineDesugaring::Async, _)) =
            closure.kind
    {
        let inner = tcx.hir_body(closure.body);
        return Some((inner.value, typeck));
    }
    Some((body.value, typeck))
}

struct BodyMetrics<'tcx> {
    tcx: TyCtxt<'tcx>,
    typeck: &'tcx TypeckResults<'tcx>,
    io_ops: usize,
    branches: usize,
    loop_depth: usize,
    max_loop_depth: usize,
    loop_jumps: usize,
    labeled_jumps: usize,
    loop_branches: usize,
}

impl<'tcx> BodyMetrics<'tcx> {
    fn record_branch(&mut self, count: usize) {
        self.branches += count;
        if self.loop_depth > 0 {
            self.loop_branches += count;
        }
    }
}

impl<'tcx> Visitor<'tcx> for BodyMetrics<'tcx> {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        match expr.kind {
            ExprKind::Closure(_) => return,
            ExprKind::Yield(_, YieldSource::Await { .. }) => {
                self.io_ops += 1;
            }
            ExprKind::Call(callee, _) => {
                if !expr.span.from_expansion()
                    && let ExprKind::Path(ref path) = callee.kind
                    && let Res::Def(DefKind::Fn | DefKind::AssocFn, def) =
                        self.typeck.qpath_res(path, callee.hir_id)
                    && let Some(()) = is_io_call(self.tcx, def, None)
                {
                    self.io_ops += 1;
                }
            }
            ExprKind::MethodCall(_, receiver, _, _) => {
                if !expr.span.from_expansion()
                    && let Some(def) = self.typeck.type_dependent_def_id(expr.hir_id)
                {
                    let receiver_ty = self.typeck.expr_ty_adjusted(receiver);
                    if let Some(()) = is_io_call(self.tcx, def, Some(receiver_ty)) {
                        self.io_ops += 1;
                    }
                }
            }
            ExprKind::If(..) => {
                if !expr.span.from_expansion() {
                    self.record_branch(1);
                }
            }
            ExprKind::Match(_, arms, MatchSource::Normal) => {
                if !expr.span.from_expansion() {
                    self.record_branch(arms.len().saturating_sub(1));
                }
            }
            ExprKind::Binary(op, _, _) => {
                if !expr.span.from_expansion()
                    && let BinOpKind::And | BinOpKind::Or = op.node
                {
                    self.record_branch(1);
                }
            }
            ExprKind::Loop(..) => {
                if !expr.span.from_expansion() {
                    self.record_branch(1);
                    self.loop_depth += 1;
                    if self.loop_depth > self.max_loop_depth {
                        self.max_loop_depth = self.loop_depth;
                    }
                    intravisit::walk_expr(self, expr);
                    self.loop_depth -= 1;
                    return;
                }
            }
            ExprKind::Break(dest, _) | ExprKind::Continue(dest) => {
                if !expr.span.from_expansion() && self.loop_depth > 0 {
                    self.loop_jumps += 1;
                    if dest.label.is_some() {
                        self.labeled_jumps += 1;
                    }
                }
            }
            _ => {}
        }
        intravisit::walk_expr(self, expr);
    }
}

fn is_io_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    receiver_ty: Option<Ty<'tcx>>,
) -> Option<()> {
    if let Some(trait_id) = tcx.trait_of_assoc(def) {
        let trait_path = tcx.def_path_str(trait_id);
        match trait_path.as_str() {
            "std::io::Read" | "std::io::Write" | "std::io::BufRead" | "std::io::Seek" => {
                if let Some(ty) = receiver_ty
                    && let Some(()) = is_in_memory_io_buffer(tcx, ty)
                {
                    return None;
                }
                return Some(());
            }
            _ => {}
        }
    }

    let krate = tcx.crate_name(def.krate);
    let krate_name = krate.as_str();
    let path = tcx.def_path_str(def);

    if krate_name == "std" {
        if path.starts_with("std::fs::")
            || path.starts_with("std::net::")
            || path.starts_with("std::process::")
            || path.starts_with("std::io::Stdin::")
            || path.starts_with("std::io::Stdout::")
            || path.starts_with("std::io::Stderr::")
            || path.starts_with("std::io::BufReader::")
            || path.starts_with("std::io::BufWriter::")
            || path == "std::io::copy"
            || path == "std::io::stdin"
            || path == "std::io::stdout"
            || path == "std::io::stderr"
            || path == "std::time::SystemTime::now"
            || path == "std::time::Instant::now"
            || path == "std::thread::sleep"
            || path.starts_with("std::env::var")
            || path.starts_with("std::env::args")
            || path == "std::env::current_dir"
            || path == "std::env::set_current_dir"
            || path == "std::env::current_exe"
        {
            return Some(());
        }
        return None;
    }

    match krate_name {
        "rusqlite"
        | "sqlx"
        | "postgres"
        | "tokio_postgres"
        | "diesel"
        | "reqwest"
        | "hyper"
        | "ureq"
        | "tonic"
        | "object_store" => return Some(()),
        _ => {}
    }

    if krate_name == "tokio"
        && (path.starts_with("tokio::fs::")
            || path.starts_with("tokio::net::")
            || path.starts_with("tokio::process::")
            || path.starts_with("tokio::io::")
            || path.starts_with("tokio::time::sleep"))
    {
        return Some(());
    }

    None
}

fn is_in_memory_io_buffer<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<()> {
    let inner = ty.peel_refs();
    match inner.kind() {
        ty::Slice(_) | ty::Array(..) | ty::Str => return Some(()),
        ty::Adt(adt, _) => {
            let path = tcx.def_path_str(adt.did());
            if path == "alloc::vec::Vec"
                || path == "std::vec::Vec"
                || path == "alloc::string::String"
                || path == "std::string::String"
                || path == "alloc::collections::vec_deque::VecDeque"
                || path == "std::collections::vec_deque::VecDeque"
                || path == "std::io::Cursor"
                || path == "std::io::cursor::Cursor"
                || path == "std::io::Sink"
                || path == "std::io::Empty"
            {
                return Some(());
            }
        }
        _ => {}
    }
    None
}
