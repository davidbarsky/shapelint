//! AST-level SQL, telemetry, and test-hygiene rules.

use rustc_ast::token::{LitKind, TokenKind};
use rustc_ast::{
    ast,
    visit::{self, FnCtxt, FnKind, Visitor},
};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::Span;
use crate::diagnostic::{Report, Sink};
use crate::expression_rules::tokens;
use crate::rust_syntax::RustFile;

pub(crate) fn lint(sink: &mut Sink, file: &RustFile<'_>) {
    let mut visitor = Rules {
        sink,
        file,
        item: None,
        implementation: None,
        loop_depth: 0,
        in_test: None,
        in_hegel_test: None,
    };
    visitor.visit_crate(file.krate);
    for function in crate::test_review_rules::functions(file) {
        if let Some(_) = crate::test_review_rules::hegel_test_attribute(function.attrs)
            && let Some(body) = &function.function.body
        {
            visitor.item = Some((
                file.item_span(function.span, function.attrs),
                function.name.clone(),
            ));
            visitor.check_hegel_unused_draws(body);
        }
    }
}

struct Rules<'a, 'b, 'c> {
    sink: &'a mut Sink<'b>,
    file: &'a RustFile<'c>,
    item: Option<(Span, String)>,
    implementation: Option<String>,
    loop_depth: usize,
    in_test: Option<()>,
    in_hegel_test: Option<()>,
}

impl Rules<'_, '_, '_> {
    fn emit(&mut self, rule: &'static str, span: rustc_span::Span, report: Report) {
        let (item_span, name) = match &self.item {
            Some((span, name)) => (*span, name.clone()),
            None => (self.file.span(span), "<item>".to_owned()),
        };
        self.sink.emit(rule, item_span, name, report);
    }

    fn check_sql_literal(&mut self, text: &str, span: rustc_span::Span) {
        let upper = text.to_ascii_uppercase();
        let trimmed = upper.trim_start();
        let Some(()) = looks_like_sql(trimmed) else {
            return;
        };
        if trimmed.contains("FOR UPDATE") && !trimmed.contains("ORDER BY") {
            self.emit(
                "select-for-update-unordered",
                span,
                Report::new(
                    "`SELECT ... FOR UPDATE` lacks an `ORDER BY` clause",
                    self.file.span(span),
                    "unordered row locking",
                )
                .help("Add a deterministic `ORDER BY` so concurrent transactions lock rows in the same order."),
            );
        }
        if trimmed.contains("SELECT ")
            && trimmed.contains(" LIMIT ")
            && !trimmed.contains("ORDER BY")
        {
            self.emit(
                "sql-limit-without-total-order",
                span,
                Report::new(
                    "SQL query uses `LIMIT` without `ORDER BY`",
                    self.file.span(span),
                    "non-deterministic row slice",
                )
                .help("Add an `ORDER BY` with a unique tie-breaker column."),
            );
        }
        if self.loop_depth > 0
            && trimmed.starts_with("SELECT ")
            && !trimmed.contains(" WHERE ")
            && !trimmed.contains(" LIMIT ")
        {
            self.emit(
                "unbounded-global-scan-in-loop",
                span,
                Report::new(
                    "SQL `SELECT` inside a loop has neither `WHERE` nor `LIMIT`",
                    self.file.span(span),
                    "unbounded table scan in loop",
                )
                .help("Bound the scan with a cursor predicate (`WHERE`) and `LIMIT`."),
            );
        }
    }

    fn check_hegel_unused_draws(&mut self, body: &ast::Block) {
        let mut drawn: FxHashMap<String, rustc_span::Span> = FxHashMap::default();
        let mut used: FxHashSet<String> = FxHashSet::default();

        struct DrawCollector<'a> {
            drawn: &'a mut FxHashMap<String, rustc_span::Span>,
            used: &'a mut FxHashSet<String>,
        }

        impl<'ast> Visitor<'ast> for DrawCollector<'_> {
            fn visit_stmt(&mut self, stmt: &'ast ast::Stmt) {
                if let ast::StmtKind::Let(local) = &stmt.kind
                    && let Some(init) = local.kind.init()
                    && let ast::ExprKind::MethodCall(call) = &init.kind
                    && call.seg.ident.name.as_str() == "draw"
                {
                    if let ast::PatKind::Ident(_, ident, None) = local.pat.kind {
                        self.drawn.insert(ident.name.to_string(), ident.span);
                    }
                    self.visit_expr(init);
                    return;
                }
                visit::walk_stmt(self, stmt);
            }

            fn visit_expr(&mut self, expr: &'ast ast::Expr) {
                if let ast::ExprKind::Path(None, path) = &expr.kind
                    && let [segment] = path.segments.as_slice()
                {
                    self.used.insert(segment.ident.name.to_string());
                }
                visit::walk_expr(self, expr);
            }

            fn visit_mac_call(&mut self, call: &'ast ast::MacCall) {
                for tok in tokens(&call.args.tokens) {
                    match tok.kind {
                        TokenKind::Ident(ident, _) => {
                            self.used.insert(ident.as_str().to_owned());
                        }
                        TokenKind::Literal(lit) if let LitKind::Str | LitKind::StrRaw(_) = lit.kind => {
                            collect_format_captures(lit.symbol.as_str(), self.used);
                        }
                        _ => {}
                    }
                }
            }
        }

        let mut collector = DrawCollector {
            drawn: &mut drawn,
            used: &mut used,
        };
        collector.visit_block(body);

        for (name, span) in drawn {
            if name.starts_with('_') || !used.contains(&name) {
                self.emit(
                    "hegel-unused-seed",
                    span,
                    Report::new(
                        format!("Hegel draw `{name}` is never used in the test body"),
                        self.file.span(span),
                        "unused generated input",
                    )
                    .help("Thread the drawn value into the system under test or remove the dead draw."),
                );
            }
        }
    }
}

impl<'ast> Visitor<'ast> for Rules<'_, '_, '_> {
    fn visit_item(&mut self, item: &'ast ast::Item) {
        let previous = self.item.clone();
        let implementation = self.implementation.clone();
        if let Some(named) = self.file.named_item(item) {
            self.item = Some(named);
        }
        if let ast::ItemKind::Impl(value) = &item.kind {
            self.implementation = Some(crate::expression_rules::compact(
                self.file.text(value.self_ty.span),
            ));
        }
        visit::walk_item(self, item);
        self.item = previous;
        self.implementation = implementation;
    }

    fn visit_fn(
        &mut self,
        kind: FnKind<'ast>,
        attrs: &ast::AttrVec,
        span: rustc_span::Span,
        _: ast::NodeId,
    ) {
        let previous = self.item.clone();
        let prev_test = self.in_test;
        let prev_hegel = self.in_hegel_test;
        if let FnKind::Fn(context, _, function) = kind {
            let path = match (&self.implementation, context) {
                (Some(owner), FnCtxt::Assoc(_)) => format!("{owner}::{}", function.ident),
                _ => function.ident.to_string(),
            };
            self.item = Some((self.file.item_span(span, attrs), format!("fn {path}")));
            let is_hegel = crate::test_review_rules::hegel_test_attribute(attrs);
            let is_test = attrs.iter().find(|attr| {
                let text = self.file.text(attr.span);
                text.contains("test]") || text.contains("::test")
            });
            if let Some(_) = is_hegel {
                self.in_hegel_test = Some(());
                self.in_test = Some(());
            } else if let Some(_) = is_test {
                self.in_test = Some(());
            }
        }
        visit::walk_fn(self, kind);
        self.item = previous;
        self.in_test = prev_test;
        self.in_hegel_test = prev_hegel;
    }

    fn visit_expr(&mut self, expr: &'ast ast::Expr) {
        let entered_loop = match &expr.kind {
            ast::ExprKind::Loop(body, ..) => {
                if let Some(()) = self.in_test
                    && let Some(()) = bare_retry_loop_in_test(self.file, body)
                {
                    self.emit(
                        "unbounded-test-retry-loop",
                        expr.span,
                        Report::new(
                            "bare `loop` with sleep/yield in test has no attempt bound or deadline",
                            self.file.span(expr.span),
                            "unbounded test retry loop",
                        )
                        .help("Bound the retry loop with a fixed attempt count or explicit deadline."),
                    );
                }
                self.loop_depth += 1;
                Some(())
            }
            ast::ExprKind::While(..) | ast::ExprKind::ForLoop(..) => {
                self.loop_depth += 1;
                Some(())
            }
            _ => None,
        };

        match &expr.kind {
            ast::ExprKind::Lit(lit) if let LitKind::Str | LitKind::StrRaw(_) = lit.kind => {
                self.check_sql_literal(lit.symbol.as_str(), expr.span);
            }
            ast::ExprKind::Call(callee, args) => {
                let callee_text = self.file.text(callee.span);
                if callee_text.ends_with("KeyValue::new")
                    && let Some(first) = args.first()
                    && let ast::ExprKind::Lit(lit) = &first.kind
                    && let LitKind::Str | LitKind::StrRaw(_) = lit.kind
                {
                    self.emit(
                        "inline-telemetry-attribute-key",
                        first.span,
                        Report::new(
                            "telemetry attribute key is an inline string literal",
                            self.file.span(first.span),
                            "inline attribute key",
                        )
                        .help("Define a shared `&'static str` constant so dashboards and callers share one key."),
                    );
                }
                if let Some(()) = self.in_test
                    && (callee_text.ends_with("Duration::from_secs")
                        || callee_text.ends_with("Duration::from_millis"))
                    && let [arg] = args.as_slice()
                    && let ast::ExprKind::Lit(lit) = &arg.kind
                    && let LitKind::Integer = lit.kind
                {
                    self.emit(
                        "raw-timeout-literal-in-test",
                        expr.span,
                        Report::new(
                            "test uses a bare `Duration` literal instead of a named constant",
                            self.file.span(expr.span),
                            "bare test timeout literal",
                        )
                        .help("Extract the timeout into a named constant explaining why that bound was chosen."),
                    );
                }
            }
            _ => {}
        }

        visit::walk_expr(self, expr);
        if let Some(()) = entered_loop {
            self.loop_depth -= 1;
        }
    }

    fn visit_mac_call(&mut self, call: &'ast ast::MacCall) {
        let Some(segment) = call.path.segments.last() else {
            return;
        };
        let name = segment.ident.name.as_str();
        let flat = tokens(&call.args.tokens);
        if name == "format"
            && let Some(first) = flat.first()
            && let TokenKind::Literal(lit) = first.kind
            && let LitKind::Str | LitKind::StrRaw(_) = lit.kind
            && let Some(()) = looks_like_sql(lit.symbol.as_str().to_ascii_uppercase().trim_start())
        {
            self.emit(
                "sql-built-with-format",
                call.path.span,
                Report::new(
                    "SQL statement is assembled dynamically with `format!`",
                    self.file.span(call.path.span),
                    "dynamic SQL formatting",
                )
                .help("Use a static parameterized query instead of `format!`."),
            );
        }
        if (name == "debug_assert" || name == "debug_assert_eq")
            && let Some(tok) = flat.iter().find(|tok| {
                if let TokenKind::Ident(ident, _) = tok.kind {
                    ident.as_str() == "is_ok" || ident.as_str() == "is_err"
                } else {
                    false
                }
            })
        {
            self.emit(
                "debug-assert-on-result",
                tok.span,
                Report::new(
                    format!("`{name}!` checks a `Result` and is compiled out in release builds"),
                    self.file.span(tok.span),
                    "fallible check inside debug assertion",
                )
                .help("Handle or propagate the `Result` in all build profiles."),
            );
        }
    }
}

fn collect_format_captures(text: &str, out: &mut FxHashSet<String>) {
    let bytes = text.as_bytes();
    let mut index = 0usize;
    while index < bytes.len() {
        if bytes[index] == b'{' {
            if index + 1 < bytes.len() && bytes[index + 1] == b'{' {
                index += 2;
                continue;
            }
            let start = index + 1;
            let mut end = start;
            while end < bytes.len()
                && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_')
            {
                end += 1;
            }
            if end > start
                && end < bytes.len()
                && (bytes[end] == b'}' || bytes[end] == b':')
            {
                out.insert(text[start..end].to_owned());
            }
            index = end;
        } else {
            index += 1;
        }
    }
}

fn looks_like_sql(upper_trimmed: &str) -> Option<()> {
    if upper_trimmed.starts_with("SELECT ")
        || upper_trimmed.starts_with("INSERT ")
        || upper_trimmed.starts_with("UPDATE ")
        || upper_trimmed.starts_with("DELETE ")
        || upper_trimmed.starts_with("WITH ")
    {
        Some(())
    } else {
        None
    }
}

fn bare_retry_loop_in_test(file: &RustFile<'_>, body: &ast::Block) -> Option<()> {
    let text = file.text(body.span);
    let sleeps = text.contains("sleep(") || text.contains("yield_now()");
    let bounded = text.contains("Instant")
        || text.contains("deadline")
        || text.contains("elapsed")
        || text.contains("attempts")
        || text.contains("retries")
        || text.contains("max_");
    if sleeps && !bounded {
        Some(())
    } else {
        None
    }
}
