//! Shared typed AST role and expression recognition for the bounded stream
//! pilots. No source text matching; exact AST forms and resolved roles.
use crate::LocalId;
use rable_syntax::{BinOp, Diagnostic, Expr, ExprKind, Span, Stmt, StmtKind, Type, UnOp};
use std::collections::{BTreeMap, BTreeSet};
pub(crate) type Result<T> = std::result::Result<T, Diagnostic>;

pub(crate) fn error(span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic {
        span,
        message: message.into(),
    }
}

pub(crate) fn require(condition: bool, span: Span, message: &str) -> Result<()> {
    if condition {
        Ok(())
    } else {
        Err(error(span, message))
    }
}

pub(crate) fn literal(expr: &Expr, value: u64) -> bool {
    matches!(&expr.kind, ExprKind::Int(n) if *n == i128::from(value))
}
pub(crate) fn number(expr: &Expr) -> Result<u64> {
    match expr.kind {
        ExprKind::Int(n) => u64::try_from(n)
            .map_err(|_| error(expr.span, "stream bound must be a nonnegative u64 literal")),
        _ => Err(error(
            expr.span,
            "stream bound must be a nonnegative u64 literal",
        )),
    }
}

pub(crate) fn call<'a>(expr: &'a Expr, expected: &str, arity: usize) -> Result<&'a [Expr]> {
    if let ExprKind::Call(name, args) = &expr.kind
        && name == expected
        && args.len() == arity
    {
        return Ok(args);
    }
    Err(error(
        expr.span,
        format!("expected {expected} with {arity} argument(s)"),
    ))
}
pub(crate) fn nullary(expr: &Expr, expected: &str) -> bool {
    call(expr, expected, 0).is_ok()
}

pub(crate) fn binary(expr: &Expr, op: BinOp) -> Option<(&Expr, &Expr)> {
    if let ExprKind::Binary(actual, left, right) = &expr.kind
        && *actual == op
    {
        Some((left, right))
    } else {
        None
    }
}

#[derive(Default)]
pub(crate) struct Names {
    // The pilot disallows shadowing: binder roles occur in fixed lexical
    // positions, and no name may denote two different role IDs. References
    // are always checked against the role in scope at that exact AST site.
    ids: BTreeMap<String, LocalId>,
    // Linear wrappers and consumed aliases remain unavailable (including for
    // later declarations); they have no runtime LocalId.
    consumed: BTreeSet<String>,
}
impl Names {
    pub(crate) fn bind<'a>(
        &mut self,
        stmt: &'a Stmt,
        id: LocalId,
        ty: &Type,
        mutable: bool,
    ) -> Result<&'a Expr> {
        let StmtKind::Let {
            name,
            ty: actual,
            mutable: actual_mut,
            value,
        } = &stmt.kind
        else {
            return Err(error(stmt.span, "expected a typed local declaration"));
        };
        require(
            actual.as_ref() == Some(ty) && *actual_mut == mutable,
            stmt.span,
            "incorrect declared type or mutability in stream loop",
        )?;
        self.bind_role(name, id, stmt.span)?;
        Ok(value)
    }

    pub(crate) fn bind_role(&mut self, name: &str, id: LocalId, span: Span) -> Result<()> {
        require(
            !self.ids.contains_key(name) && !self.consumed.contains(name),
            span,
            "effect-loop bindings must have distinct lexical names",
        )?;
        self.ids.insert(name.to_owned(), id);
        Ok(())
    }

    pub(crate) fn reserve_consumed(&mut self, name: &str, span: Span) -> Result<()> {
        require(
            !self.ids.contains_key(name) && !self.consumed.contains(name),
            span,
            "effect-loop bindings must have distinct lexical names",
        )?;
        self.consumed.insert(name.to_owned());
        Ok(())
    }

    pub(crate) fn consume_role(&mut self, name: &str, id: LocalId, span: Span) -> Result<()> {
        require(
            self.ids.get(name) == Some(&id),
            span,
            "expected exact available owner binding",
        )?;
        self.ids.remove(name);
        self.consumed.insert(name.to_owned());
        Ok(())
    }

    pub(crate) fn var(&self, expr: &Expr, id: LocalId) -> bool {
        matches!(&expr.kind,ExprKind::Var(name) if self.ids.get(name)==Some(&id))
    }

    pub(crate) fn borrow(&self, expr: &Expr, id: LocalId, mutable: bool) -> bool {
        matches!(&expr.kind,ExprKind::Borrow{mutable:m,expr:target} if *m==mutable && self.var(target,id))
    }

    pub(crate) fn unary_query(&self, expr: &Expr, name: &str, owner: LocalId) -> bool {
        call(expr, name, 1).is_ok_and(|args| self.borrow(&args[0], owner, false))
    }

    pub(crate) fn drop_owner(&self, stmt: &Stmt, owner: LocalId) -> Result<()> {
        let StmtKind::Expr(expr) = &stmt.kind else {
            return Err(error(stmt.span, "expected explicit vec_drop(owner)"));
        };
        let args = call(expr, "vec_drop", 1)?;
        require(
            self.var(&args[0], owner),
            args[0].span,
            "drop must consume the pilot owner",
        )
    }

    pub(crate) fn return_local(&self, stmt: &Stmt, id: LocalId) -> Result<()> {
        require(
            matches!(&stmt.kind,StmtKind::Return(Some(expr)) if self.var(expr,id)),
            stmt.span,
            "return must use the captured initialized length",
        )
    }
}

pub(crate) fn return_zero(stmt: &Stmt) -> Result<()> {
    require(
        matches!(&stmt.kind,StmtKind::Return(Some(expr)) if literal(expr,0)),
        stmt.span,
        "failure path must return literal zero",
    )
}

pub(crate) fn if_parts(stmt: &Stmt) -> Result<(&Expr, &[Stmt], &[Stmt])> {
    if let StmtKind::If {
        condition,
        then_body,
        else_body,
    } = &stmt.kind
    {
        Ok((condition, then_body, else_body))
    } else {
        Err(error(
            stmt.span,
            "expected explicit if in canonical stream pilot",
        ))
    }
}

/// A small, typed proof vocabulary shared by both pilot recognizers.
/// It names proof observations rather than evaluating any host operation.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) enum NatTerm {
    Local(LocalId),
    Literal(u64),
    Result,
    ReadRequests,
    ReadOkCount,
    ReadByteCount,
    OwnerLen(LocalId),
    OwnerCap(LocalId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) enum Clause {
    Eq(NatTerm, NatTerm),
    Le(NatTerm, NatTerm),
    PrefixMatches(LocalId),
    NoNondata,
}

fn nat(
    expr: &Expr,
    names: &Names,
    counter: Option<LocalId>,
    owner: Option<LocalId>,
) -> Option<NatTerm> {
    if let ExprKind::Int(n) = expr.kind {
        return u64::try_from(n).ok().map(NatTerm::Literal);
    }
    if expr.kind == ExprKind::Result {
        return Some(NatTerm::Result);
    }
    if let Some(id) = counter
        && names.var(expr, id)
    {
        return Some(NatTerm::Local(id));
    }
    if nullary(expr, "proof_read_count") {
        return Some(NatTerm::ReadRequests);
    }
    if nullary(expr, "proof_read_ok_count") {
        return Some(NatTerm::ReadOkCount);
    }
    if nullary(expr, "proof_read_byte_count") {
        return Some(NatTerm::ReadByteCount);
    }
    if let Some(id) = owner {
        if names.unary_query(expr, "proof_len", id) {
            return Some(NatTerm::OwnerLen(id));
        }
        if names.unary_query(expr, "proof_cap", id) {
            return Some(NatTerm::OwnerCap(id));
        }
    }
    None
}

fn clause(
    expr: &Expr,
    names: &Names,
    counter: Option<LocalId>,
    owner: Option<LocalId>,
) -> Option<Clause> {
    for op in [BinOp::Eq, BinOp::Le] {
        if let Some((l, r)) = binary(expr, op) {
            let (l, r) = (
                nat(l, names, counter, owner)?,
                nat(r, names, counter, owner)?,
            );
            return Some(if op == BinOp::Eq {
                Clause::Eq(l, r)
            } else {
                Clause::Le(l, r)
            });
        }
    }
    if let Some(id) = owner
        && names.unary_query(expr, "proof_matches_successful_reads", id)
    {
        return Some(Clause::PrefixMatches(id));
    }
    if matches!(&expr.kind,ExprKind::Unary(UnOp::Not,arg) if nullary(arg,"proof_read_ended")) {
        return Some(Clause::NoNondata);
    }
    None
}

/// Every clause is resolved; exact cardinality and set equality exclude
/// unrecognized, duplicate, weaker or extra formulas. The resulting role
/// relation is not proof of the clause's truth.
pub(crate) fn exact_clauses(
    expressions: &[Expr],
    expected: &[Clause],
    names: &Names,
    counter: Option<LocalId>,
    owner: Option<LocalId>,
) -> bool {
    if expressions.len() != expected.len() {
        return false;
    }
    let actual: Option<BTreeSet<_>> = expressions
        .iter()
        .map(|e| clause(e, names, counter, owner))
        .collect();
    actual.is_some_and(|set| {
        set.len() == expressions.len() && set == expected.iter().copied().collect()
    })
}
