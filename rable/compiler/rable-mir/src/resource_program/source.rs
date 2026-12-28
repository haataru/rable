//! Strict ordinary multi-function source boundary. No canned main graph,
//! no source-pattern substitution and no fallback into another profile.
use super::*;
use rable_syntax::{
    self as ast, Diagnostic as SourceDiagnostic, Expr, ExprKind, Span, Stmt, StmtKind, Type, UnOp,
};
use std::collections::BTreeMap;
mod contracts;

type R<T> = Result<T, SourceDiagnostic>;
fn error(span: Span, message: impl Into<String>) -> SourceDiagnostic {
    SourceDiagnostic {
        span,
        message: message.into(),
    }
}
fn need(ok: bool, span: Span, message: &str) -> R<()> {
    if ok {
        Ok(())
    } else {
        Err(error(span, message))
    }
}
fn scalar_type(ty: &Type) -> Option<ScalarType> {
    match ty {
        Type::U8 => Some(ScalarType::U8),
        Type::U64 => Some(ScalarType::U64),
        Type::Bool => Some(ScalarType::Bool),
        _ => None,
    }
}
fn vec_type(ty: &Type) -> bool {
    matches!(ty,Type::Named(name,args) if name=="Vec"&&args==&[Type::U8])
}
fn param_mode(ty: &Type, span: Span) -> R<ParamMode> {
    if let Some(t) = scalar_type(ty) {
        return Ok(ParamMode::Scalar(t));
    }
    if vec_type(ty) {
        return Ok(ParamMode::Take);
    }
    if let Type::Ref { mutable, inner } = ty
        && vec_type(inner)
    {
        return Ok(if *mutable {
            ParamMode::Mut
        } else {
            ParamMode::Share
        });
    }
    Err(error(
        span,
        "resource formal requires scalar, Vec<u8>, &Vec<u8> or &mut Vec<u8>",
    ))
}
fn result_mode(ty: &Type, span: Span) -> R<ResultMode> {
    if *ty == Type::Unit {
        return Ok(ResultMode::Unit);
    }
    if let Some(t) = scalar_type(ty) {
        return Ok(ResultMode::Scalar(t));
    }
    if vec_type(ty) {
        return Ok(ResultMode::Owner);
    }
    Err(error(
        span,
        "resource return requires scalar, unit or Vec<u8>",
    ))
}
fn local_kind(ty: &Type, span: Span) -> R<LocalKind> {
    if let Some(t) = scalar_type(ty) {
        Ok(LocalKind::Scalar(t))
    } else if vec_type(ty) {
        Ok(LocalKind::Owner)
    } else {
        Err(error(
            span,
            "local requires explicit scalar or Vec<u8> type (no stored references)",
        ))
    }
}
fn literal(expr: &Expr, ty: ScalarType) -> R<Operand> {
    match (&expr.kind, ty) {
        (ExprKind::Int(x), ScalarType::U8) => u8::try_from(*x).ok().map(Operand::U8),
        (ExprKind::Int(x), ScalarType::U64) => u64::try_from(*x).ok().map(Operand::U64),
        (ExprKind::Bool(x), ScalarType::Bool) => Some(Operand::Bool(*x)),
        _ => None,
    }
    .ok_or_else(|| error(expr.span, "expected exact scalar literal within its type"))
}
fn op_arg_type(
    op: BinOp,
    left: Option<ScalarType>,
    right: Option<ScalarType>,
    expected: Option<ScalarType>,
    span: Span,
) -> R<ScalarType> {
    use BinOp::*;
    let argument = match op {
        And | Or => ScalarType::Bool,
        Add | Sub => expected.or(left).or(right).unwrap_or(ScalarType::U64),
        Eq | Ne | Lt | Le | Gt | Ge => left.or(right).unwrap_or(ScalarType::U64),
        _ => return Err(error(span, "unsupported resource scalar operator")),
    };
    need(
        left.is_none_or(|t| t == argument) && right.is_none_or(|t| t == argument),
        span,
        "scalar operands have incompatible types",
    )?;
    let result = binary_type(op, argument, argument)
        .ok_or_else(|| error(span, "invalid operator for scalar type"))?;
    need(
        expected.is_none_or(|t| t == result),
        span,
        "scalar result has wrong type",
    )?;
    Ok(argument)
}

#[derive(Clone)]
struct Signature {
    params: Vec<ResourceParam>,
    locals: Vec<ResourceLocal>,
    names: BTreeMap<String, LocalId>,
    result: ResultMode,
}
fn signature(f: &ast::Function, canonical: bool) -> R<Signature> {
    need(
        f.verified
            && !f.total
            && !f.is_generic()
            && f.decreases.is_none()
            && (f.effects == [ast::Effect::Alloc] || (canonical && f.effects.is_empty())),
        f.span,
        "resource functions require #[verified], no generics/totality, exactly effects [Alloc]",
    )?;
    need(
        f.params.len() <= MAX_PARAMS,
        f.span,
        "resource parameter limit",
    )?;
    let mut params = Vec::new();
    let mut locals = Vec::new();
    let mut names = BTreeMap::new();
    for p in &f.params {
        need(
            !p.mutable,
            p.span,
            "resource parameter bindings are immutable",
        )?;
        let mode = param_mode(&p.ty, p.span)?;
        let local = locals.len();
        need(
            names.insert(p.name.clone(), local).is_none(),
            p.span,
            "duplicate parameter name",
        )?;
        params.push(ResourceParam { local, mode });
        locals.push(ResourceLocal {
            kind: mode.kind(),
            mutable: false,
        });
    }
    let result = result_mode(&f.ret, f.span)?;
    if f.effects.is_empty() {
        need(
            params
                .iter()
                .all(|p| matches!(p.mode, ParamMode::Scalar(_)))
                && matches!(result, ResultMode::Scalar(_)),
            f.span,
            "canonical ordinary boundary requires scalar-only parameters and scalar return",
        )?;
    }
    need(
        !f.ensures.is_empty(),
        f.span,
        "resource function requires an explicit ensures contract",
    )?;
    Ok(Signature {
        params,
        locals,
        names,
        result,
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Binding {
    id: LocalId,
    kind: LocalKind,
    mutable: bool,
    available: bool,
}
#[derive(Clone, Default)]
struct Draft {
    ops: Vec<ResourceOp>,
    spans: Vec<Span>,
    exit: Option<(ResourceExit, Span)>,
}
struct Builder<'a> {
    signatures: &'a [Signature],
    function_ids: &'a BTreeMap<String, usize>,
    locals: Vec<ResourceLocal>,
    scopes: Vec<BTreeMap<String, Binding>>,
    blocks: Vec<Draft>,
    at: Option<BlockId>,
    result: ResultMode,
    steps: usize,
    ops: usize,
}
impl<'a> Builder<'a> {
    fn new(
        sig: &Signature,
        signatures: &'a [Signature],
        function_ids: &'a BTreeMap<String, usize>,
    ) -> Self {
        let scope = sig
            .names
            .iter()
            .map(|(name, &id)| {
                let l = sig.locals[id];
                (
                    name.clone(),
                    Binding {
                        id,
                        kind: l.kind,
                        mutable: l.mutable,
                        available: true,
                    },
                )
            })
            .collect();
        Self {
            signatures,
            function_ids,
            locals: sig.locals.clone(),
            scopes: vec![scope],
            blocks: vec![Draft::default()],
            at: Some(0),
            result: sig.result,
            steps: 0,
            ops: 0,
        }
    }
    fn charge(&mut self, span: Span) -> R<()> {
        self.steps += 1;
        need(
            self.steps <= MAX_WORK && self.scopes.len() <= 64,
            span,
            "resource source work/scope limit",
        )
    }
    fn slot(&mut self, kind: LocalKind, mutable: bool, span: Span) -> R<LocalId> {
        need(self.locals.len() < MAX_LOCALS, span, "resource local limit")?;
        let id = self.locals.len();
        self.locals.push(ResourceLocal { kind, mutable });
        Ok(id)
    }
    fn block(&mut self, span: Span) -> R<BlockId> {
        need(self.blocks.len() < MAX_BLOCKS, span, "resource block limit")?;
        let id = self.blocks.len();
        self.blocks.push(Draft::default());
        Ok(id)
    }
    fn emit(&mut self, op: ResourceOp, span: Span) -> R<()> {
        need(self.ops < MAX_OPS, span, "resource operation limit")?;
        self.ops += 1;
        let b = &mut self.blocks[self.at.expect("active source block")];
        b.ops.push(op);
        b.spans.push(span);
        Ok(())
    }
    fn finish(&mut self, exit: ResourceExit, span: Span) {
        self.blocks[self.at.take().expect("active source block")].exit = Some((exit, span));
    }
    fn find(&self, name: &str) -> Option<Binding> {
        self.scopes.iter().rev().find_map(|s| s.get(name).copied())
    }
    fn binding(&self, name: &str, span: Span) -> R<Binding> {
        let b = self
            .find(name)
            .ok_or_else(|| error(span, format!("unknown resource local '{name}'")))?;
        need(b.available, span, "use after move or drop of owner")?;
        Ok(b)
    }
    fn direct(&self, e: &Expr) -> R<Binding> {
        let ExprKind::Var(name) = &e.kind else {
            return Err(error(e.span, "expected direct local"));
        };
        self.binding(name, e.span)
    }
    fn consume(&mut self, e: &Expr) -> R<LocalId> {
        let b = self.direct(e)?;
        need(
            b.kind == LocalKind::Owner,
            e.span,
            "cannot consume borrowed or scalar value",
        )?;
        let ExprKind::Var(name) = &e.kind else {
            unreachable!()
        };
        self.scopes
            .iter_mut()
            .rev()
            .find_map(|s| s.get_mut(name))
            .expect("resolved name")
            .available = false;
        Ok(b.id)
    }
    fn primitive_owner(&self, e: &Expr, mutation: bool) -> R<LocalId> {
        if let ExprKind::Borrow { mutable, expr } = &e.kind {
            let b = self.direct(expr)?;
            need(
                *mutable == mutation && b.kind == LocalKind::Owner && (!mutation || b.mutable),
                e.span,
                "primitive requires exact local owner borrow and mutability",
            )?;
            Ok(b.id)
        } else {
            let b = self.direct(e)?;
            need(
                if mutation {
                    b.kind == LocalKind::Exclusive
                } else {
                    matches!(b.kind, LocalKind::Shared | LocalKind::Exclusive)
                },
                e.span,
                "primitive requires direct borrowed formal or matching owner borrow",
            )?;
            Ok(b.id)
        }
    }
    fn call_borrow(&self, e: &Expr, mutation: bool) -> R<LocalId> {
        let ExprKind::Borrow { mutable, expr } = &e.kind else {
            return Err(error(
                e.span,
                "callee requires explicit borrow of locally owned Vec; borrowed formal forwarding not admitted",
            ));
        };
        let b = self.direct(expr)?;
        need(
            *mutable == mutation && b.kind == LocalKind::Owner && (!mutation || b.mutable),
            e.span,
            "call requires exact whole-owner borrow mode",
        )?;
        Ok(b.id)
    }
    fn hint(&self, e: &Expr, depth: usize) -> R<Option<ScalarType>> {
        need(depth <= 64, e.span, "scalar expression nesting limit")?;
        Ok(match &e.kind {
            ExprKind::Bool(_) => Some(ScalarType::Bool),
            ExprKind::Int(_) => None,
            ExprKind::Var(n) => match self.binding(n, e.span)?.kind {
                LocalKind::Scalar(t) => Some(t),
                _ => return Err(error(e.span, "owner/ref cannot be a scalar value")),
            },
            ExprKind::Unary(UnOp::Not, _) => Some(ScalarType::Bool),
            ExprKind::Binary(op, l, r) => {
                if matches!(op, BinOp::Add | BinOp::Sub) {
                    self.hint(l, depth + 1)?.or(self.hint(r, depth + 1)?)
                } else {
                    Some(ScalarType::Bool)
                }
            }
            _ => {
                return Err(error(
                    e.span,
                    "expected side-effect-free scalar expression (resource calls must be complete)",
                ));
            }
        })
    }
    fn scalar(&mut self, e: &Expr, expected: ScalarType, depth: usize) -> R<Operand> {
        self.charge(e.span)?;
        need(depth <= 64, e.span, "scalar expression nesting limit")?;
        match &e.kind {
            ExprKind::Var(n) => {
                let b = self.binding(n, e.span)?;
                need(
                    b.kind == LocalKind::Scalar(expected),
                    e.span,
                    "scalar local has wrong type",
                )?;
                Ok(Operand::Local(b.id))
            }
            ExprKind::Int(_) | ExprKind::Bool(_) => literal(e, expected),
            ExprKind::Unary(UnOp::Not, value) => {
                need(expected == ScalarType::Bool, e.span, "not requires bool")?;
                let value = self.scalar(value, ScalarType::Bool, depth + 1)?;
                let dest = self.slot(LocalKind::Scalar(expected), false, e.span)?;
                self.emit(ResourceOp::Not { dest, value }, e.span)?;
                Ok(Operand::Local(dest))
            }
            ExprKind::Binary(op, left, right) => {
                let t = op_arg_type(
                    *op,
                    self.hint(left, depth + 1)?,
                    self.hint(right, depth + 1)?,
                    Some(expected),
                    e.span,
                )?;
                let lhs = self.scalar(left, t, depth + 1)?;
                if matches!(op, BinOp::And | BinOp::Or) {
                    // Preserve short-circuit evaluation of checked arithmetic
                    // in the RHS instead of eagerly materializing both sides.
                    let eval = self.block(e.span)?;
                    let skip = self.block(e.span)?;
                    let join = self.block(e.span)?;
                    let dest = self.slot(LocalKind::Scalar(ScalarType::Bool), true, e.span)?;
                    let (then_block, else_block) = if *op == BinOp::And {
                        (eval, skip)
                    } else {
                        (skip, eval)
                    };
                    self.finish(
                        ResourceExit::Branch {
                            condition: lhs,
                            then_block,
                            else_block,
                        },
                        e.span,
                    );
                    self.at = Some(skip);
                    self.emit(
                        ResourceOp::Assign {
                            dest,
                            value: Operand::Bool(*op == BinOp::Or),
                        },
                        e.span,
                    )?;
                    self.finish(ResourceExit::Goto(join), e.span);
                    self.at = Some(eval);
                    let rhs = self.scalar(right, t, depth + 1)?;
                    self.emit(ResourceOp::Assign { dest, value: rhs }, e.span)?;
                    self.finish(ResourceExit::Goto(join), e.span);
                    self.at = Some(join);
                    return Ok(Operand::Local(dest));
                }
                let rhs = self.scalar(right, t, depth + 1)?;
                let dest = self.slot(LocalKind::Scalar(expected), false, e.span)?;
                self.emit(
                    ResourceOp::Binary {
                        dest,
                        op: *op,
                        left: lhs,
                        right: rhs,
                    },
                    e.span,
                )?;
                Ok(Operand::Local(dest))
            }
            _ => Err(error(
                e.span,
                "unsupported scalar expression or nested resource call",
            )),
        }
    }
    fn user_call(
        &mut self,
        name: &str,
        args: &[Expr],
        dest: CallDest,
        result: ResultMode,
        span: Span,
    ) -> R<()> {
        let id = *self
            .function_ids
            .get(name)
            .ok_or_else(|| error(span, format!("unknown resource function '{name}'")))?;
        let sig = &self.signatures[id];
        need(
            sig.result == result && args.len() == sig.params.len(),
            span,
            "resource call arity/result mismatch",
        )?;
        let modes: Vec<_> = sig.params.iter().map(|p| p.mode).collect();
        let mut actuals = Vec::with_capacity(args.len());
        let mut reserved = BTreeMap::<LocalId, bool>::new();
        for (expr, mode) in args.iter().zip(modes) {
            let arg = match mode {
                ParamMode::Scalar(t) => CallArg::Scalar(self.scalar(expr, t, 0)?),
                ParamMode::Take => {
                    let b = self.direct(expr)?;
                    need(
                        !reserved.contains_key(&b.id),
                        expr.span,
                        "aliasing take of reserved owner",
                    )?;
                    let local = self.consume(expr)?;
                    reserved.insert(local, true);
                    CallArg::Take(local)
                }
                ParamMode::Share | ParamMode::Mut => {
                    let unique = mode == ParamMode::Mut;
                    let local = self.call_borrow(expr, unique)?;
                    if let Some(prev) = reserved.insert(local, unique) {
                        need(
                            !prev && !unique,
                            expr.span,
                            "aliased exclusive call arguments",
                        )?;
                    }
                    if unique {
                        CallArg::Mut(local)
                    } else {
                        CallArg::Share(local)
                    }
                }
            };
            actuals.push(arg);
        }
        self.emit(
            ResourceOp::Call {
                callee: id,
                args: actuals,
                dest,
            },
            span,
        )
    }
    fn scalar_rhs(&mut self, dest: LocalId, ty: ScalarType, e: &Expr) -> R<()> {
        if let ExprKind::Call(name, args) = &e.kind {
            use ScalarType::*;
            let op = match (name.as_str(), args.as_slice(), ty) {
                ("vec_try_reserve", [owner, capacity], Bool) => ResourceOp::ReserveTo {
                    owner: self.primitive_owner(owner, true)?,
                    capacity: self.scalar(capacity, U64, 0)?,
                    success: dest,
                },
                ("vec_try_push", [owner, byte], Bool) => ResourceOp::Push {
                    owner: self.primitive_owner(owner, true)?,
                    byte: self.scalar(byte, U8, 0)?,
                    success: dest,
                },
                ("vec_len", [owner], U64) => ResourceOp::Len {
                    owner: self.primitive_owner(owner, false)?,
                    dest,
                },
                ("vec_at", [owner, index], U8) => ResourceOp::At {
                    owner: self.primitive_owner(owner, false)?,
                    index: self.scalar(index, U64, 0)?,
                    dest,
                },
                _ => {
                    return self.user_call(
                        name,
                        args,
                        CallDest::Scalar(dest),
                        ResultMode::Scalar(ty),
                        e.span,
                    );
                }
            };
            return self.emit(op, e.span);
        }
        let value = self.scalar(e, ty, 0)?;
        self.emit(ResourceOp::Assign { dest, value }, e.span)
    }
    fn owner_rhs(&mut self, dest: LocalId, e: &Expr) -> R<()> {
        match &e.kind {
            ExprKind::Var(_) => {
                let source = self.consume(e)?;
                self.emit(ResourceOp::Move { source, dest }, e.span)
            }
            ExprKind::GenericCall {
                name,
                type_args,
                args,
            } if name == "vec_empty" && type_args == &[Type::U8] && args.is_empty() => {
                self.emit(ResourceOp::Empty { owner: dest }, e.span)
            }
            ExprKind::Call(name, args) => {
                self.user_call(name, args, CallDest::Owner(dest), ResultMode::Owner, e.span)
            }
            _ => Err(error(
                e.span,
                "owner requires exact Vec empty creation, consuming move or owned call result",
            )),
        }
    }
    fn scoped_body(&mut self, stmts: &[Stmt], span: Span) -> R<()> {
        need(self.scopes.len() < 64, span, "resource lexical scope limit")?;
        self.scopes.push(BTreeMap::new());
        self.body(stmts)?;
        let scope = self.scopes.pop().expect("scope");
        if self.at.is_some() {
            need(
                !scope
                    .values()
                    .any(|b| b.kind == LocalKind::Owner && b.available),
                span,
                "live branch-local owner at scope exit; consume or drop explicitly",
            )?;
        }
        Ok(())
    }
    fn branches(
        &mut self,
        condition: &Expr,
        then_body: &[Stmt],
        else_body: &[Stmt],
        span: Span,
    ) -> R<()> {
        let cond = self.scalar(condition, ScalarType::Bool, 0)?;
        let then_block = self.block(span)?;
        let else_block = self.block(span)?;
        self.finish(
            ResourceExit::Branch {
                condition: cond,
                then_block,
                else_block,
            },
            condition.span,
        );
        let incoming = self.scopes.clone();
        self.at = Some(then_block);
        self.scoped_body(then_body, span)?;
        let then_end = self.at;
        let left = std::mem::replace(&mut self.scopes, incoming);
        self.at = Some(else_block);
        self.scoped_body(else_body, span)?;
        let else_end = self.at;
        if else_end.is_none() {
            self.scopes = left;
        } else if then_end.is_some() {
            need(
                left == self.scopes,
                span,
                "incoming branches disagree on live owner bindings",
            )?;
        }
        if then_end.is_some() || else_end.is_some() {
            let join = self.block(span)?;
            for end in [then_end, else_end].into_iter().flatten() {
                self.at = Some(end);
                self.finish(ResourceExit::Goto(join), span);
            }
            self.at = Some(join);
        }
        Ok(())
    }
    fn body(&mut self, stmts: &[Stmt]) -> R<()> {
        for stmt in stmts {
            self.charge(stmt.span)?;
            need(
                self.at.is_some(),
                stmt.span,
                "statement after unconditional return is unsupported",
            )?;
            match &stmt.kind {
                StmtKind::Let {
                    name,
                    ty,
                    mutable,
                    value,
                } => {
                    need(
                        !self.scopes.last().unwrap().contains_key(name),
                        stmt.span,
                        "duplicate local declaration",
                    )?;
                    let ty = ty
                        .as_ref()
                        .ok_or_else(|| error(stmt.span, "explicit local type required"))?;
                    let kind = local_kind(ty, stmt.span)?;
                    let dest = self.slot(kind, *mutable, stmt.span)?;
                    match kind {
                        LocalKind::Owner => self.owner_rhs(dest, value)?,
                        LocalKind::Scalar(t) => self.scalar_rhs(dest, t, value)?,
                        _ => unreachable!(),
                    }
                    self.scopes.last_mut().unwrap().insert(
                        name.clone(),
                        Binding {
                            id: dest,
                            kind,
                            mutable: *mutable,
                            available: true,
                        },
                    );
                }
                StmtKind::Assign { target, value } => {
                    let b = self.direct(target)?;
                    need(b.mutable, target.span, "immutable local assignment")?;
                    let LocalKind::Scalar(t) = b.kind else {
                        return Err(error(
                            target.span,
                            "owner assignment would overwrite a live resource",
                        ));
                    };
                    self.scalar_rhs(b.id, t, value)?;
                }
                StmtKind::Expr(e) => {
                    let ExprKind::Call(name, args) = &e.kind else {
                        return Err(error(e.span, "expected explicit resource operation/call"));
                    };
                    if name == "vec_drop" {
                        let [owner] = args.as_slice() else {
                            return Err(error(e.span, "vec_drop takes one owner"));
                        };
                        let owner = self.consume(owner)?;
                        self.emit(ResourceOp::Drop { owner }, e.span)?;
                    } else {
                        self.user_call(name, args, CallDest::Unit, ResultMode::Unit, e.span)?;
                    }
                }
                StmtKind::If {
                    condition,
                    then_body,
                    else_body,
                } => self.branches(condition, then_body, else_body, stmt.span)?,
                StmtKind::Return(value) => {
                    let exit = match (self.result, value) {
                        (ResultMode::Unit, None) => ResourceExit::ReturnUnit,
                        (ResultMode::Owner, Some(e)) => ResourceExit::ReturnOwner(self.consume(e)?),
                        (ResultMode::Scalar(t), Some(e)) => {
                            let value = if matches!(&e.kind, ExprKind::Call(..)) {
                                let dest = self.slot(LocalKind::Scalar(t), false, e.span)?;
                                self.scalar_rhs(dest, t, e)?;
                                Operand::Local(dest)
                            } else {
                                self.scalar(e, t, 0)?
                            };
                            ResourceExit::ReturnScalar(value)
                        }
                        _ => {
                            return Err(error(
                                stmt.span,
                                "return does not match resource signature",
                            ));
                        }
                    };
                    self.finish(exit, stmt.span);
                }
                _ => {
                    return Err(error(
                        stmt.span,
                        "unsupported statement in acyclic resource profile",
                    ));
                }
            }
        }
        Ok(())
    }
}

fn reserved(name: &str) -> bool {
    matches!(
        name,
        "vec_empty"
            | "vec_try_reserve"
            | "vec_try_push"
            | "vec_len"
            | "vec_at"
            | "vec_drop"
            | "proof_len"
            | "proof_cap"
            | "proof_at"
            | "proof_fresh_owner"
            | "proof_same_owner"
    )
}

fn project(program: &ast::Program, canonical: bool) -> R<CanonicalResourceBodies> {
    let span = program
        .functions
        .first()
        .map_or(Span::default(), |f| f.span);
    need(
        !program.functions.is_empty()
            && program.functions.len() <= MAX_FUNCTIONS
            && program.structs.is_empty()
            && program.enums.is_empty()
            && program.constants.is_empty(),
        span,
        "resource module requires standalone ordinary functions, no aggregate/generic declarations",
    )?;
    let mut signatures = Vec::new();
    let mut names = BTreeMap::new();
    for (id, f) in program.functions.iter().enumerate() {
        need(
            !reserved(&f.name) && names.insert(f.name.clone(), id).is_none(),
            f.span,
            "duplicate or reserved resource function name",
        )?;
        signatures.push(signature(f, canonical)?);
    }
    let entry = *names
        .get("main")
        .ok_or_else(|| error(span, "resource program requires main"))?;
    need(
        program.functions[entry].effects == [ast::Effect::Alloc],
        program.functions[entry].span,
        "canonical resource entry must declare exactly effects [Alloc]",
    )?;
    let mut functions = Vec::new();
    let mut locations = Vec::new();
    for (f, sig) in program.functions.iter().zip(&signatures) {
        if f.effects.is_empty() {
            // The ordinary body and its contracts are deliberately not
            // lowered into a resource function. The canonical module
            // separately retains and checks their actual ordinary MIR.
            functions.push(CanonicalBody::Pure(CanonicalPureSignature {
                name: f.name.clone(),
                params: sig.params.clone(),
                result: sig.result,
            }));
            locations.push((f.span, vec![]));
            continue;
        }
        let (requires, ensures, return_origin) = contracts::lower_contracts(f, sig)?;
        let mut b = Builder::new(sig, &signatures, &names);
        b.body(&f.body)?;
        need(
            b.at.is_none(),
            f.span,
            "all ordinary resource paths must explicitly return",
        )?;
        let spans = b
            .blocks
            .iter()
            .map(|d| (d.spans.clone(), d.exit.as_ref().expect("terminated").1))
            .collect::<Vec<_>>();
        let blocks = b
            .blocks
            .into_iter()
            .map(|d| ResourceBlock {
                ops: d.ops,
                exit: d.exit.expect("terminated").0,
            })
            .collect();
        functions.push(CanonicalBody::Resource(ResourceFunction {
            name: f.name.clone(),
            params: sig.params.clone(),
            locals: b.locals,
            result: sig.result,
            return_origin,
            entry: 0,
            blocks,
            requires,
            ensures,
        }));
        locations.push((f.span, spans));
    }
    let result = CanonicalResourceBodies { functions, entry };
    super::check::check_canonical(&result).map_err(|d| {
        let at = d
            .function
            .and_then(|id| locations.get(id))
            .map_or(span, |(fs, blocks)| {
                d.block
                    .and_then(|id| blocks.get(id))
                    .map_or(*fs, |(ops, exit)| {
                        d.op.and_then(|i| ops.get(i)).copied().unwrap_or(*exit)
                    })
            });
        error(at, format!("resource structural check: {:?}", d.issue))
    })?;
    Ok(result)
}
/// Staged source lowering only; no proof, execution or CLI admission.
pub fn lower_source(program: &ast::Program) -> Result<ResourceProgram, Vec<SourceDiagnostic>> {
    let checked = project(program, false).map_err(|d| vec![d])?;
    // The historical route has already required exact [Alloc] for every
    // declaration. It cannot admit ordinary boundary signatures.
    let functions = checked
        .functions
        .into_iter()
        .map(|body| match body {
            CanonicalBody::Resource(body) => body,
            CanonicalBody::Pure(_) => unreachable!("strict resource route excludes pure functions"),
        })
        .collect();
    Ok(ResourceProgram {
        functions,
        entry: checked.entry,
    })
}

/// Resource-only projection of an exact canonical AST. Global function
/// indices are retained in every Call, including calls to ordinary scalar
/// signatures. Pure bodies must be lowered and verified by the caller in
/// ordinary MIR from the same AST; this function grants no such authority.
pub fn lower_canonical_resource_bodies(
    program: &ast::Program,
) -> Result<CanonicalResourceBodies, Vec<SourceDiagnostic>> {
    project(program, true).map_err(|d| vec![d])
}
