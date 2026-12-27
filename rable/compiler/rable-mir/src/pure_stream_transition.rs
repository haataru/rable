//! Proof-only initialization and transition closure for bounded Copy state.
//! This is an ordinary pure graph, not an I/O operation or native admission.
use crate::{Function, Program, RawModuleUnit, Ty, lower, pure_line_io, resolve_project_modules};
use rable_syntax::{
    self as ast, BinOp, Diagnostic, Expr, ExprKind as E, Span, Stmt, StmtKind, Type, UnOp,
};
use std::collections::BTreeSet;

const INIT: &str = "stream_init";
const STEP: &str = "stream_step";
// Compiler-only identity, inserted after ordinary canonical resolution.
const WRAPPER: &str = "__rable_module_stream_transition";
const MAX_CONTRACT_NODES: usize = 200_000;
const MAX_CONTRACT_DEPTH: usize = 128;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PureStreamTransition {
    original: ast::Program,
    projection: Program,
    init: usize,
    original_step: usize,
    step: usize,
}

#[derive(Clone, Copy, Debug)]
pub struct StreamTransitionEntries<'a> {
    pub init: &'a Function,
    pub original_step: &'a Function,
    pub step: &'a Function,
    pub state_ty: &'a Ty,
    pub transition_ty: &'a Ty,
}

impl PureStreamTransition {
    pub fn projection(&self) -> &Program {
        &self.projection
    }

    /// Reconstruct the complete strengthened graph from exactly the
    /// resolved original, not from caller-provided function indices or
    /// a preselected proof graph.
    pub fn checked_entries(&self) -> Result<StreamTransitionEntries<'_>, String> {
        let rebuilt = transform(&self.original)
            .map_err(|why| format!("stream plan reconstruction: {why:?}"))?;
        if self.projection != rebuilt.projection
            || self.init != rebuilt.init
            || self.original_step != rebuilt.original_step
            || self.step != rebuilt.step
        {
            return Err("stream transition plan differs from exact reconstruction".into());
        }
        self.entries()
    }

    fn entries(&self) -> Result<StreamTransitionEntries<'_>, String> {
        let get = |index: usize, name: &str| {
            self.projection
                .functions
                .get(index)
                .filter(|f| f.name == name)
                .ok_or("missing exact stream transition entry")
        };
        let init = get(self.init, INIT)?;
        let original_step = get(self.original_step, STEP)?;
        let step = get(self.step, WRAPPER)?;
        check_types(init, original_step)?;
        check_types(init, step)?;
        if original_step.ret != step.ret {
            return Err("stream wrapper result nominal mismatch".into());
        }
        Ok(StreamTransitionEntries {
            init,
            original_step,
            step,
            state_ty: &init.ret,
            transition_ty: &step.ret,
        })
    }
}

fn err(span: Span, message: impl Into<String>) -> Vec<Diagnostic> {
    vec![Diagnostic {
        span,
        message: message.into(),
    }]
}

fn expr(span: Span, kind: E) -> Expr {
    Expr { span, kind }
}
fn var(span: Span, name: &str) -> Expr {
    expr(span, E::Var(name.into()))
}
fn field(span: Span, base: Expr, name: &str) -> Expr {
    expr(span, E::Field(Box::new(base), name.into()))
}
fn binary(span: Span, op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
    expr(span, E::Binary(op, Box::new(lhs), Box::new(rhs)))
}

fn consume(depth: usize, remaining: &mut usize) -> Result<(), String> {
    if depth > MAX_CONTRACT_DEPTH {
        return Err("stream invariant expression depth budget".into());
    }
    *remaining = remaining
        .checked_sub(1)
        .ok_or("stream invariant expression budget")?;
    Ok(())
}

// Classify each complete requires clause. No mixed clause is split or
// weakened into an assumption. Inspect all expression shapes so a state-only
// unsupported operation cannot silently disappear from the closure invariant.
pub(crate) fn mentions(
    e: &Expr,
    state: &str,
    input: &[ast::Param],
    depth: usize,
    remaining: &mut usize,
    state_seen: &mut bool,
    input_seen: &mut bool,
) -> Result<(), String> {
    consume(depth, remaining)?;
    let mut visit = |e: &Expr| {
        mentions(
            e,
            state,
            input,
            depth + 1,
            remaining,
            state_seen,
            input_seen,
        )
    };
    match &e.kind {
        E::Var(n) => {
            *state_seen |= n == state;
            *input_seen |= input.iter().any(|p| p.name == *n);
        }
        E::Int(_) | E::Bool(_) | E::ConstValue { .. } | E::Result | E::EnumVariant { .. } => (),
        E::Old(x)
        | E::Unary(_, x)
        | E::Len(x)
        | E::Deref(x)
        | E::Field(x, _)
        | E::Borrow { expr: x, .. }
        | E::Cast { operand: x, .. }
        | E::IsVariant { value: x, .. }
        | E::Payload { value: x, .. } => visit(x)?,
        E::Binary(_, x, y) | E::Index(x, y) => {
            visit(x)?;
            visit(y)?;
        }
        E::RangeIndex { base, start, end } => {
            visit(base)?;
            visit(start)?;
            visit(end)?;
        }
        E::Quantifier {
            lower, upper, body, ..
        } => {
            visit(lower)?;
            visit(upper)?;
            visit(body)?;
        }
        E::Array(xs)
        | E::Call(_, xs)
        | E::GenericCall { args: xs, .. }
        | E::TraitCall { args: xs, .. }
        | E::EnumConstruct { args: xs, .. } => {
            for x in xs {
                visit(x)?;
            }
        }
        E::MethodCall { receiver, args, .. } => {
            visit(receiver)?;
            for x in args {
                visit(x)?;
            }
        }
        E::Record { fields, .. } => {
            for (_, x) in fields {
                visit(x)?;
            }
        }
    }
    Ok(())
}

// The invariant is deliberately bounded, direct field predicates rather
// than arbitrary computation. Canonical constant identifiers are safe to
// preserve across scopes; ordinary lowering resolves and typechecks them.
pub(crate) fn substitute(
    e: &Expr,
    state: &str,
    replacement: &Expr,
    constants: &BTreeSet<&str>,
    depth: usize,
    remaining: &mut usize,
) -> Result<Expr, String> {
    consume(depth, remaining)?;
    let mut visit = |e: &Expr| substitute(e, state, replacement, constants, depth + 1, remaining);
    let kind = match &e.kind {
        E::Int(_) | E::Bool(_) | E::ConstValue { .. } => e.kind.clone(),
        E::Var(n) if constants.contains(n.as_str()) => e.kind.clone(),
        E::Field(base, name) if matches!(&base.kind, E::Var(n) if n == state) => {
            E::Field(Box::new(replacement.clone()), name.clone())
        }
        E::Binary(
            op @ (BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::And
            | BinOp::Or),
            a,
            b,
        ) => E::Binary(*op, Box::new(visit(a)?), Box::new(visit(b)?)),
        E::Unary(UnOp::Not, a) => E::Unary(UnOp::Not, Box::new(visit(a)?)),
        E::Unary(UnOp::Neg, a) if matches!(a.kind, E::Int(_) | E::ConstValue { .. }) => {
            E::Unary(UnOp::Neg, Box::new(visit(a)?))
        }
        _ => {
            return Err(
                "unsupported state-only stream invariant; use direct scalar field predicates"
                    .into(),
            );
        }
    };
    Ok(expr(e.span, kind))
}

fn scalar(t: &Ty) -> bool {
    t.is_integer() || *t == Ty::Bool
}

fn fields(t: &Ty) -> Result<&[(String, Ty)], String> {
    let Ty::Record { fields, .. } = t else {
        return Err("stream profile requires nominal records".into());
    };
    t.record_layout()
        .ok_or("invalid bounded stream record layout")?;
    Ok(fields)
}

fn check_types(init: &Function, step: &Function) -> Result<(), String> {
    let state = fields(&init.ret)?;
    if !(1..=8).contains(&state.len()) || state.iter().any(|(_, t)| !scalar(t)) {
        return Err("stream State requires 1..=8 flat scalar Copy fields".into());
    }
    if !init.params.is_empty() || !init.total || !init.verified || !step.total || !step.verified {
        return Err("stream entries must be explicitly total and verified".into());
    }
    let expected = [&init.ret, &Ty::U64, &Ty::U64, &Ty::U64, &Ty::U8];
    if step.params.len() != expected.len()
        || !step.params.iter().zip(expected).all(|(&id, ty)| {
            step.locals
                .get(id)
                .is_some_and(|l| !l.mutable && &l.ty == ty)
        })
        || step
            .params
            .iter()
            .enumerate()
            .any(|(i, id)| step.params[..i].contains(id))
    {
        return Err("stream step parameter type or nominal mismatch".into());
    }
    let [
        (next, next_ty),
        (report, report_ty),
        (status, status_ty),
        (stop, stop_ty),
    ] = fields(&step.ret)?
    else {
        return Err("stream Step requires exactly next,report,status,stop".into());
    };
    if next != "next"
        || next_ty != &init.ret
        || report != "report"
        || status != "status"
        || *status_ty != Ty::U8
        || stop != "stop"
        || *stop_ty != Ty::Bool
    {
        return Err("invalid stream Step field types or exact State identity".into());
    }
    let report_fields = fields(report_ty)?;
    if report_fields.len() != 3
        || !report_fields
            .iter()
            .zip(["lo", "hi", "used"])
            .all(|((n, t), want)| n == want && *t == Ty::U64)
    {
        return Err("stream report requires lo:u64, hi:u64, used:u64 in order".into());
    }
    Ok(())
}

fn source_root(f: &ast::Function) -> bool {
    !f.is_generic()
        && f.verified
        && f.total
        && f.effects.is_empty()
        && f.params.iter().all(|p| !p.mutable)
}
fn named(t: &Type) -> bool {
    matches!(t, Type::Named(_, args) if args.is_empty())
}

fn transform(original: &ast::Program) -> Result<PureStreamTransition, Vec<Diagnostic>> {
    let span = Span::default();
    let fail = |message: &str| err(span, message);
    let select = |name: &str| {
        let mut entries = original
            .functions
            .iter()
            .enumerate()
            .filter(|(_, f)| f.name == name);
        let entry = entries
            .next()
            .ok_or_else(|| fail("missing root stream_init or stream_step"))?;
        if entries.next().is_some() {
            return Err(fail("ambiguous root stream entry"));
        }
        Ok(entry)
    };
    if original
        .functions
        .iter()
        .any(|f| f.name == WRAPPER || f.name == "main")
    {
        return Err(fail(
            "stream transition profile has no main or source-defined wrapper",
        ));
    }
    let (init_index, init) = select(INIT)?;
    let (step_index, step) = select(STEP)?;
    if !source_root(init)
        || !source_root(step)
        || !init.params.is_empty()
        || !init.requires.iter().all(|e| e.kind == E::Bool(true))
        || !named(&init.ret)
        || !named(&step.ret)
        || step.params.len() != 5
    {
        return Err(fail("invalid pure stream_init/stream_step declarations"));
    }
    let [state, lo, hi, used, kind] = step.params.as_slice() else {
        return Err(fail("missing stream step inputs"));
    };
    if state.ty != init.ret
        || ![lo, hi, used].iter().all(|p| p.ty == Type::U64)
        || kind.ty != Type::U8
    {
        return Err(fail(
            "stream step requires the exact State and u64,u64,u64,u8 inputs",
        ));
    }
    let mut remaining = MAX_CONTRACT_NODES;
    let constants = original
        .constants
        .iter()
        .map(|c| c.name.as_str())
        .collect::<BTreeSet<_>>();
    let mut invariant = Vec::new();
    for clause in &step.requires {
        let mut state_seen = false;
        let mut input_seen = false;
        mentions(
            clause,
            &state.name,
            &step.params[1..],
            1,
            &mut remaining,
            &mut state_seen,
            &mut input_seen,
        )
        .map_err(|why| err(clause.span, why))?;
        if state_seen && !input_seen {
            invariant.push(
                substitute(
                    clause,
                    &state.name,
                    &var(clause.span, &state.name),
                    &constants,
                    1,
                    &mut remaining,
                )
                .map_err(|why| err(clause.span, why))?,
            );
        }
    }
    let result = expr(span, E::Result);
    let next = field(span, result.clone(), "next");
    let instantiate = |replacement: &Expr, remaining: &mut usize| {
        invariant
            .iter()
            .map(|e| {
                substitute(e, &state.name, replacement, &constants, 1, remaining)
                    .map_err(|why| err(e.span, why))
            })
            .collect::<Result<Vec<_>, _>>()
    };
    let init_ensures = instantiate(&result, &mut remaining)?;
    let mut step_ensures = instantiate(&next, &mut remaining)?;
    step_ensures.push(binary(
        span,
        BinOp::Le,
        field(span, field(span, result, "report"), "used"),
        expr(span, E::Int(16)),
    ));
    let mut transformed = original.clone();
    transformed.functions[init_index]
        .ensures
        .extend(init_ensures);
    transformed.functions[step_index]
        .ensures
        .extend(step_ensures.clone());

    // No original requires is deleted. This wrapper assumes only the
    // state invariant and independently defined completed-read domain.
    // Its actual call to the original step must discharge every additional
    // mixed or data-only requires as a verification obligation.
    let mut requires = invariant;
    let names = [
        lo.name.clone(),
        hi.name.clone(),
        used.name.clone(),
        kind.name.clone(),
    ];
    requires.extend(pure_line_io::domain(span, &names));
    requires.push(binary(
        span,
        BinOp::Ne,
        var(span, &kind.name),
        expr(span, E::Int(pure_line_io::EMPTY_EOF.into())),
    ));
    let wrapper = ast::Function {
        name: WRAPPER.into(),
        generics: vec![],
        const_generics: vec![],
        params: step.params.clone(),
        ret: step.ret.clone(),
        total: true,
        verified: true,
        effects: vec![],
        requires,
        ensures: step_ensures,
        decreases: None,
        body: vec![Stmt {
            span,
            kind: StmtKind::Return(Some(expr(
                span,
                E::Call(
                    STEP.into(),
                    step.params.iter().map(|p| var(span, &p.name)).collect(),
                ),
            ))),
        }],
        span,
    };
    transformed.functions.push(wrapper);
    let projection = lower(&transformed)?;
    if projection.functions.iter().any(|f| !f.total || !f.verified) {
        return Err(fail(
            "all lowered stream transition functions must be verified and total",
        ));
    }
    let index = |name: &str| {
        projection
            .functions
            .iter()
            .position(|f| f.name == name)
            .ok_or_else(|| fail("missing canonical stream entry"))
    };
    let plan = PureStreamTransition {
        original: original.clone(),
        init: index(INIT)?,
        original_step: index(STEP)?,
        step: index(WRAPPER)?,
        projection,
    };
    plan.entries().map_err(|why| err(span, why))?;
    Ok(plan)
}

pub fn lower_project(units: Vec<RawModuleUnit>) -> Result<PureStreamTransition, Vec<Diagnostic>> {
    let original = resolve_project_modules(units)?;
    transform(&original)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_reconstruction_rejects_modified_wrapper_or_entry_indices() {
        let source = r#"
          struct S {n:u8}
          struct R {lo:u64,hi:u64,used:u64}
          struct T {next:S,report:R,status:u8,stop:bool}
          #[verified] #[total] fn stream_init()->S{return new S{n:0};}
          #[verified] #[total] fn stream_step(s:S,lo:u64,hi:u64,used:u64,kind:u8)->T
            requires{s.n<=10}
          {return new T{next:s,report:new R{lo,hi,used},status:kind,stop:false};}
        "#;
        let plan = lower_project(vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(source).unwrap(),
        }])
        .unwrap();
        assert!(plan.checked_entries().is_ok());
        let mut bad = plan.clone();
        bad.projection.functions[bad.step].requires.pop();
        assert!(bad.checked_entries().is_err());
        let mut bad = plan;
        bad.step = bad.original_step;
        assert!(bad.checked_entries().is_err());
    }
}
