//! A proof-only bounded LF-framing source profile. The single modeled read
//! prefix is replaced by symbolic scalar parameters, not executable MIR.
//! No ordinary/native entrypoint acquires an effect or intrinsic.
use crate::{Program, RawModuleUnit, Ty, lower};
use rable_syntax::{self as ast, BinOp, Diagnostic, Expr, ExprKind, Span, StmtKind, Type};

pub const CAPACITY: u8 = 16;
pub const MAX_READS: u8 = CAPACITY + 1;
pub const LF: u8 = 0;
pub const PARTIAL_EOF: u8 = 1;
pub const EMPTY_EOF: u8 = 2;
pub const OVERLONG: u8 = 3;
pub const READ_ERROR: u8 = 4;
const INTRINSIC: &str = "io_read_line16";

/// Immutable exact pure continuation graph bound to the recognized source
/// prefix. It is an abstraction for completed observations, not the source
/// main's native body, and does not provide an executable admission token.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PureLineIo {
    projection: Program,
}

impl PureLineIo {
    pub fn projection(&self) -> &Program {
        &self.projection
    }
}

fn error(offset: usize, span: Span, message: impl Into<String>) -> Vec<Diagnostic> {
    let span = Span {
        start: offset.saturating_add(span.start),
        end: offset.saturating_add(span.end),
    };
    vec![Diagnostic {
        span,
        message: message.into(),
    }]
}

fn expr(span: Span, kind: ExprKind) -> Expr {
    Expr { span, kind }
}

fn binary(span: Span, op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
    expr(span, ExprKind::Binary(op, Box::new(lhs), Box::new(rhs)))
}

// Closure-domain deliberately overapproximates initialized content: the proof
// must hold for ANY packed words with these status/length constraints. In
// particular, no unproved assertion about the actual host's bytes is assumed.
pub(crate) fn domain(span: Span, names: &[String; 4]) -> Vec<Expr> {
    let used = || expr(span, ExprKind::Var(names[2].clone()));
    let kind = || expr(span, ExprKind::Var(names[3].clone()));
    let num = |n: u8| expr(span, ExprKind::Int(n.into()));
    let eq = |k| binary(span, BinOp::Eq, kind(), num(k));
    let case = |k, constraint| {
        binary(
            span,
            BinOp::Or,
            binary(span, BinOp::Ne, kind(), num(k)),
            constraint,
        )
    };
    vec![
        binary(span, BinOp::Le, used(), num(CAPACITY)),
        binary(span, BinOp::Le, kind(), num(READ_ERROR)),
        case(PARTIAL_EOF, binary(span, BinOp::Gt, used(), num(0))),
        case(EMPTY_EOF, binary(span, BinOp::Eq, used(), num(0))),
        case(OVERLONG, binary(span, BinOp::Eq, used(), num(CAPACITY))),
        // Keep the five discriminants explicit and exhaustive, even if the
        // representation or numeric bounds above change in a later revision.
        [LF, PARTIAL_EOF, EMPTY_EOF, OVERLONG, READ_ERROR]
            .into_iter()
            .map(eq)
            .reduce(|a, b| binary(span, BinOp::Or, a, b))
            .expect("nonempty status domain"),
    ]
}

// Source main has no parameters. Do not accidentally permit an ensures to
// refer to its newly projected parameter/local names. This narrow profile
// accepts only scalar result expressions in root postconditions.
pub(crate) fn result_contract(
    e: &Expr,
    depth: usize,
    remaining: &mut usize,
    allow_fields: bool,
) -> bool {
    // This walk precedes the ordinary resolver's depth and node checks.
    // Bound it independently so a deeply nested source cannot exhaust the
    // stack during profile recognition.
    if depth > 128 || *remaining == 0 {
        return false;
    }
    *remaining -= 1;
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Result => true,
        ExprKind::Binary(_, a, b) => {
            result_contract(a, depth + 1, remaining, allow_fields)
                && result_contract(b, depth + 1, remaining, allow_fields)
        }
        ExprKind::Unary(_, a) | ExprKind::Cast { operand: a, .. } => {
            result_contract(a, depth + 1, remaining, allow_fields)
        }
        ExprKind::Field(base, _) if allow_fields => {
            result_contract(base, depth + 1, remaining, allow_fields)
        }
        _ => false,
    }
}

fn project_main(f: &mut ast::Function, offset: usize) -> Result<(), Vec<Diagnostic>> {
    let invalid = |message| error(offset, f.span, message);
    let mut contract_nodes = 200_000;
    if f.is_generic()
        || !f.params.is_empty()
        || f.ret != Type::U64
        || !f.verified
        || f.total
        || f.effects != [ast::Effect::Io]
        || !f.requires.is_empty()
        || f.decreases.is_some()
        || f.ensures.is_empty()
        || !f
            .ensures
            .iter()
            .all(|e| result_contract(e, 1, &mut contract_nodes, false))
    {
        return Err(invalid(
            "line stdio requires #[verified] parameterless Io-only main returning u64 with scalar result postconditions; host I/O is not total",
        ));
    }
    project_read_prefix(f, offset)
}

/// Shared exact read binding; callers independently validate the source
/// entry's return type, contract and effects before invoking this step.
pub(crate) fn project_read_prefix(
    f: &mut ast::Function,
    offset: usize,
) -> Result<(), Vec<Diagnostic>> {
    let invalid = |message| error(offset, f.span, message);
    let [a, b, c, d, ..] = f.body.as_slice() else {
        return Err(invalid(
            "line stdio requires three initialized word locals and one modeled read binding",
        ));
    };
    let mut names = Vec::new();
    let mut params = Vec::new();
    for stmt in [a, b, c] {
        let StmtKind::Let {
            name,
            ty: Some(Type::U64),
            mutable: true,
            value,
        } = &stmt.kind
        else {
            return Err(error(
                offset,
                stmt.span,
                "line read destinations must start as mutable u64 locals initialized to zero",
            ));
        };
        if value.kind != ExprKind::Int(0) || names.contains(name) || name == INTRINSIC {
            return Err(error(
                offset,
                stmt.span,
                "line read destination must be distinct and initialized to zero",
            ));
        }
        names.push(name.clone());
        params.push(ast::Param {
            name: name.clone(),
            ty: Type::U64,
            mutable: true,
            span: stmt.span,
        });
    }
    let StmtKind::Let {
        name,
        ty: Some(Type::U8),
        mutable: false,
        value,
    } = &d.kind
    else {
        return Err(error(
            offset,
            d.span,
            "line read kind must be an immutable explicitly typed u8 binding",
        ));
    };
    let ExprKind::Call(callee, args) = &value.kind else {
        return Err(error(
            offset,
            d.span,
            "expected the one modeled io_read_line16 call",
        ));
    };
    if callee != INTRINSIC
        || names.contains(name)
        || name == INTRINSIC
        || args.len() != 3
        || !args.iter().zip(&names).all(|(arg, name)| {
            matches!(&arg.kind, ExprKind::Borrow { mutable: true, expr }
                if expr.kind == ExprKind::Var(name.clone()))
        })
    {
        return Err(error(
            offset,
            d.span,
            "modeled io_read_line16 must receive the three exact initialized locals in lo, hi, used order",
        ));
    }
    names.push(name.clone());
    params.push(ast::Param {
        name: name.clone(),
        ty: Type::U8,
        mutable: false,
        span: d.span,
    });
    let names: [String; 4] = names.try_into().expect("four distinct locals");
    // All four source bindings survive with their original lexical names and
    // mutable modes. Their initial values represent the completed observation.
    // The projected continuation is total independently of host read progress.
    f.requires = domain(d.span, &names);
    f.params = params;
    // Only the recognized prefix is removed. Do not recursively clone an
    // unvalidated continuation before ordinary module resolution.
    drop(f.body.drain(..4));
    f.effects.clear();
    f.total = true;
    Ok(())
}

pub(crate) fn resolve_line_project(
    units: Vec<RawModuleUnit>,
    mut project: impl FnMut(&mut ast::Function, usize) -> Result<(), Vec<Diagnostic>>,
) -> Result<ast::Program, Vec<Diagnostic>> {
    let mut seen = false;
    let resolved = crate::modules::resolve_project_modules_with(units, |path, offset, parts| {
        // A user declaration/import cannot impersonate the modeled intrinsic.
        if parts.functions.iter().any(|f| f.name == INTRINSIC)
            || parts.imports.iter().any(|i| {
                i.alias
                    .as_ref()
                    .or_else(|| i.path.last())
                    .is_some_and(|n| n == INTRINSIC)
            })
            || parts.modules.iter().any(|m| m.name == INTRINSIC)
            || parts.structs.iter().any(|d| d.name == INTRINSIC)
            || parts.enums.iter().any(|d| d.name == INTRINSIC)
            || parts.constants.iter().any(|d| d.name == INTRINSIC)
            || parts
                .traits
                .declarations
                .iter()
                .any(|d| d.name == INTRINSIC)
        {
            return Err(error(
                offset,
                Span::default(),
                "reserved modeled line read name",
            ));
        }
        for f in &mut parts.functions {
            if path.is_empty() && f.name == "main" {
                if seen {
                    return Err(error(offset, f.span, "duplicate line stdio main"));
                }
                project(f, offset)?;
                seen = true;
            } else if !f.effects.is_empty() {
                return Err(error(
                    offset,
                    f.span,
                    "line stdio continuation functions must be pure",
                ));
            }
        }
        Ok(())
    })?;
    if !seen {
        return Err(error(0, Span::default(), "missing root line stdio main"));
    }
    Ok(resolved)
}

pub fn lower_project(units: Vec<RawModuleUnit>) -> Result<PureLineIo, Vec<Diagnostic>> {
    let resolved = resolve_line_project(units, project_main)?;
    let projection = lower(&resolved)?;
    if projection.functions.iter().any(|f| !f.total || !f.verified) {
        return Err(error(
            0,
            Span::default(),
            "line stdio requires every lowered continuation function to be explicitly total and verified",
        ));
    }
    let f = projection
        .functions
        .iter()
        .find(|f| f.name == "main")
        .ok_or_else(|| error(0, Span::default(), "missing projected continuation"))?;
    if !f.total
        || !f.verified
        || f.ret != Ty::U64
        || f.params.len() != 4
        || !f
            .params
            .iter()
            .zip([Ty::U64, Ty::U64, Ty::U64, Ty::U8])
            .all(|(&id, ty)| f.locals.get(id).is_some_and(|l| l.ty == ty))
    {
        return Err(error(
            0,
            Span::default(),
            "invalid projected continuation signature",
        ));
    }
    Ok(PureLineIo { projection })
}
