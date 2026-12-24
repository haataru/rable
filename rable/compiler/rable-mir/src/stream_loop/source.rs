//! Strict AST recognizer for the canonical bounded scalar stream-loop pilot.
use super::{MAX_READS, StreamLoopPlan, check};
use crate::LocalId;
use crate::effect_loop_source::*;
use rable_syntax::{self as ast, BinOp, Diagnostic, Expr, ExprKind, Span, Stmt, StmtKind, Type};
fn postconditions(f: &ast::Function, limit: u64) -> Result<()> {
    use Clause::*;
    use NatTerm::*;
    if f.ensures.len() != 2 {
        return Err(error(
            f.span,
            "stream pilot requires both exact successful-read-count and request-bound postconditions",
        ));
    }
    require(
        exact_clauses(
            &f.ensures,
            &[
                Eq(NatTerm::Result, ReadOkCount),
                Le(ReadRequests, Literal(limit)),
            ],
            &Names::default(),
            None,
            None,
        ),
        f.span,
        "stream pilot postconditions must match exact read count and literal request bound",
    )
}

fn invariants(
    names: &Names,
    clauses: &[Expr],
    owner: LocalId,
    attempts: LocalId,
    limit: u64,
    span: Span,
) -> Result<()> {
    use Clause::*;
    use NatTerm::*;
    if clauses.len() != 7 {
        return Err(error(
            span,
            "stream pilot requires exactly seven complete header invariant clauses",
        ));
    }
    let local = Local(attempts);
    let expected = [
        Le(local, Literal(limit)),
        Eq(local, ReadRequests),
        Eq(local, ReadOkCount),
        Eq(local, OwnerLen(owner)),
        Eq(OwnerCap(owner), Literal(limit)),
        PrefixMatches(owner),
        NoNondata,
    ];
    require(
        exact_clauses(clauses, &expected, names, Some(attempts), Some(owner)),
        span,
        "stream loop invariant must contain exact attempt/read/success counts, initialized length, capacity, prefix equality and no-nondata",
    )
}
fn lower(program: &ast::Program) -> Result<StreamLoopPlan> {
    let span = program
        .functions
        .first()
        .map_or(Span::default(), |f| f.span);
    require(
        program.functions.len() == 1
            && program.structs.is_empty()
            && program.enums.is_empty()
            && program.constants.is_empty(),
        span,
        "stream pilot requires a standalone main only",
    )?;
    let f = &program.functions[0];
    require(
        f.name == "main"
            && f.verified
            && !f.total
            && f.generics.is_empty()
            && f.params.is_empty()
            && f.ret == Type::U64
            && f.decreases.is_none()
            && f.effects.len() == 2
            && f.effects.contains(&ast::Effect::Alloc)
            && f.effects.contains(&ast::Effect::Io),
        span,
        "expected parameterless #[verified] non-total main -> u64 with effects [Alloc, Io]",
    )?;
    for req in &f.requires {
        require(
            req.kind == ExprKind::Bool(true),
            req.span,
            "closed stream preconditions must be absent or literal true",
        )?;
    }
    let [owner_decl, reserve_decl, reserve_if, deny_drop, deny_return] = f.body.as_slice() else {
        return Err(error(
            span,
            "expected owner creation, reserve, one guarded loop and explicit reserve-denial cleanup",
        ));
    };

    // Resolve each role at its binding site before using it. Fixed IDs are
    // the canonical plan layout, not a string-based source comparison.
    let template = StreamLoopPlan::canonical(0).expect("zero bound is valid");
    let ids = template.ids;
    let mut names = Names::default();
    let owner_ty = Type::Named("Vec".into(), vec![Type::U8]);
    let owner_value = names.bind(owner_decl, ids.owner, &owner_ty, true)?;
    require(
        matches!(&owner_value.kind,ExprKind::GenericCall{name,type_args,args}
        if name=="vec_empty"&&type_args==&[Type::U8]&&args.is_empty()),
        owner_value.span,
        "expected vec_empty::<u8>()",
    )?;
    let reserve_value = names.bind(reserve_decl, ids.reserved, &Type::Bool, false)?;
    let reserve_args = call(reserve_value, "vec_try_reserve", 2)?;
    require(
        names.borrow(&reserve_args[0], ids.owner, true),
        reserve_value.span,
        "reserve must exclusively borrow the declared owner",
    )?;
    let limit = number(&reserve_args[1])?;
    require(
        limit <= MAX_READS,
        reserve_args[1].span,
        "stream bound exceeds 64",
    )?;
    postconditions(f, limit)?;

    let (reserved, success_body, deny_else) = if_parts(reserve_if)?;
    require(
        names.var(reserved, ids.reserved) && deny_else.is_empty(),
        reserve_if.span,
        "reserve success branch must test its exact status; denial falls through to cleanup",
    )?;
    let [
        attempt_decl,
        byte_decl,
        loop_stmt,
        length_decl,
        exit_drop,
        exit_return,
    ] = success_body
    else {
        return Err(error(
            reserve_if.span,
            "expected initialized counter/byte, one while loop, length capture, drop and return",
        ));
    };
    let initial = names.bind(attempt_decl, ids.attempts, &Type::U64, true)?;
    require(
        literal(initial, 0),
        initial.span,
        "attempt counter must start at zero",
    )?;
    let initial = names.bind(byte_decl, ids.byte, &Type::U8, true)?;
    require(
        literal(initial, 0),
        initial.span,
        "read destination must start initialized to zero",
    )?;

    let StmtKind::While {
        condition,
        invariants: clauses,
        decreases,
        body,
    } = &loop_stmt.kind
    else {
        return Err(error(
            loop_stmt.span,
            "expected the single invariant-checked while loop",
        ));
    };
    require(
        binary(condition, BinOp::Lt)
            .is_some_and(|(l, r)| names.var(l, ids.attempts) && literal(r, limit)),
        condition.span,
        "stream guard must compare the exact attempts local to reserve bound",
    )?;
    invariants(
        &names,
        clauses,
        ids.owner,
        ids.attempts,
        limit,
        loop_stmt.span,
    )?;
    let variant = decreases
        .as_ref()
        .ok_or_else(|| error(loop_stmt.span, "explicit decreases clause required"))?;
    require(
        binary(variant, BinOp::Sub)
            .is_some_and(|(l, r)| literal(l, limit) && names.var(r, ids.attempts)),
        variant.span,
        "variant must be bound minus attempts",
    )?;

    let [read_decl, increment, good_decl, good_if] = body.as_slice() else {
        return Err(error(
            loop_stmt.span,
            "loop body requires exactly one read, increment, status comparison and status branch",
        ));
    };
    let read = names.bind(read_decl, ids.status, &Type::U8, false)?;
    let args = call(read, "io_read_byte", 1)?;
    require(
        names.borrow(&args[0], ids.byte, true),
        read.span,
        "read must write the initialized mutable byte local",
    )?;
    let StmtKind::Assign { target, value } = &increment.kind else {
        return Err(error(
            increment.span,
            "attempts must increment once after every read",
        ));
    };
    require(
        names.var(target, ids.attempts)
            && binary(value, BinOp::Add)
                .is_some_and(|(l, r)| names.var(l, ids.attempts) && literal(r, 1)),
        increment.span,
        "attempts must increment exactly once after every read",
    )?;
    let good = names.bind(good_decl, ids.good, &Type::Bool, false)?;
    require(
        binary(good, BinOp::Eq).is_some_and(|(l, r)| names.var(l, ids.status) && literal(r, 0)),
        good.span,
        "success must compare exact read status to zero",
    )?;
    let (condition, data, nondata) = if_parts(good_if)?;
    require(
        names.var(condition, ids.good),
        condition.span,
        "status branch must use its exact success flag",
    )?;
    require(
        matches!(
            nondata,
            [Stmt {
                kind: StmtKind::Break,
                ..
            }]
        ),
        good_if.span,
        "EOF/error branch must break without modifying prefix",
    )?;
    let [push_decl, push_if] = data else {
        return Err(error(
            good_if.span,
            "successful read branch must append its exact byte and check push status",
        ));
    };
    let push = names.bind(push_decl, ids.pushed, &Type::Bool, false)?;
    let args = call(push, "vec_try_push", 2)?;
    require(
        names.borrow(&args[0], ids.owner, true) && names.var(&args[1], ids.byte),
        push.span,
        "push must append the exact read byte to the unique owner",
    )?;
    let (condition, pass, fail) = if_parts(push_if)?;
    require(
        names.var(condition, ids.pushed) && pass.is_empty(),
        push_if.span,
        "successful push must fall through to the unique latch",
    )?;
    let [fail_drop, fail_return] = fail else {
        return Err(error(
            push_if.span,
            "explicit false-push cleanup and return required",
        ));
    };
    names.drop_owner(fail_drop, ids.owner)?;
    return_zero(fail_return)?;

    let length = names.bind(length_decl, ids.length, &Type::U64, false)?;
    let args = call(length, "vec_len", 1)?;
    require(
        names.borrow(&args[0], ids.owner, false),
        length.span,
        "exit length must query the live owner",
    )?;
    names.drop_owner(exit_drop, ids.owner)?;
    names.return_local(exit_return, ids.length)?;
    names.drop_owner(deny_drop, ids.owner)?;
    return_zero(deny_return)?;
    let plan = StreamLoopPlan::canonical(limit)
        .map_err(|e| error(span, format!("invalid stream plan: {e:?}")))?;
    check(&plan).map_err(|e| error(span, format!("invalid stream plan: {e:?}")))?;
    Ok(plan)
}

/// Parse through the ordinary standalone parser, then use this separate
/// restricted source lowerer. A successful result is only a typed candidate.
pub fn lower_source(
    program: &ast::Program,
) -> std::result::Result<StreamLoopPlan, Vec<Diagnostic>> {
    lower(program).map_err(|d| vec![d])
}
