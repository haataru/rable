//! Strict typed AST recognizer for the bounded bulk-input profile.
use super::{BulkStreamPlan, MAX_BULK_BYTES, check};
use crate::LocalId;
use crate::effect_loop_source::*;
use rable_syntax::{self as ast, BinOp, Diagnostic, Expr, ExprKind, Span, Stmt, StmtKind, Type};

fn postconditions(f: &ast::Function, limit: u64) -> Result<()> {
    use Clause::*;
    use NatTerm::*;
    require(
        exact_clauses(
            &f.ensures,
            &[
                Eq(NatTerm::Result, ReadByteCount),
                Le(ReadRequests, Literal(limit)),
            ],
            &Names::default(),
            None,
            None,
        ),
        f.span,
        "bulk postconditions must match successful byte count and literal request bound",
    )
}

fn invariants(
    names: &Names,
    clauses: &[Expr],
    owner: LocalId,
    total: LocalId,
    limit: u64,
    span: Span,
) -> Result<()> {
    use Clause::*;
    use NatTerm::*;
    let n = Local(total);
    let expected = [
        Le(n, Literal(limit)),
        Eq(n, ReadByteCount),
        Le(ReadRequests, n),
        Eq(n, OwnerLen(owner)),
        Eq(OwnerCap(owner), Literal(limit)),
        PrefixMatches(owner),
        NoNondata,
    ];
    require(
        exact_clauses(clauses, &expected, names, Some(total), Some(owner)),
        span,
        "bulk loop requires exactly the bound, byte count, requests-within-total, length, capacity, prefix equality and no-nondata invariants",
    )
}

fn lower(program: &ast::Program) -> Result<BulkStreamPlan> {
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
        "bulk stream pilot requires a standalone main only",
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
            "expected owner creation, reserve, one guarded bulk loop and reserve-denial cleanup",
        ));
    };
    let ids = BulkStreamPlan::canonical(0).expect("zero bound valid").ids;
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
    let args = call(reserve_value, "vec_try_reserve", 2)?;
    require(
        names.borrow(&args[0], ids.owner, true),
        reserve_value.span,
        "reserve must exclusively borrow the declared owner",
    )?;
    let limit = number(&args[1])?;
    require(
        limit <= MAX_BULK_BYTES,
        args[1].span,
        "bulk stream bound exceeds 4096",
    )?;
    postconditions(f, limit)?;
    let (reserved, success_body, deny_else) = if_parts(reserve_if)?;
    require(
        names.var(reserved, ids.reserved) && deny_else.is_empty(),
        reserve_if.span,
        "reserve success branch must test its exact status; denial falls through to cleanup",
    )?;
    let [
        total_decl,
        actual_decl,
        loop_stmt,
        length_decl,
        exit_drop,
        exit_return,
    ] = success_body
    else {
        return Err(error(
            reserve_if.span,
            "expected initialized total/actual, one while loop, length capture, drop and return",
        ));
    };
    let initial = names.bind(total_decl, ids.total, &Type::U64, true)?;
    require(
        literal(initial, 0),
        initial.span,
        "bulk total must start at zero",
    )?;
    let initial = names.bind(actual_decl, ids.actual, &Type::U64, true)?;
    require(
        literal(initial, 0),
        initial.span,
        "actual count destination must start initialized to zero",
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
            "expected the single invariant-checked bulk while loop",
        ));
    };
    require(
        binary(condition, BinOp::Lt)
            .is_some_and(|(l, r)| names.var(l, ids.total) && literal(r, limit)),
        condition.span,
        "bulk guard must compare exact total local to the reserve bound",
    )?;
    invariants(&names, clauses, ids.owner, ids.total, limit, loop_stmt.span)?;
    let variant = decreases
        .as_ref()
        .ok_or_else(|| error(loop_stmt.span, "explicit decreases clause required"))?;
    require(
        binary(variant, BinOp::Sub)
            .is_some_and(|(l, r)| literal(l, limit) && names.var(r, ids.total)),
        variant.span,
        "variant must be bound minus total",
    )?;

    let [request_decl, read_decl, good_decl, good_if] = body.as_slice() else {
        return Err(error(
            loop_stmt.span,
            "bulk body requires exact remaining request, one read, status comparison and branch",
        ));
    };
    let request = names.bind(request_decl, ids.requested, &Type::U64, false)?;
    require(
        binary(request, BinOp::Sub)
            .is_some_and(|(l, r)| literal(l, limit) && names.var(r, ids.total)),
        request.span,
        "request must be exactly bound minus total",
    )?;
    let read = names.bind(read_decl, ids.status, &Type::U8, false)?;
    let args = call(read, "io_read_into", 3)?;
    require(
        names.borrow(&args[0], ids.owner, true)
            && names.var(&args[1], ids.requested)
            && names.borrow(&args[2], ids.actual, true),
        read.span,
        "bulk read requires exclusive owner, exact request, and initialized mutable u64 actual destination",
    )?;
    let good = names.bind(good_decl, ids.good, &Type::Bool, false)?;
    require(
        binary(good, BinOp::Eq).is_some_and(|(l, r)| names.var(l, ids.status) && literal(r, 0)),
        good.span,
        "success must compare exact bulk status to zero",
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
        "EOF/error branch must break without modifying prefix or total",
    )?;
    let [add] = data else {
        return Err(error(
            good_if.span,
            "successful bulk branch must only add exact returned actual count to total",
        ));
    };
    let StmtKind::Assign { target, value } = &add.kind else {
        return Err(error(
            add.span,
            "successful bulk response must update total",
        ));
    };
    require(
        names.var(target, ids.total)
            && binary(value, BinOp::Add)
                .is_some_and(|(l, r)| names.var(l, ids.total) && names.var(r, ids.actual)),
        add.span,
        "successful bulk response must add the exact actual count to total",
    )?;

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
    let plan = BulkStreamPlan::canonical(limit)
        .map_err(|e| error(span, format!("invalid bulk stream plan: {e:?}")))?;
    check(&plan).map_err(|e| error(span, format!("invalid bulk stream plan: {e:?}")))?;
    Ok(plan)
}

pub fn lower_source(
    program: &ast::Program,
) -> std::result::Result<BulkStreamPlan, Vec<Diagnostic>> {
    lower(program).map_err(|d| vec![d])
}
