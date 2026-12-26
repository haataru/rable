//! Exact typed source boundary for the canonical file validator.
//! No matching on source text: every accepted node, declaration, role, literal
//! and ghost clause is checked before constructing the typed graph.
use super::{
    FileValidatorIds, FileValidatorInvariant, FileValidatorPlan, MAX_PATH_BYTES,
    MAX_VALIDATOR_BYTES, check,
};
use crate::LocalId;
use crate::effect_loop_source::*;
use rable_syntax::{
    self as ast, BinOp, Diagnostic, Expr, ExprKind, Span, Stmt, StmtKind, Type, UnOp,
};
use std::collections::BTreeSet;

pub(crate) mod prefix;

fn bytes_ty() -> Type {
    Type::Named("Vec".into(), vec![Type::U8])
}
fn file_ty() -> Type {
    Type::Named("File".into(), vec![])
}
fn result_args() -> Vec<Type> {
    vec![file_ty(), Type::U8]
}

fn empty(names: &mut Names, stmt: &Stmt, owner: LocalId) -> Result<()> {
    let v = names.bind(stmt, owner, &bytes_ty(), true)?;
    require(
        matches!(&v.kind,ExprKind::GenericCall{name,type_args,args}
        if name=="vec_empty" && type_args==&[Type::U8] && args.is_empty()),
        v.span,
        "expected vec_empty::<u8>()",
    )
}
fn reserve(names: &mut Names, stmt: &Stmt, owner: LocalId, success: LocalId) -> Result<u64> {
    let e = names.bind(stmt, success, &Type::Bool, false)?;
    let args = call(e, "vec_try_reserve", 2)?;
    require(
        names.borrow(&args[0], owner, true),
        e.span,
        "reserve must exclusively borrow exact owner",
    )?;
    number(&args[1])
}
fn push(names: &mut Names, stmt: &Stmt, path: LocalId, success: LocalId) -> Result<u8> {
    let e = names.bind(stmt, success, &Type::Bool, false)?;
    let args = call(e, "vec_try_push", 2)?;
    require(
        names.borrow(&args[0], path, true),
        e.span,
        "push must exclusively borrow exact path owner",
    )?;
    u8::try_from(number(&args[1])?)
        .map_err(|_| error(args[1].span, "path byte must be a u8 literal"))
}
fn ret(stmt: &Stmt, value: u8) -> Result<()> {
    require(
        matches!(&stmt.kind,StmtKind::Return(Some(e)) if literal(e,u64::from(value))),
        stmt.span,
        "return must be the exact validator exit literal",
    )
}
fn branch<'a>(
    names: &Names,
    stmt: &'a Stmt,
    condition: LocalId,
) -> Result<(&'a [Stmt], &'a [Stmt])> {
    let (e, yes, no) = if_parts(stmt)?;
    require(
        names.var(e, condition),
        e.span,
        "branch must test its exact typed status local",
    )?;
    Ok((yes, no))
}
fn path_guard(
    names: &Names,
    stmt: &Stmt,
    condition: LocalId,
    path: LocalId,
    denied: u8,
    failure_return: fn(&Stmt, u8) -> Result<()>,
) -> Result<()> {
    let (yes, no) = branch(names, stmt, condition)?;
    let [drop, returned] = no else {
        return Err(error(stmt.span, "path failure must drop path and return"));
    };
    require(
        yes.is_empty(),
        stmt.span,
        "successful path guard must not perform additional operations",
    )?;
    names.drop_owner(drop, path)?;
    failure_return(returned, denied)
}
fn empty_else<'a>(names: &Names, stmt: &'a Stmt, condition: LocalId) -> Result<&'a [Stmt]> {
    let (yes, no) = branch(names, stmt, condition)?;
    require(no.is_empty(), stmt.span, "expected empty else branch")?;
    Ok(yes)
}
fn query(names: &mut Names, stmt: &Stmt, dest: LocalId, owner: LocalId, name: &str) -> Result<()> {
    let e = names.bind(stmt, dest, &Type::Bool, false)?;
    require(
        names.unary_query(e, name, owner),
        e.span,
        "query must borrow exact owner",
    )
}
fn eq_number(names: &Names, e: &Expr, local: LocalId, n: u64) -> bool {
    binary(e, BinOp::Eq).is_some_and(|(l, r)| names.var(l, local) && literal(r, n))
}
fn eq_decl(names: &mut Names, stmt: &Stmt, dest: LocalId, local: LocalId, n: u64) -> Result<()> {
    let e = names.bind(stmt, dest, &Type::Bool, false)?;
    require(
        eq_number(names, e, local, n),
        e.span,
        "comparison must use exact typed local and literal",
    )
}
fn number_init(names: &mut Names, stmt: &Stmt, dest: LocalId, ty: &Type, n: u64) -> Result<()> {
    let e = names.bind(stmt, dest, ty, true)?;
    require(literal(e, n), e.span, "incorrect initialized numeric local")
}
fn bool_init(names: &mut Names, stmt: &Stmt, dest: LocalId, value: bool) -> Result<()> {
    let e = names.bind(stmt, dest, &Type::Bool, true)?;
    require(
        e.kind == ExprKind::Bool(value),
        e.span,
        "incorrect initialized boolean local",
    )
}
fn assignment<'a>(names: &Names, stmt: &'a Stmt, dest: LocalId) -> Result<&'a Expr> {
    let StmtKind::Assign { target, value } = &stmt.kind else {
        return Err(error(stmt.span, "expected exact assignment"));
    };
    require(
        names.var(target, dest),
        target.span,
        "assignment must target exact local",
    )?;
    Ok(value)
}
fn assign_number(names: &Names, stmt: &Stmt, dest: LocalId, n: u64) -> Result<()> {
    let value = assignment(names, stmt, dest)?;
    require(
        literal(value, n),
        value.span,
        "incorrect assigned numeric literal",
    )
}
fn set_complete(names: &Names, stmt: &Stmt, dest: LocalId) -> Result<()> {
    let value = assignment(names, stmt, dest)?;
    require(
        value.kind == ExprKind::Bool(true),
        value.span,
        "EOF must set completion true",
    )
}

fn close(names: &mut Names, stmt: &Stmt, dest: LocalId, file: LocalId) -> Result<()> {
    let e = names.bind(stmt, dest, &Type::Bool, false)?;
    let args = call(e, "file_close", 1)?;
    require(
        names.var(&args[0], file),
        e.span,
        "close must consume exact live File",
    )
}
fn close_branch(
    names: &Names,
    stmt: &Stmt,
    status: LocalId,
    primary: Option<LocalId>,
) -> Result<()> {
    let [returned] = empty_else(names, stmt, status)? else {
        return Err(error(
            stmt.span,
            "close success must return exactly the primary outcome",
        ));
    };
    if let Some(id) = primary {
        names.return_local(returned, id)
    } else {
        ret(returned, 5)
    }
}
fn match_arms(arms: &[ast::MatchArm], span: Span) -> Result<(&ast::MatchArm, &ast::MatchArm)> {
    require(
        arms.len() == 2,
        span,
        "file open requires exactly Ok and Err arms",
    )?;
    let mut ok = None;
    let mut err = None;
    for arm in arms {
        require(
            arm.enum_name == "Result" && arm.type_args == result_args() && arm.bindings.len() == 1,
            arm.span,
            "expected exact Result<File,u8> with one payload binder",
        )?;
        let slot = match arm.variant.as_str() {
            "Ok" => &mut ok,
            "Err" => &mut err,
            _ => return Err(error(arm.span, "expected File Result Ok or Err variant")),
        };
        require(
            slot.replace(arm).is_none(),
            arm.span,
            "duplicate File Result arm",
        )?;
    }
    match (ok, err) {
        (Some(ok), Some(err)) => Ok((ok, err)),
        _ => Err(error(span, "missing File Result variant")),
    }
}

fn postconditions(f: &ast::Function) -> Result<()> {
    let exact_result = |e: &Expr| {
        binary(e, BinOp::Eq).is_some_and(|(l, r)| {
            l.kind == ExprKind::Result && nullary(r, "proof_file_validator_exit")
        })
    };
    let closed = |e: &Expr| nullary(e, "proof_file_all_resources_closed");
    require(
        f.ensures.len() == 2
            && f.ensures.iter().filter(|e| exact_result(e)).count() == 1
            && f.ensures.iter().filter(|e| closed(e)).count() == 1,
        f.span,
        "validator requires exact exit relation and all-resources-closed postconditions",
    )
}
fn relation(
    e: &Expr,
    op: BinOp,
    l: impl FnOnce(&Expr) -> bool,
    r: impl FnOnce(&Expr) -> bool,
) -> bool {
    binary(e, op).is_some_and(|(left, right)| l(left) && r(right))
}
fn negated(e: &Expr, test: impl FnOnce(&Expr) -> bool) -> bool {
    matches!(&e.kind,ExprKind::Unary(UnOp::Not,arg) if test(arg))
}
fn invariant_matches(e: &Expr, names: &Names, want: FileValidatorInvariant) -> bool {
    use FileValidatorInvariant::*;
    match want {
        TotalBound { total, limit } => {
            relation(e, BinOp::Le, |x| names.var(x, total), |x| literal(x, limit))
        }
        TotalLen { total, owner } => relation(
            e,
            BinOp::Eq,
            |x| names.var(x, total),
            |x| names.unary_query(x, "proof_len", owner),
        ),
        CapExact { owner, capacity } => relation(
            e,
            BinOp::Eq,
            |x| names.unary_query(x, "proof_cap", owner),
            |x| literal(x, capacity),
        ),
        ReadByteCount { file, total } => relation(
            e,
            BinOp::Eq,
            |x| names.unary_query(x, "proof_file_read_bytes", file),
            |x| names.var(x, total),
        ),
        RequestsWithinTotal { file, total } => relation(
            e,
            BinOp::Le,
            |x| names.unary_query(x, "proof_file_read_attempts", file),
            |x| names.var(x, total),
        ),
        PrefixMatches { file, owner } => {
            call(e, "proof_file_matches_main_prefix", 2).is_ok_and(|args| {
                names.borrow(&args[0], file, false) && names.borrow(&args[1], owner, false)
            })
        }
        FileLiveReadonly { file } => names.unary_query(e, "proof_file_live_readonly", file),
        NoNondata { file } => negated(e, |x| names.unary_query(x, "proof_file_read_ended", file)),
        LenZero { owner } => relation(
            e,
            BinOp::Eq,
            |x| names.unary_query(x, "proof_len", owner),
            |x| literal(x, 0),
        ),
        FlagFalse { local } => negated(e, |x| names.var(x, local)),
        Primary { local, value } => eq_number(names, e, local, u64::from(value)),
    }
}
fn invariants(
    names: &Names,
    clauses: &[Expr],
    expected: &[FileValidatorInvariant],
    span: Span,
) -> Result<()> {
    require(
        clauses.len() == expected.len(),
        span,
        "validator requires all twelve exact loop invariants",
    )?;
    let mut seen = BTreeSet::new();
    for e in clauses {
        let clause = expected
            .iter()
            .copied()
            .find(|&want| invariant_matches(e, names, want))
            .ok_or_else(|| error(e.span, "unsupported or incorrect file invariant"))?;
        require(seen.insert(clause), e.span, "duplicate file invariant")?;
    }
    require(seen.len() == expected.len(), span, "missing file invariant")
}

fn read_ops(
    names: &mut Names,
    stmt: &Stmt,
    dest: LocalId,
    file: LocalId,
    owner: LocalId,
    requested: Option<LocalId>,
    actual: LocalId,
) -> Result<()> {
    let e = names.bind(stmt, dest, &Type::U8, false)?;
    let args = call(e, "file_read_into", 4)?;
    require(
        names.borrow(&args[0], file, true)
            && names.borrow(&args[1], owner, true)
            && requested.map_or_else(
                || literal(&args[2], 1),
                |request| names.var(&args[2], request),
            )
            && names.borrow(&args[3], actual, true),
        e.span,
        "read requires exact exclusive File, owner, request and mutable actual-count roles",
    )
}

fn eof_branch(
    names: &mut Names,
    decl: &Stmt,
    if_stmt: &Stmt,
    dest: LocalId,
    status: LocalId,
    complete: LocalId,
) -> Result<()> {
    eq_decl(names, decl, dest, status, 1)?;
    let [set] = empty_else(names, if_stmt, dest)? else {
        return Err(error(if_stmt.span, "EOF branch must only mark completion"));
    };
    set_complete(names, set, complete)
}

fn loop_body(names: &mut Names, stmt: &Stmt, plan: &FileValidatorPlan) -> Result<()> {
    let ids = &plan.ids;
    let limit = plan.limit;
    let StmtKind::While {
        condition,
        invariants: clauses,
        decreases,
        body,
    } = &stmt.kind
    else {
        return Err(error(
            stmt.span,
            "expected sole invariant-checked file while loop",
        ));
    };
    require(
        relation(
            condition,
            BinOp::Lt,
            |l| names.var(l, ids.total),
            |r| literal(r, limit),
        ),
        condition.span,
        "guard must compare exact total to main reserve bound",
    )?;
    invariants(names, clauses, &plan.invariants, stmt.span)?;
    let remaining = |e: &Expr, names: &Names| {
        relation(
            e,
            BinOp::Sub,
            |l| literal(l, limit),
            |r| names.var(r, ids.total),
        )
    };
    require(
        decreases.as_ref().is_some_and(|d| remaining(d, names)),
        stmt.span,
        "variant must be bound minus total",
    )?;
    let [requested, read, got_data, if_data] = body.as_slice() else {
        return Err(error(
            stmt.span,
            "loop body requires exact remaining request, read, status check and branch",
        ));
    };
    let value = names.bind(requested, ids.requested, &Type::U64, false)?;
    require(
        remaining(value, names),
        value.span,
        "request must be exactly bound minus total",
    )?;
    read_ops(
        names,
        read,
        ids.status,
        ids.file,
        ids.main,
        Some(ids.requested),
        ids.actual,
    )?;
    eq_decl(names, got_data, ids.got_data, ids.status, 0)?;
    let (data, nondata) = branch(names, if_data, ids.got_data)?;
    let [add] = data else {
        return Err(error(
            if_data.span,
            "Data branch must only add actual count",
        ));
    };
    let value = assignment(names, add, ids.total)?;
    require(
        relation(
            value,
            BinOp::Add,
            |l| names.var(l, ids.total),
            |r| names.var(r, ids.actual),
        ),
        value.span,
        "total must increase by exact returned count",
    )?;
    let [eof, test, stop] = nondata else {
        return Err(error(
            if_data.span,
            "nondata branch must check EOF and break",
        ));
    };
    eof_branch(names, eof, test, ids.main_eof, ids.status, ids.complete)?;
    require(
        matches!(stop.kind, StmtKind::Break),
        stop.span,
        "EOF/error must break without another read",
    )
}
fn probe_branch(
    names: &mut Names,
    full_decl: &Stmt,
    full_if: &Stmt,
    plan: &FileValidatorPlan,
) -> Result<()> {
    let ids = &plan.ids;
    eq_decl(names, full_decl, ids.full, ids.total, plan.limit)?;
    let [read, data, test] = empty_else(names, full_if, ids.full)? else {
        return Err(error(
            full_if.span,
            "full prefix requires exactly one positive probe",
        ));
    };
    read_ops(
        names,
        read,
        ids.probe_status,
        ids.file,
        ids.probe,
        None,
        ids.actual,
    )?;
    eq_decl(names, data, ids.probe_data, ids.probe_status, 0)?;
    let (positive, nondata) = branch(names, test, ids.probe_data)?;
    let [assign] = positive else {
        return Err(error(test.span, "positive probe must classify oversize"));
    };
    assign_number(names, assign, ids.primary, 4)?;
    let [eof, test] = nondata else {
        return Err(error(test.span, "probe nondata must check EOF"));
    };
    eof_branch(
        names,
        eof,
        test,
        ids.probe_eof,
        ids.probe_status,
        ids.complete,
    )
}
fn classify(names: &mut Names, stmt: &Stmt, ids: &FileValidatorIds) -> Result<()> {
    let [query_stmt, test] = empty_else(names, stmt, ids.complete)? else {
        return Err(error(
            stmt.span,
            "completion must classify entire main prefix",
        ));
    };
    query(names, query_stmt, ids.valid, ids.main, "vec_utf8_valid")?;
    let (yes, no) = branch(names, test, ids.valid)?;
    let ([valid], [invalid]) = (yes, no) else {
        return Err(error(
            test.span,
            "UTF-8 branches must assign exact primary codes",
        ));
    };
    assign_number(names, valid, ids.primary, 0)?;
    assign_number(names, invalid, ids.primary, 1)
}
fn probe_acquisition<'a>(
    names: &mut Names,
    stmt: &'a Stmt,
    plan: &FileValidatorPlan,
) -> Result<&'a Stmt> {
    let ids = &plan.ids;
    let [
        primary,
        complete,
        total,
        actual,
        loop_stmt,
        full,
        probe,
        classify_stmt,
    ] = empty_else(names, stmt, ids.probe_reserved)?
    else {
        return Err(error(
            stmt.span,
            "probe reserve success requires exact initialized loop, probe and classification",
        ));
    };
    assign_number(names, primary, ids.primary, 2)?;
    bool_init(names, complete, ids.complete, false)?;
    number_init(names, total, ids.total, &Type::U64, 0)?;
    number_init(names, actual, ids.actual, &Type::U64, 0)?;
    loop_body(names, loop_stmt, plan)?;
    probe_branch(names, full, probe, plan)?;
    Ok(classify_stmt)
}

fn probe_success(names: &mut Names, stmt: &Stmt, plan: &FileValidatorPlan) -> Result<()> {
    let classifier = probe_acquisition(names, stmt, plan)?;
    classify(names, classifier, &plan.ids)
}

fn main_success(names: &mut Names, stmt: &Stmt, plan: &FileValidatorPlan) -> Result<()> {
    let ids = &plan.ids;
    let [
        probe,
        probe_reserve,
        primary,
        success,
        close_stmt,
        drop_probe,
        drop_main,
        close_if,
        error_return,
    ] = empty_else(names, stmt, ids.main_reserved)?
    else {
        return Err(error(
            stmt.span,
            "main reserve success requires probe reserve, classification and exact cleanup",
        ));
    };
    empty(names, probe, ids.probe)?;
    require(
        reserve(names, probe_reserve, ids.probe, ids.probe_reserved)? == 1,
        probe_reserve.span,
        "probe capacity must be exactly one",
    )?;
    number_init(names, primary, ids.primary, &Type::U8, 5)?;
    probe_success(names, success, plan)?;
    close(names, close_stmt, ids.closed, ids.file)?;
    names.drop_owner(drop_probe, ids.probe)?;
    names.drop_owner(drop_main, ids.main)?;
    close_branch(names, close_if, ids.closed, Some(ids.primary))?;
    ret(error_return, 7)
}

/// Shared strict acquisition matcher. The caller must separately check the
/// complete program declaration, typed return form, success/denial cleanup,
/// and its classifier or snapshot finisher before returning any staged plan.
struct AcquisitionHead<'a> {
    names: Names,
    plan: FileValidatorPlan,
    success: &'a Stmt,
    denied_close: &'a Stmt,
    denied_drop: &'a Stmt,
    denied_if: &'a Stmt,
    error_return: &'a Stmt,
    err: &'a ast::MatchArm,
}

fn acquisition_head<'a>(
    f: &'a ast::Function,
    failure_return: fn(&Stmt, u8) -> Result<()>,
) -> Result<AcquisitionHead<'a>> {
    let span = f.span;
    let [path_decl, path_reserve, path_check, rest @ ..] = f.body.as_slice() else {
        return Err(error(span, "expected path creation and reserve guard"));
    };
    let mut names = Names::default();
    // Fixed role IDs only; the count is obtained from the checked source
    // reserve literal before any per-byte allocation of typed roles.
    let ids0 = FileValidatorIds::canonical(0);
    empty(&mut names, path_decl, ids0.path)?;
    let path_len = reserve(&mut names, path_reserve, ids0.path, ids0.path_reserved)?;
    require(
        path_len <= MAX_PATH_BYTES as u64,
        path_reserve.span,
        "literal path construction exceeds 32 bytes",
    )?;
    let ids = FileValidatorIds::canonical(path_len as usize);
    path_guard(
        &names,
        path_check,
        ids.path_reserved,
        ids.path,
        5,
        failure_return,
    )?;
    // Exactly one guarded push per reserved literal byte. No hidden path
    // manufacture, dropped guard, unchecked copy, unexamined extra statement.
    require(
        rest.len() == 2 * path_len as usize + 4,
        span,
        "path requires exactly one checked push per literal byte, validation and match",
    )?;
    let (build, finish) = rest.split_at(2 * path_len as usize);
    let mut path = Vec::with_capacity(path_len as usize);
    for (pair, &success) in build.as_chunks::<2>().0.iter().zip(&ids.path_pushes) {
        let byte = push(&mut names, &pair[0], ids.path, success)?;
        path.push(byte);
        path_guard(&names, &pair[1], success, ids.path, 5, failure_return)?;
    }
    let [path_valid, valid_check, opened, match_stmt] = finish else {
        unreachable!("checked exact length")
    };
    query(
        &mut names,
        path_valid,
        ids.path_ok,
        ids.path,
        "file_path_valid",
    )?;
    path_guard(
        &names,
        valid_check,
        ids.path_ok,
        ids.path,
        6,
        failure_return,
    )?;
    let StmtKind::Let {
        name,
        ty: Some(ty),
        mutable: false,
        value,
    } = &opened.kind
    else {
        return Err(error(
            opened.span,
            "expected immutable Result<File,u8> open wrapper",
        ));
    };
    require(
        *ty == Type::Named("Result".into(), result_args()),
        opened.span,
        "open wrapper requires exact Result<File,u8>",
    )?;
    names.reserve_consumed(name, opened.span)?;
    let args = call(value, "file_open_readonly", 1)?;
    require(
        names.borrow(&args[0], ids.path, false),
        value.span,
        "open must borrow the validated path",
    )?;
    let StmtKind::Match { scrutinee, arms } = &match_stmt.kind else {
        return Err(error(
            match_stmt.span,
            "open wrapper requires immediate exhaustive match",
        ));
    };
    require(
        matches!(&scrutinee.kind,ExprKind::Var(v) if v==name),
        scrutinee.span,
        "match must consume exact open wrapper",
    )?;
    let (ok, err) = match_arms(arms, match_stmt.span)?;
    let [
        drop_path,
        reader,
        main,
        main_reserve,
        success,
        denied_close,
        denied_drop,
        denied_if,
        error_return,
    ] = ok.body.as_slice()
    else {
        return Err(error(
            ok.span,
            "Ok arm requires exact path drop, File move, main reserve and cleanup routes",
        ));
    };
    names.drop_owner(drop_path, ids.path)?;
    // Register the arm's immutable File binder and enforce a consuming
    // move into the sole mutable role. Name equality matters here because
    // the two lexical aliases share the same physical File local.
    let binder = &ok.bindings[0];
    names.bind_role(binder, ids.file, ok.span)?;
    let value = names.bind(reader, ids.file, &file_ty(), true)?;
    require(
        matches!(&value.kind,ExprKind::Var(v) if v==binder),
        value.span,
        "reader must move the exact Ok File payload",
    )?;
    names.consume_role(binder, ids.file, reader.span)?;
    empty(&mut names, main, ids.main)?;
    let limit = reserve(&mut names, main_reserve, ids.main, ids.main_reserved)?;
    require(
        limit <= MAX_VALIDATOR_BYTES,
        main_reserve.span,
        "main reserve exceeds 4096 bytes",
    )?;
    // Private intermediate acquisition skeleton. Its caller must still check
    // every remaining AST operation, condition, literal, reference and clause
    // before returning either staged graph.
    let plan = FileValidatorPlan::canonical(&path, limit)
        .map_err(|e| error(span, format!("invalid validator bound: {e:?}")))?;
    Ok(AcquisitionHead {
        names,
        plan,
        success,
        denied_close,
        denied_drop,
        denied_if,
        error_return,
        err,
    })
}

fn lower(program: &ast::Program) -> Result<FileValidatorPlan> {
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
        "file validator requires a standalone main only",
    )?;
    let f = &program.functions[0];
    require(
        f.name == "main"
            && f.verified
            && !f.total
            && !f.is_generic()
            && f.params.is_empty()
            && f.ret == Type::U8
            && f.decreases.is_none()
            && f.effects.len() == 2
            && f.effects.contains(&ast::Effect::Alloc)
            && f.effects.contains(&ast::Effect::Io),
        span,
        "expected parameterless verified non-total main -> u8 effects [Alloc, Io]",
    )?;
    for req in &f.requires {
        require(
            req.kind == ExprKind::Bool(true),
            req.span,
            "closed validator requires absent or literal true preconditions",
        )?;
    }
    postconditions(f)?;
    let AcquisitionHead {
        mut names,
        plan,
        success,
        denied_close,
        denied_drop,
        denied_if,
        error_return,
        err,
    } = acquisition_head(f, ret)?;
    let ids = &plan.ids;
    main_success(&mut names, success, &plan)?;
    // The main-denial branch never created probe, but still consumes File.
    // Same physical capability appears on mutually exclusive close paths.
    close(&mut names, denied_close, ids.denied_closed, ids.file)?;
    names.drop_owner(denied_drop, ids.main)?;
    close_branch(&names, denied_if, ids.denied_closed, None)?;
    ret(error_return, 7)?;
    names.bind_role(&err.bindings[0], ids.error, err.span)?;
    let [drop_path, returned] = err.body.as_slice() else {
        return Err(error(
            err.span,
            "Err arm must drop path, not close a nonexistent File, and return 3",
        ));
    };
    names.drop_owner(drop_path, ids.path)?;
    ret(returned, 3)?;
    check(&plan).map_err(|e| error(span, format!("file validator structural check: {e:?}")))?;
    Ok(plan)
}

/// Only the canonical closed file-validator AST is admitted to this staged
/// typed plan. Its symbolic proof, independent execution model and native
/// lowering use separate APIs and may still reject this candidate.
pub fn lower_source(
    program: &ast::Program,
) -> std::result::Result<FileValidatorPlan, Vec<Diagnostic>> {
    lower(program).map_err(|d| vec![d])
}
