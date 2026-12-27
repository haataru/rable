//! Exact typed AST recognition for the staged fixed-file prefix acquisition.
//! Reuse the legacy validator's checked acquisition roles, not its UTF-8
//! result or proof. No source text matching, proof or executable admission.
use super::*;
use crate::file_prefix::{
    FIXED_PATH, FilePrefixIds, FilePrefixPlan, MAX_PREFIX_BYTES, check as check_prefix,
};

fn prefix_ty() -> Type {
    Type::Named("FilePrefix".into(), vec![])
}

fn prefix_args() -> Vec<Type> {
    vec![prefix_ty(), Type::U8]
}

fn result_payload<'a>(stmt: &'a Stmt, variant: &str) -> Result<&'a Expr> {
    let StmtKind::Return(Some(value)) = &stmt.kind else {
        return Err(error(stmt.span, "expected exact prefix Result return"));
    };
    let ExprKind::EnumConstruct {
        name,
        type_args,
        variant: actual,
        args,
    } = &value.kind
    else {
        return Err(error(value.span, "expected explicit Result<FilePrefix,u8>"));
    };
    require(
        name == "Result" && type_args == &prefix_args() && actual == variant && args.len() == 1,
        value.span,
        "return must construct exact prefix Result variant with one payload",
    )?;
    Ok(&args[0])
}

fn ret_failure(stmt: &Stmt, code: u8) -> Result<()> {
    let payload = result_payload(stmt, "Err")?;
    require(
        literal(payload, u64::from(code)),
        payload.span,
        "prefix failure must return the exact error code",
    )
}

fn ret_local(names: &Names, stmt: &Stmt, variant: &str, role: LocalId) -> Result<()> {
    let payload = result_payload(stmt, variant)?;
    require(
        names.var(payload, role),
        payload.span,
        "prefix Result payload must use the exact typed local",
    )
}

fn declare_snapshot(names: &mut Names, stmt: &Stmt, copy_role: LocalId) -> Result<()> {
    // The source is one owned Copy record; the staged graph flattens it
    // into the three u64 CopyPrefixIds. Bind the entire source record to
    // the first lane's unique role. No field mutation or other use of
    // this role is accepted by the exact source matcher.
    let value = names.bind(stmt, copy_role, &prefix_ty(), true)?;
    let ExprKind::Record {
        name,
        type_args,
        fields,
    } = &value.kind
    else {
        return Err(error(value.span, "expected zero-initialized FilePrefix"));
    };
    require(
        name == "FilePrefix"
            && type_args.is_empty()
            && fields.len() == 3
            && fields
                .iter()
                .zip(["lo", "hi", "used"])
                .all(|((field, value), expected)| field == expected && literal(value, 0)),
        value.span,
        "snapshot must have precisely zero lo, hi and used fields in order",
    )
}

fn snapshot_finisher(names: &mut Names, stmt: &Stmt, plan: &FilePrefixPlan) -> Result<()> {
    let [snapshot, primary] = empty_else(names, stmt, plan.ids.complete)? else {
        return Err(error(
            stmt.span,
            "EOF completion must take exactly one snapshot and mark success",
        ));
    };
    let value = assignment(names, snapshot, plan.copy.lo)?;
    let args = call(value, "file_prefix_snapshot", 1)?;
    require(
        names.borrow(&args[0], plan.ids.main, false),
        value.span,
        "snapshot must share-borrow the exact initialized main owner",
    )?;
    assign_number(names, primary, plan.ids.primary, 0)
}

fn success(
    names: &mut Names,
    stmt: &Stmt,
    acquisition: &FileValidatorPlan,
    plan: &FilePrefixPlan,
) -> Result<()> {
    let i = &plan.ids;
    let [
        probe,
        probe_reserve,
        primary,
        snapshot,
        acquired,
        close_stmt,
        drop_probe,
        drop_main,
        close_if,
        error_return,
    ] = empty_else(names, stmt, i.main_reserved)?
    else {
        return Err(error(
            stmt.span,
            "main reserve success requires exact probe, snapshot, acquisition and cleanup",
        ));
    };
    empty(names, probe, i.probe)?;
    require(
        reserve(names, probe_reserve, i.probe, i.probe_reserved)? == 1,
        probe_reserve.span,
        "prefix probe capacity must be exactly one",
    )?;
    number_init(names, primary, i.primary, &Type::U8, 5)?;
    declare_snapshot(names, snapshot, plan.copy.lo)?;
    let finisher = probe_acquisition(names, acquired, acquisition)?;
    snapshot_finisher(names, finisher, plan)?;

    // The success result cannot escape before the consuming close and the
    // two explicit owner drops. The only post-close operations are this
    // status branch and the exact typed Result return.
    close(names, close_stmt, i.closed, i.file)?;
    names.drop_owner(drop_probe, i.probe)?;
    names.drop_owner(drop_main, i.main)?;
    let [ready, ready_if] = empty_else(names, close_if, i.closed)? else {
        return Err(error(
            close_if.span,
            "only a successful close may test prefix readiness",
        ));
    };
    eq_decl(names, ready, i.ready, i.primary, 0)?;
    let (ok, err) = branch(names, ready_if, i.ready)?;
    let ([ok], [err]) = (ok, err) else {
        return Err(error(
            ready_if.span,
            "ready/failed branches must each return without other operations",
        ));
    };
    ret_local(names, ok, "Ok", plan.copy.lo)?;
    ret_local(names, err, "Err", i.primary)?;
    ret_failure(error_return, 7)
}

fn verify_shape(program: &ast::Program) -> Result<&ast::Function> {
    let span = program
        .functions
        .first()
        .map_or(Span::default(), |f| f.span);
    require(
        program.functions.len() == 1
            && program.structs.len() == 1
            && program.enums.is_empty()
            && program.constants.is_empty()
            && program.scalar_only_generic_functions.is_empty()
            && program.trait_metadata == Default::default(),
        span,
        "prefix acquisition requires precisely one record and one closed function",
    )?;
    let record = &program.structs[0];
    require(
        record.name == "FilePrefix"
            && record.generics.is_empty()
            && record.const_generics.is_empty()
            && record.fields.len() == 3
            && record
                .fields
                .iter()
                .zip(["lo", "hi", "used"])
                .all(|(field, name)| field.name == name && field.ty == Type::U64 && !field.mutable),
        record.span,
        "expected the exact ordinary FilePrefix {lo:u64,hi:u64,used:u64} record",
    )?;
    let f = &program.functions[0];
    require(
        f.name == "acquire_prefix"
            && f.verified
            && !f.total
            && !f.is_generic()
            && f.params.is_empty()
            && f.ret == Type::Named("Result".into(), prefix_args())
            && f.decreases.is_none()
            && f.effects.len() == 2
            && f.effects.contains(&ast::Effect::Alloc)
            && f.effects.contains(&ast::Effect::Io),
        span,
        "expected parameterless verified non-total acquire_prefix -> Result<FilePrefix,u8> effects [Alloc, Io]",
    )?;
    for req in &f.requires {
        require(
            req.kind == ExprKind::Bool(true),
            req.span,
            "closed prefix acquisition requires absent or literal true preconditions",
        )?;
    }
    let outcome = |e: &Expr| {
        call(e, "proof_file_prefix_outcome", 1).is_ok_and(|args| args[0].kind == ExprKind::Result)
    };
    let closed = |e: &Expr| nullary(e, "proof_file_all_resources_closed");
    require(
        f.ensures.len() == 2
            && f.ensures.iter().filter(|e| outcome(e)).count() == 1
            && f.ensures.iter().filter(|e| closed(e)).count() == 1,
        f.span,
        "prefix acquisition requires exact outcome and all-resources-closed clauses",
    )?;
    Ok(f)
}

fn lower(program: &ast::Program) -> Result<FilePrefixPlan> {
    let f = verify_shape(program)?;
    let AcquisitionHead {
        mut names,
        plan: acquisition,
        success: acquired,
        denied_close,
        denied_drop,
        denied_if,
        error_return,
        err,
    } = acquisition_head(f, ret_failure)?;

    // Literal path and capacity were extracted from the checked source
    // construction and matched reserve statement, never caller parameters.
    require(
        acquisition.path == FIXED_PATH,
        f.span,
        "prefix acquisition uses only the exact fixed literal input.txt",
    )?;
    require(
        acquisition.limit <= MAX_PREFIX_BYTES,
        f.span,
        "prefix acquisition capacity must be at most sixteen bytes",
    )?;
    let p = FilePrefixPlan::canonical(acquisition.limit)
        .map_err(|why| error(f.span, format!("invalid prefix plan: {why:?}")))?;
    require(
        p.ids == FilePrefixIds::from(acquisition.ids.clone()),
        f.span,
        "prefix acquisition roles do not match the shared typed graph",
    )?;
    success(&mut names, acquired, &acquisition, &p)?;

    // The main reserve-denial edge has no probe/snapshot creation. It
    // still consumes the File on either close result and drops main.
    close(&mut names, denied_close, p.ids.denied_closed, p.ids.file)?;
    names.drop_owner(denied_drop, p.ids.main)?;
    let [returned] = empty_else(&names, denied_if, p.ids.denied_closed)? else {
        return Err(error(
            denied_if.span,
            "denied main reserve must check close before allocation failure",
        ));
    };
    ret_failure(returned, 5)?;
    ret_failure(error_return, 7)?;

    names.bind_role(&err.bindings[0], p.ids.error, err.span)?;
    let [drop_path, returned] = err.body.as_slice() else {
        return Err(error(
            err.span,
            "open denial must drop path and return without other operations",
        ));
    };
    names.drop_owner(drop_path, p.ids.path)?;
    ret_failure(returned, 3)?;

    check_prefix(&p).map_err(|why| error(f.span, format!("prefix structural check: {why:?}")))?;
    Ok(p)
}

/// Match the parsed closed source against the staged typed prefix plan.
/// This does not check the new semantic proof obligations or enable any
/// ordinary verification, code generation, host or public CLI entry point.
pub fn lower_file_prefix_source(
    program: &ast::Program,
) -> std::result::Result<FilePrefixPlan, Vec<Diagnostic>> {
    lower(program).map_err(|d| vec![d])
}
