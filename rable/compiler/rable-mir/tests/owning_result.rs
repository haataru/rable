use rable_mir::byte_buffer::{
    Block, BufferFunction, Exit, Issue, LocalType, Op, Operand, check_multi, lower_source_multi,
};

const SOURCE: &str = include_str!("fixtures/byte-buffer/owning-result.rb");
fn lower(s: &str) -> Result<(BufferFunction, Vec<Option<Operand>>), Vec<rable_syntax::Diagnostic>> {
    lower_source_multi(&rable_syntax::parse(s)?)
}
fn rejects(s: &str, message: &str) {
    let d = lower(s).expect_err(s);
    assert!(
        d[0].message.contains(message),
        "expected {message}, got {:?}",
        d[0]
    );
}
fn wrap(body: &str) -> String {
    format!(
        "#[verified] fn main() effects [Alloc] ensures {{true}} {{ let mut v:Vec<u8>=vec_empty::<u8>(); {body} return; }}"
    )
}
const ARMS: &str = "Result::<String,Vec<u8>>::Ok(t)=>{string_drop(t);},Result::<String,Vec<u8>>::Err(b)=>{vec_drop(b);}";

#[test]
fn same_physical_owner_on_both_conditional_edges_no_wrapper_local() {
    let (f, allowed) = lower(SOURCE).unwrap();
    assert_eq!(allowed, vec![Some(Operand::U8(0)), Some(Operand::U8(1))]);
    assert_eq!(
        f.locals
            .iter()
            .filter(|ty| **ty == LocalType::Owner)
            .count(),
        1
    );
    let Exit::TryIntoText {
        owner,
        ok_block,
        err_block,
    } = f.blocks[0].exit
    else {
        panic!("expected consuming conditional edge")
    };
    assert_eq!(owner, 0);
    assert_ne!(ok_block, err_block);
    assert!(f.blocks[ok_block].ops.contains(&Op::Drop { owner: 0 }));
    assert!(f.blocks[err_block].ops.contains(&Op::Drop { owner: 0 }));
    assert_eq!(
        f.blocks
            .iter()
            .flat_map(|b| &b.ops)
            .filter(|op| matches!(op, Op::Empty { .. }))
            .count(),
        1
    );
    check_multi(&f).unwrap();
}

#[test]
fn adjacent_match_and_direct_match_equivalent_arm_order_independent() {
    let source = wrap(&format!(
        "let r:Result<String,Vec<u8>>=string_try_from_utf8(v); match r {{ {ARMS} }}"
    ));
    let direct = wrap(&format!("match string_try_from_utf8(v) {{ {ARMS} }}"));
    let reversed = wrap(
        "match string_try_from_utf8(v) { Result::<String,Vec<u8>>::Err(b)=>{vec_drop(b);},Result::<String,Vec<u8>>::Ok(t)=>{string_drop(t);} }",
    );
    let (a, _) = lower(&source).unwrap();
    assert_eq!(a, lower(&direct).unwrap().0);
    assert_eq!(a, lower(&reversed).unwrap().0);
}

#[test]
fn cannot_copy_reuse_ignore_or_delay_consuming_match() {
    rejects(
        &wrap("let r:Result<String,Vec<u8>>=string_try_from_utf8(v);"),
        "immediate consuming match",
    );
    rejects(
        &wrap(&format!(
            "let r:Result<String,Vec<u8>>=string_try_from_utf8(v); let probe:bool=true; match r {{ {ARMS} }}"
        )),
        "immediate consuming match",
    );
    rejects(
        &wrap(&format!(
            "let r:Result<String,Vec<u8>>=string_try_from_utf8(v); match v {{ {ARMS} }}"
        )),
        "exact owning Result binding",
    );
    rejects(
        &wrap(&format!(
            "let r:Result<String,Vec<u8>>=string_try_from_utf8(v); match r {{ {ARMS} }} let x:u64=vec_len(&v);"
        )),
        "UseAfterMove",
    );
    rejects(
        &wrap(&format!(
            "let r:Result<String,Vec<u8>>=string_try_from_utf8(v); match r {{ {ARMS} }} vec_drop(r);"
        )),
        "UseAfterMove",
    );
    rejects(
        &wrap(&format!(
            "let mut r:Result<String,Vec<u8>>=string_try_from_utf8(v); match r {{ {ARMS} }}"
        )),
        "immutable Result",
    );
    rejects(
        &wrap(&format!(
            "let r:Result<Vec<u8>,String>=string_try_from_utf8(v); match r {{ {ARMS} }}"
        )),
        "immutable Result",
    );
}

#[test]
fn match_patterns_and_payload_typestate_are_exact() {
    rejects(
        &SOURCE.replace(
            "Result::<String,Vec<u8>>::Err(bytes)",
            "Result::<String,Vec<u8>>::Ok(bytes)",
        ),
        "duplicate owning Result",
    );
    rejects(
        &SOURCE.replace(
            "Result::<String,Vec<u8>>::Err(bytes)",
            "Result::<Vec<u8>,String>::Err(bytes)",
        ),
        "exact Result",
    );
    rejects(&SOURCE.replace("::Ok(text)", "::Ok"), "one payload binder");
    rejects(
        &SOURCE.replace("string_byte_len(&text)", "vec_len(&text)"),
        "owner type mismatch",
    );
    rejects(
        &SOURCE.replace("vec_len(&bytes)", "string_byte_len(&bytes)"),
        "owner type mismatch",
    );
    rejects(
        &SOURCE.replace("string_drop(text);", ""),
        "OutstandingOwners",
    );
    rejects(&SOURCE.replace("vec_drop(bytes);", ""), "OutstandingOwners");
    let invalid =
        "match string_try_from_utf8(v) { Result::<String,Vec<u8>>::Ok(t)=>{string_drop(t);} }";
    rejects(&wrap(invalid), "exhaustive Ok and Err");
    // Match payload bindings are immutable, even when the source owner was mutable.
    rejects(
        &wrap(
            "match string_try_from_utf8(v) { Result::<String,Vec<u8>>::Ok(t)=>{string_drop(t);},Result::<String,Vec<u8>>::Err(b)=>{let ok:bool=vec_try_push(&mut b,1);vec_drop(b);} }",
        ),
        "immutable",
    );
    lower(&wrap("match string_try_from_utf8(v) { Result::<String,Vec<u8>>::Ok(t)=>{string_drop(t);},Result::<String,Vec<u8>>::Err(b)=>{let mut b2:Vec<u8>=b;let ok:bool=vec_try_push(&mut b2,1);vec_drop(b2);} }")).unwrap();
}

fn direct() -> BufferFunction {
    BufferFunction {
        locals: vec![LocalType::Owner, LocalType::Bool],
        params: vec![],
        return_type: None,
        entry: 0,
        blocks: vec![
            Block {
                ops: vec![Op::Empty { owner: 0 }],
                exit: Exit::TryIntoText {
                    owner: 0,
                    ok_block: 1,
                    err_block: 2,
                },
            },
            Block {
                ops: vec![Op::Drop { owner: 0 }],
                exit: Exit::Return(None),
            },
            Block {
                ops: vec![Op::Drop { owner: 0 }],
                exit: Exit::Return(None),
            },
        ],
    }
}
#[test]
fn structural_edges_retag_only_ok_and_reject_invalid_preconditions() {
    let mut f = direct();
    check_multi(&f).unwrap();
    f.blocks[1]
        .ops
        .insert(0, Op::Utf8Valid { owner: 0, dest: 1 });
    assert_eq!(check_multi(&f).unwrap_err().issue, Issue::WrongOwnerKind);
    f.blocks[1].ops.remove(0);
    f.blocks[2]
        .ops
        .insert(0, Op::Utf8Valid { owner: 0, dest: 1 });
    check_multi(&f).unwrap();
    f.blocks[0].exit = Exit::TryIntoText {
        owner: 0,
        ok_block: 1,
        err_block: 1,
    };
    assert_eq!(check_multi(&f).unwrap_err().issue, Issue::AliasedSuccessors);
    f.blocks[0].exit = Exit::TryIntoText {
        owner: 1,
        ok_block: 1,
        err_block: 2,
    };
    assert_eq!(check_multi(&f).unwrap_err().issue, Issue::WrongType);
    f.blocks[0].exit = Exit::TryIntoText {
        owner: 0,
        ok_block: 1,
        err_block: 2,
    };
    f.blocks[0].ops.clear();
    assert!(check_multi(&f).is_err());
    f.blocks[0].ops = vec![Op::Empty { owner: 0 }, Op::IntoText { owner: 0 }];
    assert_eq!(check_multi(&f).unwrap_err().issue, Issue::WrongOwnerKind);
}

#[test]
fn branch_kind_at_join_is_exact_and_same_owner_remains_live() {
    let mut f = direct();
    f.blocks[1] = Block {
        ops: vec![],
        exit: Exit::Goto(3),
    };
    f.blocks[2] = Block {
        ops: vec![],
        exit: Exit::Goto(3),
    };
    f.blocks.push(Block {
        ops: vec![Op::Drop { owner: 0 }],
        exit: Exit::Return(None),
    });
    assert_eq!(
        check_multi(&f).unwrap_err().issue,
        Issue::DifferentOwnerKinds
    );
    f.blocks[1].ops.push(Op::IntoBytes { owner: 0 });
    check_multi(&f).unwrap();
    f.blocks[3].ops.clear();
    assert!(check_multi(&f).is_err());
}

#[test]
fn canonical_loop_profiles_reject_try_into_text() {
    let mut scalar = rable_mir::stream_loop::StreamLoopPlan::canonical(2).unwrap();
    scalar.blocks[2].exit = Exit::TryIntoText {
        owner: 0,
        ok_block: 3,
        err_block: 7,
    };
    assert!(rable_mir::stream_loop::check(&scalar).is_err());
    let mut bulk = rable_mir::bulk_stream_loop::BulkStreamPlan::canonical(2).unwrap();
    bulk.blocks[2].exit = Exit::TryIntoText {
        owner: 0,
        ok_block: 3,
        err_block: 6,
    };
    assert!(rable_mir::bulk_stream_loop::check(&bulk).is_err());
}

#[test]
fn contextual_generic_closer_does_not_change_comparison_or_shift() {
    use rable_syntax::{BinOp, ExprKind, StmtKind};
    let p = rable_syntax::parse("fn f(x:u64)->bool {return x>=0;} fn g(x:u64)->u64 {return x>>1;}")
        .unwrap();
    for (f, op) in p.functions.iter().zip([BinOp::Ge, BinOp::Shr]) {
        assert!(
            matches!(&f.body[0].kind,StmtKind::Return(Some(e)) if matches!(e.kind,ExprKind::Binary(actual,..) if actual==op))
        );
    }
    lower(SOURCE).unwrap();
}
