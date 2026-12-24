use rable_mir::byte_buffer::{
    Block, BufferFunction, Exit, Issue, LocalType, Op, Operand, check_multi, lower_source_multi,
};

const TEXT: &str = include_str!("fixtures/byte-buffer/string-append.rb");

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
        "#[verified] fn main() effects [Alloc] ensures {{true}} {{ let mut a:Vec<u8> = vec_empty::<u8>(); let mut b:Vec<u8> = vec_empty::<u8>(); {body} return; }}"
    )
}

#[test]
fn same_kind_append_has_exact_distinct_owner_ids_and_bool_status() {
    let (f, allowed) = lower(TEXT).unwrap();
    assert_eq!(allowed, vec![Some(Operand::U8(66)), Some(Operand::U8(0))]);
    assert_eq!(
        f.locals
            .iter()
            .filter(|ty| **ty == LocalType::Owner)
            .count(),
        2
    );
    let append = f
        .blocks
        .iter()
        .flat_map(|b| &b.ops)
        .find_map(|op| match op {
            Op::AppendOwner { dst, src, success } => Some((*dst, *src, *success)),
            _ => None,
        })
        .unwrap();
    assert_eq!((append.0, append.1), (0, 1));
    assert_eq!(f.locals[append.2], LocalType::Bool);
    check_multi(&f).unwrap();
    let (f,_)=lower(&wrap("let ok:bool=vec_try_extend(&mut a,&b); let length:u64=vec_len(&b); vec_drop(b); vec_drop(a);")).unwrap();
    assert!(f.blocks[0].ops.contains(&Op::AppendOwner {
        dst: 0,
        src: 1,
        success: 2
    }));
}

#[test]
fn append_rejects_self_alias_even_for_empty_owner() {
    rejects(
        &wrap("let ok:bool=vec_try_extend(&mut a,&a); vec_drop(a); vec_drop(b);"),
        "AliasedOwners",
    );
    rejects(
        &wrap(
            "let mut s:String=string_from_verified_utf8(a); let ok:bool=string_try_append(&mut s,&s); string_drop(s); vec_drop(b);",
        ),
        "AliasedOwners",
    );
    rejects(
        &wrap(
            "let mut moved:Vec<u8> = a; let ok:bool=vec_try_extend(&mut moved,&moved); vec_drop(moved); vec_drop(b);",
        ),
        "AliasedOwners",
    );
}

#[test]
fn source_requires_same_kind_exclusive_destination_shared_source_and_bool_result() {
    rejects(
        &wrap(
            "let s:String=string_from_verified_utf8(b); let ok:bool=vec_try_extend(&mut a,&s); string_drop(s); vec_drop(a);",
        ),
        "owner type mismatch",
    );
    rejects(
        &wrap(
            "let mut s:String=string_from_verified_utf8(a); let ok:bool=string_try_append(&mut s,&b); string_drop(s); vec_drop(b);",
        ),
        "owner type mismatch",
    );
    rejects(
        &wrap("let ok:bool=vec_try_extend(&a,&b); vec_drop(a); vec_drop(b);"),
        "incorrect mutability",
    );
    rejects(
        &wrap("let ok:bool=vec_try_extend(&mut a,&mut b); vec_drop(a); vec_drop(b);"),
        "incorrect mutability",
    );
    rejects(
        &wrap(
            "let dst:Vec<u8> = a; let ok:bool=vec_try_extend(&mut dst,&b); vec_drop(dst); vec_drop(b);",
        ),
        "immutable",
    );
    rejects(
        &wrap("let ok:u64=vec_try_extend(&mut a,&b); vec_drop(a); vec_drop(b);"),
        "unsupported byte-buffer call",
    );
    rejects(
        &wrap("let ok:bool=vec_try_extend(&mut a,&b,0); vec_drop(a); vec_drop(b);"),
        "unsupported byte-buffer call",
    );
}

#[test]
fn append_does_not_consume_either_owner_and_cannot_use_consumed_names() {
    lower(&wrap("let ok:bool=vec_try_extend(&mut a,&b); let again:bool=vec_try_extend(&mut a,&b); vec_drop(a); vec_drop(b);")).unwrap();
    rejects(
        &wrap("vec_drop(b); let ok:bool=vec_try_extend(&mut a,&b); vec_drop(a);"),
        "ClosedStorage",
    );
    rejects(
        &wrap(
            "let moved:Vec<u8> = b; let ok:bool=vec_try_extend(&mut a,&b); vec_drop(moved); vec_drop(a);",
        ),
        "UseAfterMove",
    );
    rejects(
        &wrap(
            "let moved:Vec<u8> = a; let ok:bool=vec_try_extend(&mut a,&b); vec_drop(moved); vec_drop(b);",
        ),
        "UseAfterMove",
    );
    rejects(
        &wrap("let ok:bool=vec_try_extend(&mut a,&b); vec_drop(a);"),
        "OutstandingOwners",
    );
}

fn direct(ops: Vec<Op>) -> BufferFunction {
    BufferFunction {
        locals: vec![
            LocalType::Owner,
            LocalType::Owner,
            LocalType::Bool,
            LocalType::U64,
        ],
        params: vec![],
        return_type: None,
        entry: 0,
        blocks: vec![Block {
            ops,
            exit: Exit::Return(None),
        }],
    }
}
#[test]
fn malformed_ir_rejects_alias_kind_type_and_bad_lifetime() {
    let mut f = direct(vec![
        Op::Empty { owner: 0 },
        Op::Empty { owner: 1 },
        Op::AppendOwner {
            dst: 0,
            src: 1,
            success: 2,
        },
        Op::Drop { owner: 0 },
        Op::Drop { owner: 1 },
    ]);
    check_multi(&f).unwrap();
    f.blocks[0].ops[2] = Op::AppendOwner {
        dst: 0,
        src: 0,
        success: 2,
    };
    assert_eq!(check_multi(&f).unwrap_err().issue, Issue::AliasedOwners);
    f.blocks[0].ops[2] = Op::AppendOwner {
        dst: 0,
        src: 1,
        success: 3,
    };
    assert_eq!(check_multi(&f).unwrap_err().issue, Issue::WrongType);
    f.blocks[0].ops[2] = Op::AppendOwner {
        dst: 0,
        src: 2,
        success: 2,
    };
    assert_eq!(check_multi(&f).unwrap_err().issue, Issue::WrongType);
    f.blocks[0].ops[2] = Op::AppendOwner {
        dst: 0,
        src: 1,
        success: 2,
    };
    f.blocks[0].ops.insert(2, Op::IntoText { owner: 0 });
    assert_eq!(check_multi(&f).unwrap_err().issue, Issue::WrongOwnerKind);
    f.blocks[0].ops.insert(3, Op::IntoText { owner: 1 });
    check_multi(&f).unwrap();
    f.blocks[0].ops.insert(4, Op::Drop { owner: 1 });
    assert!(check_multi(&f).is_err());
}
