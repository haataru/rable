use rable_mir::byte_buffer::{
    Block, BufferFunction, Exit, Issue, LocalType, Op, Operand, check_multi, lower_source_multi,
};

const SOURCE: &str = include_str!("fixtures/byte-buffer/utf8-valid.rb");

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

#[test]
fn utf8_query_is_shared_and_initializes_bool_only() {
    let (f, allowed) = lower(SOURCE).unwrap();
    assert_eq!(allowed, vec![Some(Operand::Bool(true))]);
    assert_eq!(f.locals, vec![LocalType::Owner, LocalType::Bool]);
    assert_eq!(
        f.blocks[0].ops,
        vec![
            Op::Empty { owner: 0 },
            Op::Utf8Valid { owner: 0, dest: 1 },
            Op::Drop { owner: 0 }
        ]
    );
    check_multi(&f).unwrap();
}

#[test]
fn source_query_requires_shared_live_owner_and_exact_bool_result() {
    rejects(
        &SOURCE.replace("vec_utf8_valid(&v)", "vec_utf8_valid(&mut v)"),
        "incorrect mutability",
    );
    rejects(
        &SOURCE.replace("vec_utf8_valid(&v)", "vec_utf8_valid(v)"),
        "direct borrow",
    );
    rejects(
        &SOURCE.replace("let valid: bool", "let valid: u8"),
        "unsupported byte-buffer call",
    );
    rejects(
        &SOURCE.replace("let valid: bool", "let w:Vec<u8> = v; let valid: bool"),
        "UseAfterMove",
    );
    rejects(
        &SOURCE.replace("let valid: bool", "vec_drop(v); let valid: bool"),
        "ClosedStorage",
    );
    rejects(
        &SOURCE.replace("effects [Alloc]", "effects [Alloc, Io]"),
        "declared effects must exactly cover",
    );
}

#[test]
fn malformed_ir_rejects_wrong_types_or_closed_owner() {
    let mut f = BufferFunction {
        locals: vec![LocalType::Owner, LocalType::Bool, LocalType::U64],
        params: vec![],
        return_type: None,
        entry: 0,
        blocks: vec![Block {
            ops: vec![Op::Utf8Valid { owner: 0, dest: 1 }],
            exit: Exit::Return(None),
        }],
    };
    assert!(check_multi(&f).is_err());
    f.blocks[0].ops = vec![
        Op::Empty { owner: 0 },
        Op::Utf8Valid { owner: 0, dest: 2 },
        Op::Drop { owner: 0 },
    ];
    assert_eq!(check_multi(&f).unwrap_err().issue, Issue::WrongType);
    f.blocks[0].ops[1] = Op::Utf8Valid { owner: 2, dest: 1 };
    assert_eq!(check_multi(&f).unwrap_err().issue, Issue::WrongType);
    f.blocks[0].ops[1] = Op::Utf8Valid { owner: 0, dest: 1 };
    check_multi(&f).unwrap();
    f.blocks[0].ops.remove(2);
    assert!(check_multi(&f).is_err());
}
