use rable_mir::byte_buffer::{
    Block, BufferFunction, Exit, Issue, LocalType, Op, Operand, check, lower_source,
};
use rable_mir::ownership::cfg::Location;

const ECHO: &str = include_str!("fixtures/stdio/echo-byte.rb");

fn parse_lower(
    s: &str,
) -> Result<(BufferFunction, Vec<Option<Operand>>), Vec<rable_syntax::Diagnostic>> {
    lower_source(&rable_syntax::parse(s)?)
}
fn rejects(s: &str, message: &str) {
    let d = parse_lower(s).expect_err(s);
    assert!(
        d[0].message.contains(message),
        "expected {message}, got {:?}",
        d[0]
    );
}

#[test]
fn echo_source_has_precise_read_eq_write_and_contract() {
    let (f, returns) = parse_lower(ECHO).unwrap();
    assert_eq!(
        returns,
        vec![
            Some(Operand::U8(0)),
            Some(Operand::U8(1)),
            Some(Operand::U8(2))
        ]
    );
    assert_eq!(
        f.locals,
        vec![
            LocalType::U8,
            LocalType::U8,
            LocalType::Bool,
            LocalType::Bool
        ]
    );
    assert_eq!(
        f.blocks[0].ops,
        vec![
            Op::Assign {
                dest: 0,
                value: Operand::U8(0)
            },
            Op::ReadStdinByte { byte: 0, status: 1 },
            Op::Eq {
                dest: 2,
                left: Operand::Local(1),
                right: Operand::U8(0)
            }
        ]
    );
    assert!(
        f.blocks
            .iter()
            .any(|b| b.ops.contains(&Op::WriteStdoutByte {
                byte: Operand::Local(0),
                success: 3
            }))
    );
    assert!(rable_mir::lower(&rable_syntax::parse(ECHO).unwrap()).is_err());
}

#[test]
fn effect_set_exact_on_both_profiles_including_combination() {
    rejects(
        &ECHO.replace("effects [Io]", "effects [Alloc]"),
        "declared effects must exactly cover",
    );
    rejects(
        &ECHO.replace("effects [Io]", "effects [Io, Alloc]"),
        "declared effects must exactly cover",
    );
    rejects(
        "#[verified] fn main() effects [Io] ensures {true} { return; }",
        "declared effects must exactly cover",
    );
    let combined = ECHO.replace("effects [Io]", "effects [Io, Alloc]").replace(
        "let mut byte:",
        "let mut v: Vec<u8> = vec_empty::<u8>(); vec_drop(v); let mut byte:",
    );
    parse_lower(&combined).unwrap();
    rejects(
        &combined.replace("effects [Io, Alloc]", "effects [Io]"),
        "declared effects must exactly cover",
    );
    rejects(
        &ECHO.replace("#[verified]", "#[verified] #[total]"),
        "non-total",
    );
}

#[test]
fn source_read_requires_mutable_byte_target_and_distinct_status() {
    rejects(
        &ECHO.replace("let mut byte", "let byte"),
        "mutable u8 local",
    );
    rejects(
        &ECHO.replace("io_read_byte(&mut byte)", "io_read_byte(&byte)"),
        "&mut of a direct byte local",
    );
    rejects(
        &ECHO.replace("let mut byte: u8", "let mut byte: u64"),
        "mutable u8 local",
    );
    rejects(
        &ECHO.replace("io_read_byte(&mut byte)", "io_read_byte(&mut byte, 0)"),
        "unsupported byte-buffer call",
    );
    rejects(
        include_str!("fixtures/stdio/aliased-read.rb"),
        "AliasedReadOutputs",
    );
    rejects(
        &ECHO.replace("io_write_byte(byte)", "io_write_byte(status, byte)"),
        "unsupported byte-buffer call",
    );
    rejects(
        &ECHO.replace("io_write_byte(byte)", "io_write_byte(256)"),
        "exact scalar type",
    );
}

#[test]
fn scalar_equality_uses_exact_inferred_type() {
    parse_lower(&ECHO.replace("status == 0", "0 == status")).unwrap();
    rejects(
        &ECHO.replace("status == 0", "status == false"),
        "exact scalar type",
    );
    rejects(
        &ECHO.replace("status == 0", "status == 256"),
        "exact scalar type",
    );
    rejects(
        &ECHO.replace("status == 0", "0 == 0"),
        "typed local or bool operand",
    );
    rejects(
        &ECHO.replace("status == 0", "status != 0"),
        "expected a literal",
    );
}

#[test]
fn source_limits_io_sites_and_rejects_unmodeled_effects() {
    rejects(
        &ECHO.replace(
            "let good:",
            "let another: u8 = io_read_byte(&mut byte); let good:",
        ),
        "IoOperationCount",
    );
    rejects(
        &ECHO.replace(
            "if sent {",
            "let second: bool = io_write_byte(byte); if sent {",
        ),
        "IoOperationCount",
    );
    rejects(
        &ECHO.replace("if good", "while good invariant { true }"),
        "unsupported statement",
    );
}

fn ir(ops: Vec<Op>, exit: Exit) -> BufferFunction {
    BufferFunction {
        locals: vec![
            LocalType::U8,
            LocalType::U8,
            LocalType::Bool,
            LocalType::U64,
        ],
        params: vec![],
        return_type: None,
        entry: 0,
        blocks: vec![Block { ops, exit }],
    }
}
fn issue(f: &BufferFunction, index: usize, expected: Issue) {
    let d = check(f).unwrap_err();
    assert_eq!(d.location, Location::Event { block: 0, index });
    assert_eq!(d.issue, expected);
}

#[test]
fn malformed_ir_read_outputs_and_equalities_fail_closed() {
    let r = Exit::Return(None);
    let read = Op::ReadStdinByte { byte: 0, status: 1 };
    let mut f = ir(vec![read.clone()], r.clone());
    issue(&f, 0, Issue::UninitializedScalar);
    f.blocks[0].ops = vec![Op::ReadStdinByte { byte: 0, status: 0 }];
    issue(&f, 0, Issue::AliasedReadOutputs);
    f.blocks[0].ops = vec![Op::ReadStdinByte { byte: 0, status: 2 }];
    issue(&f, 0, Issue::WrongType);
    f.blocks[0].ops = vec![Op::Eq {
        dest: 2,
        left: Operand::U8(0),
        right: Operand::U64(0),
    }];
    issue(&f, 0, Issue::WrongType);
    f.blocks[0].ops = vec![Op::Eq {
        dest: 2,
        left: Operand::Local(0),
        right: Operand::U8(0),
    }];
    issue(&f, 0, Issue::UninitializedScalar);
    f.blocks[0].ops = vec![Op::WriteStdoutByte {
        byte: Operand::Local(0),
        success: 2,
    }];
    issue(&f, 0, Issue::UninitializedScalar);
    f.blocks[0].ops = vec![
        Op::Assign {
            dest: 0,
            value: Operand::U8(0),
        },
        read,
    ];
    f.blocks[0].ops.push(Op::Eq {
        dest: 2,
        left: Operand::Local(1),
        right: Operand::U8(0),
    });
    f.blocks[0].ops.push(Op::WriteStdoutByte {
        byte: Operand::Local(0),
        success: 2,
    });
    check(&f).unwrap();
}

#[test]
fn direct_ir_cannot_repeat_stream_operation_in_a_cycle() {
    let f = ir(
        vec![
            Op::Assign {
                dest: 0,
                value: Operand::U8(0),
            },
            Op::ReadStdinByte { byte: 0, status: 1 },
        ],
        Exit::Goto(0),
    );
    let err = check(&f).unwrap_err();
    assert_eq!(err.location, Location::Setup);
    assert_eq!(err.issue, Issue::IoCycle);
}

#[test]
fn raw_ir_write_only_is_valid_but_duplicate_sites_reject() {
    let write = Op::WriteStdoutByte {
        byte: Operand::U8(255),
        success: 2,
    };
    let mut f = ir(vec![write.clone()], Exit::Return(None));
    check(&f).unwrap();
    f.blocks[0].ops.push(write);
    issue(&f, 1, Issue::IoOperationCount);
}
