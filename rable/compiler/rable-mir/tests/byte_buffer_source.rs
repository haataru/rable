use rable_mir::byte_buffer::{Exit, LocalType, Op, Operand, lower_source};

const PROGRAM: &str = include_str!("fixtures/byte-buffer/closed-main.rb");

fn lower(
    s: &str,
) -> Result<
    (rable_mir::byte_buffer::BufferFunction, Vec<Option<Operand>>),
    Vec<rable_syntax::Diagnostic>,
> {
    lower_source(&rable_syntax::parse(s)?)
}

fn rejects(s: &str, message: &str) {
    let diagnostics = lower(s).expect_err(s);
    assert!(
        diagnostics[0].message.contains(message),
        "expected {message}, got {:?}",
        diagnostics[0]
    );
    assert!(diagnostics[0].span.start <= diagnostics[0].span.end);
    assert!(diagnostics[0].span.end <= s.len());
}

#[test]
fn explicit_status_paths_and_return_contract() {
    let (f, returns) = lower(PROGRAM).unwrap();
    assert_eq!(returns, vec![Some(Operand::U8(42)), Some(Operand::U8(0))]);
    assert_eq!(
        f.locals,
        vec![
            LocalType::Owner,
            LocalType::Bool,
            LocalType::Bool,
            LocalType::U64,
            LocalType::U8
        ]
    );
    assert!(matches!(
        f.blocks[0].ops.as_slice(),
        [
            Op::Empty { owner: 0 },
            Op::ReserveTo {
                owner: 0,
                capacity: Operand::U64(16),
                success: 1
            }
        ]
    ));
    assert!(matches!(
        f.blocks[0].exit,
        Exit::Branch {
            condition: Operand::Local(1),
            ..
        }
    ));
    assert!(f.blocks.iter().any(|b| matches!(
        b.ops.as_slice(),
        [
            Op::Len { owner: 0, dest: 3 },
            Op::At {
                owner: 0,
                index: Operand::U64(0),
                dest: 4
            },
            Op::Drop { owner: 0 }
        ]
    )));
    assert!(
        f.blocks
            .iter()
            .any(|b| matches!(b.exit, Exit::Return(Some(Operand::Local(4)))))
    );
    assert!(rable_mir::lower(&rable_syntax::parse(PROGRAM).unwrap()).is_err());
}

#[test]
fn wrong_effects_and_unsupported_declarations() {
    for effect in ["effects [Io]", "effects [Alloc, Io]"] {
        rejects(
            &PROGRAM.replace("effects [Alloc]", effect),
            "declared effects must exactly cover",
        );
    }
    for s in [
        PROGRAM.replace("effects [Alloc]", ""),
        PROGRAM.replace("#[verified]", "#[verified] #[total]"),
        PROGRAM.replace("main()", "main(n: u64)"),
        PROGRAM.replace("main()", "main<T>()"),
    ] {
        rejects(&s, "expected #[verified]");
    }
    rejects(
        &format!("{PROGRAM} fn helper() {{ return; }}"),
        "standalone",
    );
    rejects(
        &PROGRAM.replace("ensures", "requires { false } ensures"),
        "literal true",
    );
}

#[test]
fn exact_normal_return_contract_never_ignored() {
    for clause in [
        "result < 42",
        "result == 256",
        "true",
        "result == 42 || true",
        "result == 42 && result == 0",
    ] {
        rejects(
            &PROGRAM.replace("result == 42 || result == 0", clause),
            if clause == "result == 256" {
                "exact scalar type"
            } else {
                "disjunction"
            },
        );
    }
    rejects(
        &PROGRAM.replace("ensures { result == 42 || result == 0 }", ""),
        "exactly one",
    );
    rejects(
        &PROGRAM.replace(
            "ensures { result == 42 || result == 0 }",
            "ensures { result == 42 } ensures { result == 0 }",
        ),
        "exactly one",
    );
    let (f, allowed) =
        lower("#[verified] fn main() effects [Alloc] ensures { true } { let mut v: Vec<u8> = vec_empty::<u8>(); vec_drop(v); return; }").unwrap();
    assert_eq!(f.return_type, None);
    assert_eq!(allowed, vec![None]);
}

#[test]
fn cleanup_and_owner_errors_point_to_source() {
    rejects(
        include_str!("fixtures/byte-buffer/missing-cleanup.rb"),
        "OutstandingOwners",
    );
    let no_cleanup = PROGRAM.replacen("vec_drop(v);", "", 1);
    let diagnostics = lower(&no_cleanup).unwrap_err();
    assert!(diagnostics[0].message.contains("OutstandingOwners"));
    assert_eq!(
        &no_cleanup[diagnostics[0].span.start..diagnostics[0].span.end],
        "return value;"
    );
    rejects(
        &PROGRAM.replace(
            "vec_drop(v);\n    return 0;",
            "vec_drop(v); vec_drop(v);\n    return 0;",
        ),
        "ClosedStorage",
    );
    rejects(
        &PROGRAM.replace("let mut v: Vec<u8>", "let v: Vec<u8>"),
        "expected let mut",
    );
    rejects(
        &PROGRAM.replace("vec_empty::<u8>()", "vec_empty::<u64>()"),
        "expected let mut",
    );
    rejects(
        &PROGRAM.replace(
            "let reserved:",
            "let mut alias: Vec<u8> = vec_empty::<u8>(); let reserved:",
        ),
        "only one",
    );
    rejects(
        &PROGRAM.replace("let reserved:", "let alias: u64 = v; let reserved:"),
        "wrong scalar type",
    );
}

#[test]
fn strict_arguments_types_and_unrecognized_forms() {
    rejects(
        &PROGRAM.replace("vec_try_reserve(&mut v, 16)", "vec_try_reserve(&v, 16)"),
        "incorrect mutability",
    );
    rejects(
        &PROGRAM.replace("vec_try_push(&mut v, 42)", "vec_try_push(&mut v, 256)"),
        "exact scalar type",
    );
    rejects(
        &PROGRAM.replace("vec_at(&v, 0)", "vec_at(&mut v, 0)"),
        "incorrect mutability",
    );
    rejects(
        &PROGRAM.replace("vec_at(&v, 0)", "vec_at(&v, 0, 1)"),
        "unsupported byte-buffer call",
    );
    rejects(
        &PROGRAM.replace("vec_len(&v)", "len(&v)"),
        "expected a literal",
    );
    rejects(
        &PROGRAM.replace("return value;", "assert(true); return value;"),
        "unsupported statement",
    );
    rejects(
        &PROGRAM.replace("return 0;", "return 0; let x: u8 = 0;"),
        "after unconditional return",
    );
    rejects(&PROGRAM.replace("return 0;", ""), "explicit return");
    rejects(
        &PROGRAM.replace("if reserved", "while reserved invariant { true }"),
        "unsupported statement",
    );
}

#[test]
fn lexical_scope_assignment_and_branch_join() {
    let p = r#"
#[verified] fn main() -> u8 effects [Alloc] ensures { result == 5 } {
    let mut v: Vec<u8> = vec_empty::<u8>();
    let mut x: u8 = 1;
    let flag: bool = vec_try_reserve(&mut v, 1);
    if flag {
        let x: u8 = 2;
        let y: u8 = x;
    } else {
        x = 4;
    }
    x = 5;
    vec_drop(v);
    return x;
}
"#;
    let (f, _) = lower(p).unwrap();
    let ops: Vec<_> = f.blocks.iter().flat_map(|b| &b.ops).collect();
    assert!(ops.contains(&&Op::Assign {
        dest: 4,
        value: Operand::Local(3)
    }));
    assert!(ops.contains(&&Op::Assign {
        dest: 1,
        value: Operand::U8(5)
    }));
    rejects(&p.replace("return x;", "return y;"), "unknown local 'y'");
    rejects(&p.replace("let mut x", "let x"), "immutable binding");
}

#[test]
fn conditional_owner_drop_and_declaration_do_not_escape() {
    rejects(
        &PROGRAM.replace(
            "vec_drop(v);\n    return 0;",
            "if reserved { vec_drop(v); } return 0;",
        ),
        "DifferentScopes",
    );
    let source = r#"
#[verified] fn main() effects [Alloc] ensures { true } {
    if true { let mut v: Vec<u8> = vec_empty::<u8>(); }
    vec_drop(v);
    return;
}
"#;
    rejects(source, "unknown local 'v'");
}

#[test]
fn structurally_well_typed_at_can_still_require_a_failed_proof() {
    let s = include_str!("fixtures/byte-buffer/empty-read.rb");
    // Not a positive verified program. Source lowering only establishes types
    // and owner lifetime, never the missing initialized-prefix bound.
    assert!(lower(s).is_ok());
}
