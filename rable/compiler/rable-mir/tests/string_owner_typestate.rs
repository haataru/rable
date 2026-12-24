use rable_mir::byte_buffer::{
    Block, BufferFunction, Exit, Issue, LocalType, Op, Operand, check_multi, lower_source_multi,
};
use rable_mir::ownership::cfg::Location;

const ROUNDTRIP: &str = include_str!("fixtures/byte-buffer/string-roundtrip.rb");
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
        "#[verified] fn main() effects [Alloc] ensures {{true}} {{ let mut v:Vec<u8> = vec_empty::<u8>(); {body} return; }}"
    )
}

#[test]
fn string_conversion_move_and_reverse_share_one_physical_owner() {
    let (f, allowed) = lower(ROUNDTRIP).unwrap();
    assert_eq!(allowed, vec![Some(Operand::U8(65)), Some(Operand::U8(0))]);
    assert_eq!(
        f.locals
            .iter()
            .filter(|ty| **ty == LocalType::Owner)
            .count(),
        1
    );
    let ops: Vec<_> = f.blocks.iter().flat_map(|b| &b.ops).collect();
    for op in [
        Op::IntoText { owner: 0 },
        Op::IntoBytes { owner: 0 },
        Op::Drop { owner: 0 },
    ] {
        assert!(ops.contains(&&op));
    }
    check_multi(&f).unwrap();
}

#[test]
fn source_type_retag_and_old_names_cannot_be_bypassed() {
    rejects(
        &wrap("let s:String=v; string_drop(s);"),
        "owner type mismatch",
    );
    rejects(
        &wrap("let s:String=string_from_verified_utf8(v); let b:Vec<u8> = s; vec_drop(b);"),
        "owner type mismatch",
    );
    rejects(
        &wrap(
            "let s:String=string_from_verified_utf8(v); let t:String=string_from_verified_utf8(s); string_drop(t);",
        ),
        "owner type mismatch",
    );
    rejects(
        &wrap("let b:Vec<u8> = string_into_bytes(v); vec_drop(b);"),
        "owner type mismatch",
    );
    rejects(
        &wrap("let s:String=string_from_verified_utf8(v); vec_drop(v); string_drop(s);"),
        "UseAfterMove",
    );
    rejects(
        &wrap(
            "let s:String=string_from_verified_utf8(v); let b:Vec<u8> = string_into_bytes(s); string_drop(s); vec_drop(b);",
        ),
        "UseAfterMove",
    );
    rejects(
        &wrap(
            "let s:String=string_from_verified_utf8(v); string_drop(s); let b:Vec<u8> = string_into_bytes(s); vec_drop(b);",
        ),
        "ClosedStorage",
    );
}

#[test]
fn string_methods_are_not_raw_vec_methods_even_when_mutable() {
    for statement in [
        "let length:u64=vec_len(&s);",
        "let byte:u8=vec_at(&s,0);",
        "let valid:bool=vec_utf8_valid(&s);",
        "let ok:bool=vec_try_push(&mut s,65);",
        "let ok:bool=vec_try_reserve(&mut s,2);",
        "vec_drop(s);",
    ] {
        rejects(
            &wrap(&format!(
                "let mut s:String=string_from_verified_utf8(v); {statement} string_drop(s);"
            )),
            "owner type mismatch",
        );
    }
    for statement in [
        "let length:u64=string_byte_len(&v);",
        "let byte:u8=string_byte_at(&v,0);",
        "string_drop(v);",
    ] {
        rejects(
            &wrap(&format!("{statement} vec_drop(v);")),
            "owner type mismatch",
        );
    }
    rejects(
        &wrap("let s:String=string_from_verified_utf8(v); let alias:&String = &s; string_drop(s);"),
        "supports only",
    );
    rejects(
        &wrap("let mut s:String=string_from_verified_utf8(v); s=s; string_drop(s);"),
        "owner must be created",
    );
}

#[test]
fn structural_pass_never_substitutes_for_utf8_proof() {
    let s = wrap(
        "let r:bool=vec_try_reserve(&mut v,1); let p:bool=vec_try_push(&mut v,255); let text:String=string_from_verified_utf8(v); string_drop(text);",
    );
    // A real success path contains invalid UTF-8. Stage checks ownership and
    // types only; the proof layer must reject the conversion on that path.
    lower(&s).unwrap();
}

fn direct(ops: Vec<Op>) -> BufferFunction {
    BufferFunction {
        locals: vec![
            LocalType::Owner,
            LocalType::Bool,
            LocalType::U64,
            LocalType::U8,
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
fn wrong_kind(ops: Vec<Op>) {
    assert_eq!(
        check_multi(&direct(ops)).unwrap_err().issue,
        Issue::WrongOwnerKind
    );
}

#[test]
fn direct_ir_retag_is_directional_and_blocks_raw_mutation() {
    wrong_kind(vec![Op::Empty { owner: 0 }, Op::IntoBytes { owner: 0 }]);
    wrong_kind(vec![
        Op::Empty { owner: 0 },
        Op::IntoText { owner: 0 },
        Op::IntoText { owner: 0 },
    ]);
    for op in [
        Op::ReserveTo {
            owner: 0,
            capacity: Operand::U64(1),
            success: 1,
        },
        Op::Push {
            owner: 0,
            byte: Operand::U8(65),
            success: 1,
        },
        Op::Utf8Valid { owner: 0, dest: 1 },
    ] {
        wrong_kind(vec![Op::Empty { owner: 0 }, Op::IntoText { owner: 0 }, op]);
    }
    check_multi(&direct(vec![
        Op::Empty { owner: 0 },
        Op::IntoText { owner: 0 },
        Op::Len { owner: 0, dest: 2 },
        Op::IntoBytes { owner: 0 },
        Op::Push {
            owner: 0,
            byte: Operand::U8(1),
            success: 1,
        },
        Op::Drop { owner: 0 },
    ]))
    .unwrap();
    assert_eq!(
        check_multi(&direct(vec![Op::IntoText { owner: 1 }]))
            .unwrap_err()
            .issue,
        Issue::WrongType
    );
    assert!(check_multi(&direct(vec![Op::IntoText { owner: 0 }])).is_err());
}

#[test]
fn exact_tag_joins_and_cleanup() {
    let mut f = direct(vec![]);
    f.blocks = vec![
        Block {
            ops: vec![Op::Empty { owner: 0 }],
            exit: Exit::Branch {
                condition: Operand::Bool(true),
                then_block: 1,
                else_block: 2,
            },
        },
        Block {
            ops: vec![Op::IntoText { owner: 0 }],
            exit: Exit::Goto(3),
        },
        Block {
            ops: vec![],
            exit: Exit::Goto(3),
        },
        Block {
            ops: vec![Op::Drop { owner: 0 }],
            exit: Exit::Return(None),
        },
    ];
    let d = check_multi(&f).unwrap_err();
    assert_eq!(d.location, Location::Edge { from: 2, to: 3 });
    assert_eq!(d.issue, Issue::DifferentOwnerKinds);
    f.blocks[2].ops.push(Op::IntoText { owner: 0 });
    check_multi(&f).unwrap();
    f.blocks[3].ops.clear();
    assert!(check_multi(&f).is_err());
}
