use rable_logic::{OwnedSequenceProofError, SequenceGrowthOutcome, verify_owned_sequence};
use rable_mir::Ty;
use rable_mir::owned_sequence::{
    self as ir, Block, Exit, LocalDecl, LocalKind, Op, Operand, SequenceProgram, Value,
};

fn item_type() -> Ty {
    Ty::Record {
        name: "Entry".into(),
        fields: vec![
            ("signed".into(), Ty::I16),
            ("bytes".into(), Ty::Array(Box::new(Ty::U8), 2)),
        ],
    }
}

fn item(n: i16, a: u8, b: u8) -> Value {
    Value::Record {
        name: "Entry".into(),
        fields: vec![
            Value::I16(n),
            Value::Array(vec![Value::U8(a), Value::U8(b)]),
        ],
    }
}

fn x() -> Value {
    item(i16::MIN, 0, 1)
}
fn y() -> Value {
    item(9, 2, 3)
}
fn z() -> Value {
    item(i16::MAX, 4, 5)
}
fn w() -> Value {
    item(-1, 255, 254)
}
fn fallback() -> Value {
    item(0, 0, 0)
}
fn forbidden() -> Value {
    item(99, 99, 99)
}

fn literal(shape: usize, value: Value) -> Operand {
    Operand::Literal { shape, value }
}
fn n(value: u64) -> Operand {
    literal(1, Value::U64(value))
}
fn element(value: Value) -> Operand {
    literal(0, value)
}
fn local(id: usize) -> Operand {
    Operand::Local(id)
}
fn decl(kind: LocalKind, mutable: bool) -> LocalDecl {
    LocalDecl { kind, mutable }
}
fn block(ops: Vec<Op>, exit: Exit) -> Block {
    Block { ops, exit }
}
fn ret(value: Value) -> Exit {
    Exit::Return(Some(element(value)))
}
fn pop(dest: usize, some: usize, none: usize) -> Exit {
    Exit::TryPop {
        owner: 0,
        dest,
        some_block: some,
        none_block: none,
    }
}
fn replace(index: u64, value: Value, dest: usize, some: usize, none: usize) -> Exit {
    Exit::TryReplace {
        owner: 0,
        index: n(index),
        value: element(value),
        dest,
        some_block: some,
        none_block: none,
    }
}
fn push(value: Operand) -> Op {
    Op::Push {
        owner: 0,
        value,
        success: 1,
    }
}
fn at(index: u64, dest: usize) -> Op {
    Op::At {
        owner: 0,
        index: n(index),
        dest,
    }
}
fn drop_owner() -> Op {
    Op::Drop { owner: 0 }
}

fn sequence(return_local: usize) -> SequenceProgram {
    // All operations use the same nominal value type. The reserved empty
    // and denied empty paths both take None. The full success path tests
    // replacement without growth, last-element order, and reuse of a slot
    // freed by pop. Every supposedly unreachable opposite branch has a
    // structurally valid cleanup and a forbidden return.
    let mut locals = vec![
        decl(LocalKind::Owner(ir::OwnerType::vector(0)), true),
        decl(LocalKind::Value(2), true),
    ];
    locals.resize(16, decl(LocalKind::Value(0), false));
    SequenceProgram {
        shapes: vec![item_type(), Ty::U64, Ty::Bool],
        locals,
        entry: 0,
        result: Some(0),
        blocks: vec![
            block(
                vec![
                    Op::Empty { owner: 0 },
                    Op::ReserveTo {
                        owner: 0,
                        target: n(3),
                        success: 1,
                    },
                ],
                Exit::Branch {
                    condition: local(1),
                    then_block: 1,
                    else_block: 11,
                },
            ),
            block(vec![], pop(4, 10, 2)),
            block(vec![], replace(0, w(), 5, 10, 3)),
            block(
                vec![push(element(x())), push(element(y())), push(element(z()))],
                replace(1, w(), 6, 4, 10),
            ),
            block(vec![], pop(7, 5, 10)),
            block(vec![], pop(8, 6, 10)),
            block(vec![push(local(6))], replace(2, z(), 9, 10, 7)),
            block(vec![], replace(u64::MAX, x(), 10, 10, 8)),
            block(vec![at(1, 11)], pop(12, 9, 10)),
            block(
                vec![at(0, 13), drop_owner()],
                Exit::Return(Some(local(return_local))),
            ),
            block(vec![drop_owner()], ret(forbidden())),
            block(vec![], pop(14, 10, 12)),
            block(vec![], replace(0, w(), 15, 10, 13)),
            block(vec![drop_owner()], ret(fallback())),
        ],
    }
}

#[test]
fn exact_old_payload_last_element_order_and_reused_slot() {
    for (local, expected) in [
        (6, y()),
        (7, z()),
        (8, w()),
        (11, y()),
        (12, y()),
        (13, x()),
    ] {
        let p = sequence(local);
        let allowed = [Some(expected.clone()), Some(fallback())];
        let proof = verify_owned_sequence(&p, &allowed).unwrap();
        assert_eq!(proof.program(), &p);
        assert_eq!(proof.normal_paths(), 2);
        for observation in proof.observations() {
            assert_eq!(observation.growth.len(), 1);
            let value = match observation.growth[0].outcome {
                SequenceGrowthOutcome::Available => expected.clone(),
                SequenceGrowthOutcome::Denied => fallback(),
            };
            assert_eq!(observation.return_value, Some(value));
        }
    }
}

#[test]
fn wrong_claim_about_old_or_replaced_value_is_refuted() {
    assert!(matches!(
        verify_owned_sequence(&sequence(6), &[Some(w()), Some(fallback())]),
        Err(OwnedSequenceProofError::UnexpectedReturn { actual: Some(value), .. }) if value == y()
    ));
    assert!(matches!(
        verify_owned_sequence(&sequence(8), &[Some(y()), Some(fallback())]),
        Err(OwnedSequenceProofError::UnexpectedReturn { actual: Some(value), .. }) if value == w()
    ));
}

#[test]
fn none_does_not_initialize_payload_even_when_spare_capacity_exists() {
    let mut p = sequence(6);
    // This operand is the Some payload from an index-in-spare replace.
    // The following branch is the raw None successor: reject even though
    // the owner and capacity are otherwise valid.
    p.blocks[7].ops.push(push(local(9)));
    assert!(matches!(
        verify_owned_sequence(&p, &[Some(y()), Some(fallback())]),
        Err(OwnedSequenceProofError::Structural(_))
    ));
    let mut p = sequence(6);
    p.blocks[9].ops.insert(0, at(1, 2));
    assert!(matches!(
        verify_owned_sequence(&p, &[Some(y()), Some(fallback())]),
        Err(OwnedSequenceProofError::OutOfBounds {
            index: 1,
            initialized: 1,
            ..
        })
    ));
}

#[test]
fn zero_leaf_value_some_is_not_empty_none() {
    // Zero stored leaves still count as whole typed elements. The Some
    // edge must execute for a pushed empty array; a fabricated None would
    // return the wrong boolean.
    let p = SequenceProgram {
        shapes: vec![Ty::Array(Box::new(Ty::U8), 0), Ty::U64, Ty::Bool],
        locals: vec![
            decl(LocalKind::Owner(ir::OwnerType::vector(0)), true),
            decl(LocalKind::Value(2), true),
            decl(LocalKind::Value(0), false),
        ],
        entry: 0,
        result: Some(2),
        blocks: vec![
            block(
                vec![
                    Op::Empty { owner: 0 },
                    Op::ReserveTo {
                        owner: 0,
                        target: n(1),
                        success: 1,
                    },
                ],
                Exit::Branch {
                    condition: local(1),
                    then_block: 1,
                    else_block: 2,
                },
            ),
            block(vec![push(element(Value::Array(vec![])))], pop(2, 3, 4)),
            block(
                vec![drop_owner()],
                Exit::Return(Some(literal(2, Value::Bool(true)))),
            ),
            block(
                vec![drop_owner()],
                Exit::Return(Some(literal(2, Value::Bool(true)))),
            ),
            block(
                vec![drop_owner()],
                Exit::Return(Some(literal(2, Value::Bool(false)))),
            ),
        ],
    };
    ir::check(&p).unwrap();
    let proof = verify_owned_sequence(&p, &[Some(Value::Bool(true))]).unwrap();
    assert_eq!(proof.normal_paths(), 2);
    assert_eq!(proof.bounds().shapes[0].cost, 1);
    assert_eq!(proof.observed_returns(), &[Some(Value::Bool(true))]);
}
