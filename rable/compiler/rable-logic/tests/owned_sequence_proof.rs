use rable_logic::{
    OwnedSequenceProofError, SequenceGrowthDecision, SequenceGrowthOutcome,
    SequenceNormalObservation, SequenceSite, VerifiedOwnedSequence, verify_owned_sequence,
};
use rable_mir::Ty;
use rable_mir::owned_sequence::{
    self as ir, Block, Exit, LocalDecl, LocalKind, Op, Operand, SequenceProgram, Value,
};
use rable_semantics::owned_sequence_reference::{Completion, Event, Incomplete, Report, run};
use rable_semantics::resource_reference::ReserveResponse as R;

// Enumerate the independent interpreter's demand tree, not the proof's
// leaf schedules. A missing response opens both edges; a no-op reserve
// consumes none. In this small fixture every branch must finish within
// the independent bound. Resource exhaustion is never a successful leaf.
fn reference_leaves(program: &SequenceProgram) -> Vec<Report> {
    let mut pending = vec![vec![]];
    let mut leaves = Vec::new();
    while let Some(schedule) = pending.pop() {
        let report = run(program, &schedule, 100_000).expect("typed comparison graph");
        match report.completion {
            Completion::Incomplete(Incomplete::MissingReserveResponse) => {
                assert_eq!(report.reserves_consumed, schedule.len());
                assert!(schedule.len() < 8, "fixture response tree bound");
                for decision in [R::Available, R::Denied] {
                    let mut next = schedule.clone();
                    next.push(decision);
                    pending.push(next);
                }
            }
            Completion::Returned(_) => {
                assert_eq!(report.reserves_consumed, schedule.len());
                assert!(report.live.is_empty());
                leaves.push(report);
            }
            ref other => panic!("incomplete or faulty reference leaf: {other:?}"),
        }
    }
    leaves
}

fn reference_observation(program: &SequenceProgram, report: &Report) -> SequenceNormalObservation {
    let Completion::Returned(ref returned) = report.completion else {
        panic!("expected complete normal leaf")
    };
    let Event::Return(ref typed) = report.steps.last().unwrap().event else {
        panic!("missing typed return event")
    };
    assert_eq!(typed.as_ref().map(|value| value.shape), program.result);
    assert_eq!(typed.as_ref().map(|value| &value.value), returned.as_ref());
    let growth = report
        .steps
        .iter()
        .filter_map(|step| {
            let Event::Reserve {
                response: Some(response),
                ..
            } = step.event
            else {
                return None;
            };
            Some(SequenceGrowthDecision {
                site: SequenceSite {
                    block: step.block,
                    op: step.op,
                },
                outcome: match response {
                    R::Available => SequenceGrowthOutcome::Available,
                    R::Denied => SequenceGrowthOutcome::Denied,
                },
            })
        })
        .collect();
    SequenceNormalObservation {
        growth,
        return_value: returned.clone(),
    }
}

fn compare_relation(program: &SequenceProgram, proof: &VerifiedOwnedSequence) -> Vec<Report> {
    assert_eq!(proof.program(), program);
    let reports = reference_leaves(program);
    let mut expected = reports
        .iter()
        .map(|report| reference_observation(program, report))
        .collect::<Vec<_>>();
    assert_eq!(proof.normal_paths(), expected.len());
    // Consume each expected row once: duplicates, missing rows and mismatched
    // decision/return correlations cannot pass on mere set equality.
    for observation in proof.observations() {
        let index = expected
            .iter()
            .position(|row| row == observation)
            .expect("proof row must be an exact independently observed row");
        expected.swap_remove(index);
    }
    assert!(expected.is_empty());
    for report in &reports {
        assert!(report.peak_owners <= proof.bounds().peak_owners);
        assert!(report.peak_cells <= proof.bounds().peak_cells as u64);
    }
    reports
}
const T: usize = 0;
const U: usize = 1;
const B: usize = 2;
fn record(name: &str) -> Ty {
    Ty::Record {
        name: name.into(),
        fields: vec![("a".into(), Ty::U8), ("flag".into(), Ty::Bool)],
    }
}
fn cell(name: &str, a: u8, b: bool) -> Value {
    Value::Record {
        name: name.into(),
        fields: vec![Value::U8(a), Value::Bool(b)],
    }
}
fn item(a: u8, b: bool) -> Value {
    cell("Cell", a, b)
}
fn literal(shape: usize, value: Value) -> Operand {
    Operand::Literal { shape, value }
}
fn number(n: u64) -> Operand {
    literal(U, Value::U64(n))
}
fn val(a: u8, b: bool) -> Operand {
    literal(T, item(a, b))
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
fn branch(condition: usize, yes: usize, no: usize) -> Exit {
    Exit::Branch {
        condition: local(condition),
        then_block: yes,
        else_block: no,
    }
}
fn ret(a: u8, b: bool) -> Exit {
    Exit::Return(Some(val(a, b)))
}
fn drop(owner: usize) -> Op {
    Op::Drop { owner }
}
fn reserve(owner: usize, target: u64, success: usize) -> Op {
    Op::ReserveTo {
        owner,
        target: number(target),
        success,
    }
}
fn push(owner: usize, value: Operand, success: usize) -> Op {
    Op::Push {
        owner,
        value,
        success,
    }
}
fn at(owner: usize, index: u64, dest: usize) -> Op {
    Op::At {
        owner,
        index: number(index),
        dest,
    }
}

fn journal() -> SequenceProgram {
    // Exact two-leaf nominal elements, capFor=32. Initial cap1 may
    // succeed or fail. Full push must fail; later growth may succeed
    // or fail; zero-capacity peer reservation is a true no-op.
    SequenceProgram {
        shapes: vec![record("Cell"), Ty::U64, Ty::Bool],
        locals: vec![
            decl(LocalKind::Owner(ir::OwnerType::vector(T)), true),
            decl(LocalKind::Owner(ir::OwnerType::vector(T)), true),
            decl(LocalKind::Owner(ir::OwnerType::vector(T)), true),
            decl(LocalKind::Value(B), true),
            decl(LocalKind::Value(T), true),
            decl(LocalKind::Value(T), true),
        ],
        entry: 0,
        result: Some(T),
        blocks: vec![
            block(
                vec![Op::Empty { owner: 0 }, reserve(0, 1, 3)],
                branch(3, 1, 5),
            ),
            block(
                vec![push(0, val(7, true), 3), push(0, val(77, false), 3)],
                branch(3, 4, 2),
            ),
            block(
                vec![
                    Op::Move { source: 0, dest: 1 },
                    at(1, 0, 4),
                    Op::Empty { owner: 2 },
                    reserve(2, 0, 3),
                    reserve(1, 2, 3),
                ],
                branch(3, 3, 6),
            ),
            block(
                vec![push(1, val(255, false), 3), at(1, 1, 5), drop(2), drop(1)],
                Exit::Return(Some(local(5))),
            ),
            block(vec![drop(0)], ret(99, false)),
            block(vec![drop(0)], ret(0, false)),
            block(
                vec![at(1, 0, 5), drop(2), drop(1)],
                Exit::Return(Some(local(5))),
            ),
        ],
    }
}

#[test]
fn exact_growth_choice_return_relation_for_non_scalar_elements() {
    let source = journal();
    let allowed = [
        Some(item(0, false)),
        Some(item(7, true)),
        Some(item(255, false)),
    ];
    let proof = verify_owned_sequence(&source, &allowed).expect("all abstract outcomes");
    assert_eq!(proof.program(), &source);
    assert_eq!(proof.allowed_returns(), &allowed);
    assert_eq!(proof.normal_paths(), 3);
    assert_eq!(compare_relation(&source, &proof).len(), 3);
    assert_eq!(proof.observed_returns().len(), 3);
    assert_eq!(proof.bounds().shapes[0].cap, 32);
    assert_eq!(proof.bounds().peak_owners, 2);
    for o in proof.observations() {
        let outcomes = o.growth.iter().map(|d| d.outcome).collect::<Vec<_>>();
        let expected = match outcomes.as_slice() {
            [SequenceGrowthOutcome::Denied] => item(0, false),
            [
                SequenceGrowthOutcome::Available,
                SequenceGrowthOutcome::Denied,
            ] => item(7, true),
            [
                SequenceGrowthOutcome::Available,
                SequenceGrowthOutcome::Available,
            ] => item(255, false),
            other => panic!("unexpected choice sequence {other:?}"),
        };
        assert_eq!(o.return_value, Some(expected));
        assert_eq!(o.growth[0].site.block, 0);
        if o.growth.len() == 2 {
            assert_eq!(o.growth[1].site.block, 2);
        }
    }
    assert!(matches!(
        verify_owned_sequence(&source, &allowed[..2]),
        Err(OwnedSequenceProofError::UnexpectedReturn { .. })
    ));
}

#[test]
fn initialized_prefix_not_capacity_and_outside_profile_is_not_denial() {
    let mut p = journal();
    p.blocks[0].ops[1] = reserve(0, 33, 3);
    assert!(matches!(
        verify_owned_sequence(&p, &[Some(item(0, false))]),
        Err(OwnedSequenceProofError::OutsideProfile {
            requested: 33,
            maximum: 32,
            ..
        })
    ));
    let mut p = journal();
    p.blocks[0].ops[1] = reserve(0, 2, 3);
    p.blocks[1].ops = vec![at(0, 1, 5)];
    p.blocks[1].exit = Exit::Goto(4);
    assert!(matches!(
        verify_owned_sequence(&p, &[Some(item(0, false)), Some(item(99, false))]),
        Err(OwnedSequenceProofError::OutOfBounds {
            index: 1,
            initialized: 0,
            ..
        })
    ));
}

#[test]
fn typed_allowed_relation_and_exact_nominal_shape() {
    let p = journal();
    assert!(matches!(
        verify_owned_sequence(&p, &[]),
        Err(OwnedSequenceProofError::InvalidAllowedReturns)
    ));
    assert!(matches!(
        verify_owned_sequence(&p, &[None]),
        Err(OwnedSequenceProofError::InvalidAllowedReturns)
    ));
    assert!(matches!(
        verify_owned_sequence(&p, &[Some(cell("Other", 0, false))]),
        Err(OwnedSequenceProofError::InvalidAllowedReturns)
    ));
    let mut wrong = p.clone();
    wrong.shapes.push(record("Other"));
    wrong.blocks[1].ops[0] = push(0, literal(3, cell("Other", 7, true)), 3);
    assert!(matches!(
        verify_owned_sequence(&wrong, &[Some(item(0, false))]),
        Err(OwnedSequenceProofError::Structural(_))
    ));
    let mut stale = p.clone();
    stale.blocks[2].ops[1] = at(0, 0, 4);
    assert!(matches!(
        verify_owned_sequence(&stale, &[Some(item(0, false))]),
        Err(OwnedSequenceProofError::Structural(_))
    ));
}

#[test]
fn zero_leaf_elements_still_consume_logical_capacity() {
    let p = SequenceProgram {
        shapes: vec![Ty::Array(Box::new(Ty::U8), 0), Ty::U64, Ty::Bool],
        locals: vec![
            decl(LocalKind::Owner(ir::OwnerType::vector(T)), true),
            decl(LocalKind::Value(B), true),
            decl(LocalKind::Value(T), false),
        ],
        entry: 0,
        result: Some(T),
        blocks: vec![
            block(
                vec![Op::Empty { owner: 0 }, reserve(0, 64, 1)],
                branch(1, 1, 2),
            ),
            block(
                vec![
                    push(0, literal(T, Value::Array(vec![])), 1),
                    at(0, 0, 2),
                    drop(0),
                ],
                Exit::Return(Some(local(2))),
            ),
            block(
                vec![drop(0)],
                Exit::Return(Some(literal(T, Value::Array(vec![])))),
            ),
        ],
    };
    let allowed = [Some(Value::Array(vec![]))];
    let proof = verify_owned_sequence(&p, &allowed).unwrap();
    assert_eq!(proof.bounds().shapes[0].leaves, 0);
    assert_eq!(proof.bounds().shapes[0].cost, 1);
    assert_eq!(proof.bounds().shapes[0].cap, 64);
    assert_eq!(proof.normal_paths(), 2);
    assert_eq!(proof.observed_returns(), &allowed);
    assert_eq!(compare_relation(&p, &proof).len(), 2);
}

#[test]
fn incomplete_enumeration_is_never_a_token() {
    let mut ops = vec![Op::Empty { owner: 0 }];
    for n in 1..=16 {
        ops.push(reserve(0, n, 1));
    }
    ops.push(drop(0));
    let p = SequenceProgram {
        shapes: vec![Ty::U8, Ty::U64, Ty::Bool],
        locals: vec![
            decl(LocalKind::Owner(ir::OwnerType::vector(T)), true),
            decl(LocalKind::Value(B), true),
        ],
        blocks: vec![block(
            ops,
            Exit::Return(Some(literal(B, Value::Bool(true)))),
        )],
        entry: 0,
        result: Some(B),
    };
    ir::check(&p).expect("small typed acyclic graph");
    assert!(matches!(
        verify_owned_sequence(&p, &[Some(Value::Bool(true))]),
        Err(OwnedSequenceProofError::ResourceLimit)
    ));
}

#[test]
fn complete_scalar_and_fixed_aggregate_elements_roundtrip_without_width_erasure() {
    let cases = [
        (Ty::I8, Value::I8(i8::MIN)),
        (Ty::I16, Value::I16(i16::MAX)),
        (Ty::I32, Value::I32(i32::MIN)),
        (Ty::I64, Value::I64(i64::MAX)),
        (Ty::U8, Value::U8(u8::MAX)),
        (Ty::U16, Value::U16(u16::MAX)),
        (Ty::U32, Value::U32(u32::MAX)),
        (Ty::U64, Value::U64(u64::MAX)),
        (Ty::Bool, Value::Bool(true)),
        (
            Ty::Array(Box::new(Ty::I16), 2),
            Value::Array(vec![Value::I16(i16::MIN), Value::I16(i16::MAX)]),
        ),
        (
            Ty::Array(Box::new(record("Cell")), 2),
            Value::Array(vec![item(1, false), item(255, true)]),
        ),
        (
            Ty::Record {
                name: "Outer".into(),
                fields: vec![
                    ("inner".into(), record("Cell")),
                    ("bytes".into(), Ty::Array(Box::new(Ty::I16), 2)),
                ],
            },
            Value::Record {
                name: "Outer".into(),
                fields: vec![
                    item(128, true),
                    Value::Array(vec![Value::I16(i16::MIN), Value::I16(i16::MAX)]),
                ],
            },
        ),
    ];
    for (ty, value) in cases {
        let mut shapes = vec![ty.clone()];
        let u = if ty == Ty::U64 {
            0
        } else {
            shapes.push(Ty::U64);
            shapes.len() - 1
        };
        let b = if ty == Ty::Bool {
            0
        } else {
            shapes.push(Ty::Bool);
            shapes.len() - 1
        };
        let value_operand = literal(0, value.clone());
        let p = SequenceProgram {
            shapes,
            locals: vec![
                decl(LocalKind::Owner(ir::OwnerType::vector(0)), true),
                decl(LocalKind::Value(b), true),
                decl(LocalKind::Value(0), false),
            ],
            entry: 0,
            result: Some(0),
            blocks: vec![
                block(
                    vec![
                        Op::Empty { owner: 0 },
                        Op::ReserveTo {
                            owner: 0,
                            target: literal(u, Value::U64(1)),
                            success: 1,
                        },
                    ],
                    branch(1, 1, 2),
                ),
                block(
                    vec![
                        push(0, value_operand.clone(), 1),
                        Op::At {
                            owner: 0,
                            index: literal(u, Value::U64(0)),
                            dest: 2,
                        },
                        drop(0),
                    ],
                    Exit::Return(Some(local(2))),
                ),
                block(vec![drop(0)], Exit::Return(Some(value_operand))),
            ],
        };
        let proof = verify_owned_sequence(&p, &[Some(value.clone())]).unwrap();
        assert_eq!(proof.normal_paths(), 2);
        assert!(
            proof
                .observations()
                .iter()
                .all(|o| o.return_value == Some(value.clone()))
        );
        assert_eq!(proof.bounds().shapes[0], ir::shape(&ty).unwrap());
        assert_eq!(compare_relation(&p, &proof).len(), 2);
    }
}

#[test]
fn independent_decision_tree_preserves_distinct_owner_shapes_and_frames() {
    // Primary nominal Cell (capacity in Cell elements) and independent
    // bool peer. After moving the primary, growth and denial must not
    // change the peer. The peer read controls a real branch with a
    // forbidden return, not just an unused observation.
    let p = SequenceProgram {
        shapes: vec![record("Cell"), Ty::U64, Ty::Bool],
        locals: vec![
            decl(LocalKind::Owner(ir::OwnerType::vector(T)), true),
            decl(LocalKind::Owner(ir::OwnerType::vector(B)), true),
            decl(LocalKind::Owner(ir::OwnerType::vector(T)), true),
            decl(LocalKind::Value(B), true),
            decl(LocalKind::Value(T), true),
            decl(LocalKind::Value(B), true),
            decl(LocalKind::Value(B), true),
        ],
        entry: 0,
        result: Some(T),
        blocks: vec![
            block(
                vec![Op::Empty { owner: 0 }, reserve(0, 1, 3)],
                branch(3, 1, 2),
            ),
            block(
                vec![
                    push(0, val(7, true), 3),
                    Op::Empty { owner: 1 },
                    reserve(1, 1, 3),
                ],
                branch(3, 3, 4),
            ),
            block(vec![drop(0)], ret(0, false)),
            block(
                vec![
                    push(1, literal(B, Value::Bool(true)), 3),
                    Op::Move { source: 0, dest: 2 },
                    reserve(2, 2, 6),
                    reserve(1, 1, 3),
                    at(1, 0, 5),
                ],
                branch(5, 5, 6),
            ),
            block(
                vec![at(0, 0, 4), drop(1), drop(0)],
                Exit::Return(Some(local(4))),
            ),
            block(vec![], branch(6, 7, 8)),
            block(vec![drop(1), drop(2)], ret(99, false)),
            block(
                vec![push(2, val(255, false), 3), at(2, 1, 4), drop(1), drop(2)],
                Exit::Return(Some(local(4))),
            ),
            block(
                vec![at(2, 0, 4), drop(1), drop(2)],
                Exit::Return(Some(local(4))),
            ),
        ],
    };
    let allowed = [
        Some(item(0, false)),
        Some(item(7, true)),
        Some(item(255, false)),
    ];
    let proof = verify_owned_sequence(&p, &allowed).unwrap();
    let reports = compare_relation(&p, &proof);
    assert_eq!(reports.len(), 4);
    assert_eq!(proof.bounds().peak_owners, 2);
    assert_eq!(proof.bounds().shapes[T].cap, 32);
    assert_eq!(proof.bounds().shapes[B].cap, 64);
    for report in &reports {
        let o = reference_observation(&p, report);
        let outcomes = o.growth.iter().map(|d| d.outcome).collect::<Vec<_>>();
        let expected = match outcomes.as_slice() {
            [SequenceGrowthOutcome::Denied] => item(0, false),
            [
                SequenceGrowthOutcome::Available,
                SequenceGrowthOutcome::Denied,
            ]
            | [
                SequenceGrowthOutcome::Available,
                SequenceGrowthOutcome::Available,
                SequenceGrowthOutcome::Denied,
            ] => item(7, true),
            [
                SequenceGrowthOutcome::Available,
                SequenceGrowthOutcome::Available,
                SequenceGrowthOutcome::Available,
            ] => item(255, false),
            other => panic!("unexpected schedule {other:?}"),
        };
        assert_eq!(o.return_value, Some(expected));
        if outcomes.len() == 3 {
            let at_step = |op| {
                report
                    .steps
                    .iter()
                    .find(|step| step.block == 3 && step.op == Some(op))
                    .unwrap()
            };
            let before_move = at_step(0);
            let after_move = at_step(1);
            let after_growth = at_step(2);
            let after_noop = at_step(3);
            let after_read = at_step(4);
            let owner = |step: &rable_semantics::owned_sequence_reference::Step, local| {
                step.live
                    .iter()
                    .find(|value| value.local == local)
                    .unwrap()
                    .clone()
            };
            let peer = owner(before_move, 1);
            assert_eq!(peer.shape, B);
            assert_eq!(peer.initialized, vec![Value::Bool(true)]);
            let source = owner(before_move, 0);
            assert_eq!(source.shape, T);
            assert_ne!(source.id, peer.id);
            let mut moved = source;
            moved.local = 2;
            assert_eq!(owner(after_move, 2), moved);
            for step in [after_move, after_growth, after_noop, after_read] {
                assert_eq!(owner(step, 1), peer);
            }
            if outcomes[2] == SequenceGrowthOutcome::Available {
                moved.capacity = 2;
            }
            assert_eq!(owner(after_growth, 2), moved);
            assert_eq!(after_growth.live, after_noop.live);
            assert_eq!(after_noop.live, after_read.live);
            assert!(matches!(
                after_noop.event,
                Event::Reserve {
                    response: None,
                    success: true,
                    ..
                }
            ));
        }
    }
    // Both interpreters must distinguish a false contract from a resource
    // outcome merely absent in one path. The available/available/available
    // leaf is present and refutes omission of its exact record result.
    assert!(matches!(
        verify_owned_sequence(&p, &allowed[..2]),
        Err(OwnedSequenceProofError::UnexpectedReturn { actual: Some(value), .. })
            if value == item(255, false)
    ));
}
