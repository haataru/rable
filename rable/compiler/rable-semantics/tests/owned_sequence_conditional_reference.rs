//! Independent list oracle for conditional ordinary sequence operations.
//! No default payload is supplied to the evaluator on None.
use rable_mir::Ty;
use rable_mir::owned_sequence::{
    Block, Exit, LocalDecl, LocalKind, Op, Operand, SequenceProgram, Value,
};
use rable_semantics::owned_sequence_reference::{Completion, Event, Rejected, Report, run};
use rable_semantics::resource_reference::ReserveResponse as R;

const FUEL: u64 = 65_536;
const OWNER: usize = 0;
const PEER: usize = 1;
const SELECTED: usize = 3;

#[derive(Clone, Copy, Debug)]
enum Action {
    Push(usize),
    Pop,
    Replace(u64, usize),
    PushSelected,
}

const ACTIONS: &[Action] = &[
    Action::Pop,
    Action::Replace(0, 1),
    Action::Push(0),
    Action::Replace(u64::MAX, 1),
    Action::Replace(1, 2),
    Action::Replace(0, 1),
    Action::Push(2),
    Action::Push(0),
    Action::Push(1),
    Action::Replace(1, 0),
    Action::Replace(2, 1),
    Action::Pop,
    Action::PushSelected,
    Action::Pop,
    Action::Pop,
    Action::Pop,
    Action::Pop,
    Action::PushSelected,
    Action::Pop,
];

fn local(kind: LocalKind, mutable: bool) -> LocalDecl {
    LocalDecl { kind, mutable }
}

fn literal(shape: usize, value: Value) -> Operand {
    Operand::Literal { shape, value }
}

fn intern(shapes: &mut Vec<Ty>, ty: Ty) -> usize {
    if let Some(i) = shapes.iter().position(|t| t == &ty) {
        i
    } else {
        let i = shapes.len();
        shapes.push(ty);
        i
    }
}

fn program(ty: Ty, values: &[Value], capacity: u64) -> SequenceProgram {
    let mut shapes = vec![ty];
    let u8 = intern(&mut shapes, Ty::U8);
    let u64 = intern(&mut shapes, Ty::U64);
    let bool = intern(&mut shapes, Ty::Bool);
    let size = |n| literal(u64, Value::U64(n));
    let mut locals = vec![
        local(
            LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
            true,
        ),
        local(
            LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(u8)),
            true,
        ),
        local(LocalKind::Value(bool), true),
        local(LocalKind::Value(0), true),
    ];
    let mut blocks = Vec::new();
    let mut ops = vec![
        Op::Empty { owner: OWNER },
        Op::Empty { owner: PEER },
        Op::ReserveTo {
            owner: PEER,
            target: size(1),
            success: 2,
        },
        Op::Push {
            owner: PEER,
            value: literal(u8, Value::U8(203)),
            success: 2,
        },
        Op::ReserveTo {
            owner: OWNER,
            target: size(capacity),
            success: 2,
        },
        Op::Copy {
            dest: SELECTED,
            value: literal(0, values[2].clone()),
        },
    ];
    // Each Some payload is a unique immutable destination, useful only on
    // the Some edge. An explicit copy updates the common mutable slot.
    for action in ACTIONS {
        match *action {
            Action::Push(i) => ops.push(Op::Push {
                owner: OWNER,
                value: literal(0, values[i].clone()),
                success: 2,
            }),
            Action::PushSelected => ops.push(Op::Push {
                owner: OWNER,
                value: Operand::Local(SELECTED),
                success: 2,
            }),
            Action::Pop | Action::Replace(_, _) => {
                let dest = locals.len();
                locals.push(local(LocalKind::Value(0), false));
                let some_block = blocks.len() + 1;
                let none_block = some_block + 1;
                let join = none_block + 1;
                let exit = match *action {
                    Action::Pop => Exit::TryPop {
                        owner: OWNER,
                        dest,
                        some_block,
                        none_block,
                    },
                    Action::Replace(index, i) => Exit::TryReplace {
                        owner: OWNER,
                        index: size(index),
                        value: literal(0, values[i].clone()),
                        dest,
                        some_block,
                        none_block,
                    },
                    _ => unreachable!(),
                };
                blocks.push(Block {
                    ops: std::mem::take(&mut ops),
                    exit,
                });
                blocks.push(Block {
                    ops: vec![Op::Copy {
                        dest: SELECTED,
                        value: Operand::Local(dest),
                    }],
                    exit: Exit::Goto(join),
                });
                blocks.push(Block {
                    ops: vec![],
                    exit: Exit::Goto(join),
                });
            }
        }
    }
    ops.extend([Op::Drop { owner: PEER }, Op::Drop { owner: OWNER }]);
    blocks.push(Block {
        ops,
        exit: Exit::Return(Some(Operand::Local(SELECTED))),
    });
    SequenceProgram {
        shapes,
        locals,
        entry: 0,
        blocks,
        result: Some(0),
    }
}

fn compare(report: &Report, values: &[Value], cap: usize, peer_cap: usize, used: usize) {
    let peer = report.steps[3]
        .live
        .iter()
        .find(|s| s.local == PEER)
        .unwrap();
    let owner = report.steps[0].live[0].id;
    let mut expected = Vec::<Value>::new();
    let mut selected = values[2].clone();
    assert_eq!(peer.capacity, peer_cap as u64);
    assert_eq!(
        peer.initialized,
        if peer_cap == 1 {
            vec![Value::U8(203)]
        } else {
            vec![]
        }
    );
    let trace = report
        .steps
        .iter()
        .skip(6)
        .filter(|s| {
            matches!(
                &s.event,
                Event::Push { .. } | Event::TryPop { .. } | Event::TryReplace { .. }
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(trace.len(), ACTIONS.len());
    for (action, step) in ACTIONS.iter().zip(trace) {
        let before = expected.clone();
        let mut was_none = false;
        match (action, &step.event) {
            (
                Action::Push(i),
                Event::Push {
                    owner,
                    value,
                    success,
                },
            ) => {
                assert_eq!(*owner, OWNER);
                assert_eq!(value.value, values[*i]);
                assert_eq!(*success, expected.len() < cap);
                if expected.len() < cap {
                    expected.push(values[*i].clone());
                }
            }
            (
                Action::PushSelected,
                Event::Push {
                    owner,
                    value,
                    success,
                },
            ) => {
                assert_eq!(*owner, OWNER);
                assert_eq!(value.value, selected);
                assert_eq!(*success, expected.len() < cap);
                if expected.len() < cap {
                    expected.push(selected.clone());
                }
            }
            (Action::Pop, Event::TryPop { owner, old, .. }) => {
                assert_eq!(*owner, OWNER);
                assert_eq!(step.op, None);
                let result = expected.pop();
                assert_eq!(old.as_ref().map(|t| &t.value), result.as_ref());
                was_none = result.is_none();
                if let Some(old) = result {
                    selected = old;
                }
                assert!(old.as_ref().is_none_or(|t| t.shape == 0));
            }
            (
                Action::Replace(index, i),
                Event::TryReplace {
                    owner,
                    index: actual,
                    value,
                    old,
                    ..
                },
            ) => {
                assert_eq!(*owner, OWNER);
                assert_eq!(step.op, None);
                assert_eq!(actual, index);
                assert_eq!(value.value, values[*i]);
                assert_eq!(value.shape, 0);
                let result = if *index < expected.len() as u64 {
                    Some(std::mem::replace(
                        &mut expected[*index as usize],
                        values[*i].clone(),
                    ))
                } else {
                    None
                };
                assert_eq!(old.as_ref().map(|t| &t.value), result.as_ref());
                was_none = result.is_none();
                if let Some(old) = result {
                    selected = old;
                }
                assert!(old.as_ref().is_none_or(|t| t.shape == 0));
            }
            (action, event) => panic!("unexpected {action:?} {event:?}"),
        }
        let current = step.live.iter().find(|s| s.local == OWNER).unwrap();
        assert_eq!(current.id, owner);
        assert_eq!(current.shape, 0);
        assert_eq!(current.capacity, cap as u64);
        assert_eq!(current.initialized, expected);
        if was_none {
            assert_eq!(current.initialized, before);
        }
        assert_eq!(step.live.len(), 2);
        assert_eq!(step.live.iter().find(|s| s.local == PEER), Some(peer));
    }
    let retired = report
        .steps
        .iter()
        .filter_map(|s| match &s.event {
            Event::Drop { retired } => Some(retired),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(retired.len(), 2);
    assert_eq!(retired[0], peer);
    assert_eq!(retired[1].id, owner);
    assert_eq!(retired[1].capacity, cap as u64);
    assert_eq!(retired[1].initialized, expected);
    assert_eq!(report.completion, Completion::Returned(Some(selected)));
    assert_eq!(report.reserves_consumed, used);
    assert_eq!(report.peak_owners, 2);
    assert!(report.live.is_empty());
}

fn record(flag: bool, a: i16, b: i16) -> Value {
    Value::Record {
        name: "Packet".into(),
        fields: vec![
            Value::Bool(flag),
            Value::Array(vec![Value::I16(a), Value::I16(b)]),
        ],
    }
}

#[test]
fn conditional_exact_prefix_identity_and_peer_over_schedules() {
    let cases = [
        (
            Ty::I16,
            vec![Value::I16(i16::MIN), Value::I16(42), Value::I16(i16::MAX)],
        ),
        (
            Ty::U64,
            vec![Value::U64(u64::MAX), Value::U64(0), Value::U64(1)],
        ),
        (
            Ty::Bool,
            vec![Value::Bool(false), Value::Bool(true), Value::Bool(false)],
        ),
        (
            Ty::Array(Box::new(Ty::U8), 0),
            vec![Value::Array(vec![]); 3],
        ),
        (
            Ty::Array(Box::new(Ty::U8), 2),
            vec![
                Value::Array(vec![Value::U8(0), Value::U8(255)]),
                Value::Array(vec![Value::U8(1), Value::U8(2)]),
                Value::Array(vec![Value::U8(3), Value::U8(4)]),
            ],
        ),
        (
            Ty::Record {
                name: "Packet".into(),
                fields: vec![
                    ("flag".into(), Ty::Bool),
                    ("samples".into(), Ty::Array(Box::new(Ty::I16), 2)),
                ],
            },
            vec![
                record(true, i16::MIN, 0),
                record(false, 7, 8),
                record(true, 9, i16::MAX),
            ],
        ),
    ];
    for (ty, values) in cases {
        for capacity in [0, 1, 3, 4] {
            let p = program(ty.clone(), &values, capacity);
            for peer in [R::Available, R::Denied] {
                let possible = if capacity == 0 {
                    &[R::Denied][..]
                } else {
                    &[R::Available, R::Denied][..]
                };
                for &primary in possible {
                    let responses = if capacity == 0 {
                        vec![peer]
                    } else {
                        vec![peer, primary]
                    };
                    let report = run(&p, &responses, FUEL).unwrap();
                    let actual = if primary == R::Available {
                        capacity as usize
                    } else {
                        0
                    };
                    compare(
                        &report,
                        &values,
                        actual,
                        usize::from(peer == R::Available),
                        responses.len(),
                    );
                }
            }
        }
    }
}

#[test]
fn payload_is_not_definite_on_none_or_join_and_cannot_reuse_producer() {
    let values = [Value::U8(5), Value::U8(7), Value::U8(9)];
    let p = program(Ty::U8, &values, 1);
    let Exit::TryPop {
        dest,
        some_block,
        none_block,
        ..
    } = p.blocks[0].exit
    else {
        panic!()
    };
    let use_payload = Op::Copy {
        dest: SELECTED,
        value: Operand::Local(dest),
    };
    let mut on_none = p.clone();
    on_none.blocks[none_block].ops.push(use_payload.clone());
    let mut on_join = p.clone();
    let Exit::Goto(join) = on_join.blocks[some_block].exit else {
        panic!()
    };
    on_join.blocks[join].ops.push(use_payload);
    let mut reused = p.clone();
    reused.blocks[0].ops.push(Op::Copy {
        dest,
        value: literal(0, Value::U8(99)),
    });
    let mut mutable = p.clone();
    mutable.locals[dest].mutable = true;
    let mut immutable_owner = p.clone();
    immutable_owner.locals[OWNER].mutable = false;
    let mut wrong_index = p.clone();
    let mut wrong_value = p.clone();
    // Well-formed literals of the wrong shape cannot hide behind a
    // conditional operation whose first actual result would be None.
    let first = wrong_index
        .blocks
        .iter_mut()
        .find(|b| matches!(b.exit, Exit::TryReplace { .. }))
        .unwrap();
    let Exit::TryReplace { index, .. } = &mut first.exit else {
        unreachable!()
    };
    *index = literal(0, Value::U8(0));
    let uint = wrong_value
        .shapes
        .iter()
        .position(|t| t == &Ty::U64)
        .unwrap();
    let first = wrong_value
        .blocks
        .iter_mut()
        .find(|b| matches!(b.exit, Exit::TryReplace { .. }))
        .unwrap();
    let Exit::TryReplace { value, .. } = &mut first.exit else {
        unreachable!()
    };
    *value = literal(uint, Value::U64(11));
    for bad in [
        on_none,
        on_join,
        reused,
        mutable,
        immutable_owner,
        wrong_index,
        wrong_value,
    ] {
        assert!(matches!(
            run(&bad, &[R::Available, R::Available], FUEL),
            Err(Rejected::Structural(_))
        ));
    }
}
