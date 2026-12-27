//! Pure differential list oracle for typed initialized sequences.
//! The oracle computes ordinary element operations independently of the
//! interpreter, proof checker, and any storage or allocation implementation.
use rable_mir::Ty;
use rable_mir::owned_sequence::{
    self as ir, Block, Exit, LocalDecl, LocalKind, Op, Operand, SequenceProgram, Value,
};
use rable_semantics::owned_sequence_reference::{
    Completion, Event, Fault, Incomplete, Report, run,
};
use rable_semantics::resource_reference::ReserveResponse as R;

fn own(shape: usize) -> LocalDecl {
    LocalDecl {
        kind: LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(shape)),
        mutable: true,
    }
}

fn val(shape: usize) -> LocalDecl {
    LocalDecl {
        kind: LocalKind::Value(shape),
        mutable: true,
    }
}

fn lit(shape: usize, value: Value) -> Operand {
    Operand::Literal { shape, value }
}

fn n(value: u64) -> Operand {
    lit(2, Value::U64(value))
}

fn program(ty: Ty, mut ops: Vec<Op>) -> SequenceProgram {
    // Canonical type table: when T itself is Bool/U64, status/index
    // operands must refer to the identical existing shape, not duplicates.
    let mut shapes = vec![ty];
    let mut indices = [0usize; 3];
    for (synthetic, ty) in [(1, Ty::Bool), (2, Ty::U64)] {
        let index = shapes
            .iter()
            .position(|existing| existing == &ty)
            .unwrap_or_else(|| {
                shapes.push(ty);
                shapes.len() - 1
            });
        indices[synthetic] = index;
    }
    for op in &mut ops {
        let operand = match op {
            Op::Copy { value, .. } | Op::Push { value, .. } => Some(value),
            Op::ReserveTo { target, .. } => Some(target),
            Op::At { index, .. } => Some(index),
            _ => None,
        };
        if let Some(Operand::Literal { shape, .. }) = operand
            && let Some(&canonical) = indices.get(*shape)
        {
            *shape = canonical;
        }
    }
    SequenceProgram {
        shapes,
        locals: vec![own(0), val(indices[1]), val(0), val(indices[2]), own(0)],
        entry: 0,
        blocks: vec![Block {
            ops,
            exit: Exit::Return(None),
        }],
        result: None,
    }
}

fn inner_ty() -> Ty {
    Ty::Record {
        name: "Inner".into(),
        fields: vec![("flag".into(), Ty::Bool), ("number".into(), Ty::I16)],
    }
}

fn inner(flag: bool, number: i16) -> Value {
    Value::Record {
        name: "Inner".into(),
        fields: vec![Value::Bool(flag), Value::I16(number)],
    }
}

fn outer_ty() -> Ty {
    Ty::Record {
        name: "Outer".into(),
        fields: vec![
            ("inner".into(), inner_ty()),
            ("pair".into(), Ty::Array(Box::new(Ty::U8), 2)),
        ],
    }
}

fn outer(flag: bool, number: i16, a: u8, b: u8) -> Value {
    Value::Record {
        name: "Outer".into(),
        fields: vec![
            inner(flag, number),
            Value::Array(vec![Value::U8(a), Value::U8(b)]),
        ],
    }
}

#[derive(Clone, Debug)]
enum Expected {
    Empty,
    Reserve(u64, Option<R>, bool),
    Push(Value, bool),
    At(u64, Value),
    Len(u64),
    Move(usize, usize),
    Drop(Vec<Value>, u64),
}

struct State {
    local: Option<usize>,
    capacity: u64,
    prefix: Vec<Value>,
    event: Expected,
}

fn audit(report: &Report, expected: &[State]) {
    assert_eq!(report.completion, Completion::Returned(None));
    assert_eq!(report.steps.len(), expected.len() + 1);
    let id = report.steps[0].live[0].id;
    for (step, expected) in report.steps.iter().zip(expected) {
        if let Some(local) = expected.local {
            assert_eq!(step.live.len(), 1);
            let actual = &step.live[0];
            assert_eq!(actual.local, local);
            assert_eq!(actual.id, id);
            assert_eq!(actual.shape, 0);
            assert_eq!(actual.capacity, expected.capacity);
            assert_eq!(actual.initialized, expected.prefix);
        } else {
            assert!(step.live.is_empty());
        }
        match (&step.event, &expected.event) {
            (Event::Empty { owner }, Expected::Empty) => assert_eq!(Some(*owner), expected.local),
            (
                Event::Reserve {
                    target,
                    response,
                    success,
                    ..
                },
                Expected::Reserve(t, r, s),
            ) => assert_eq!((*target, *response, *success), (*t, *r, *s)),
            (Event::Push { value, success, .. }, Expected::Push(v, s)) => {
                assert_eq!(&value.value, v);
                assert_eq!(value.shape, 0);
                assert_eq!(success, s);
            }
            (Event::At { index, value, .. }, Expected::At(i, v)) => {
                assert_eq!(index, i);
                assert_eq!(&value.value, v);
                assert_eq!(value.shape, 0);
            }
            (Event::Len { length, .. }, Expected::Len(l)) => assert_eq!(length, l),
            (
                Event::Move {
                    source,
                    dest,
                    id: actual,
                },
                Expected::Move(from, to),
            ) => {
                assert_eq!((*source, *dest), (*from, *to));
                assert_eq!(*actual, id);
            }
            (Event::Drop { retired }, Expected::Drop(values, capacity)) => {
                assert_eq!(retired.id, id);
                assert_eq!(&retired.initialized, values);
                assert_eq!(&retired.capacity, capacity);
            }
            mismatch => panic!("event mismatch {mismatch:?}"),
        }
    }
    assert!(matches!(
        report.steps.last().unwrap().event,
        Event::Return(None)
    ));
    assert!(report.live.is_empty());
}

fn sample(ty: Ty, values: &[Value], cap_limit: u64, mut seed: u64) {
    // Operations are chosen deterministically. Compute expected states with
    // an ordinary list plus conceptual count, not the implementation's
    // model or type-directed operation transitions.
    let mut ops = vec![Op::Empty { owner: 0 }];
    let mut states = vec![State {
        local: Some(0),
        capacity: 0,
        prefix: vec![],
        event: Expected::Empty,
    }];
    let mut responses = Vec::new();
    let mut capacity = 0u64;
    let mut list = Vec::<Value>::new();
    let mut owner = 0usize;
    for round in 0..96 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        let choice = (seed >> 32) % 4;
        let event = if round == 48 {
            ops.push(Op::Move { source: 0, dest: 4 });
            owner = 4;
            Expected::Move(0, 4)
        } else {
            match choice {
                0 => {
                    let target = (seed >> 40) % (cap_limit + 1);
                    let response = if target > capacity {
                        let outcome = if seed & 0x100 != 0 {
                            R::Available
                        } else {
                            R::Denied
                        };
                        responses.push(outcome);
                        Some(outcome)
                    } else {
                        None
                    };
                    let success = response != Some(R::Denied);
                    if response == Some(R::Available) {
                        capacity = target;
                    }
                    ops.push(Op::ReserveTo {
                        owner,
                        target: n(target),
                        success: 1,
                    });
                    Expected::Reserve(target, response, success)
                }
                1 => {
                    let value = values[(seed as usize / 16) % values.len()].clone();
                    let success = (list.len() as u64) < capacity;
                    if success {
                        list.push(value.clone());
                    }
                    ops.push(Op::Push {
                        owner,
                        value: lit(0, value.clone()),
                        success: 1,
                    });
                    Expected::Push(value, success)
                }
                2 if !list.is_empty() => {
                    let index = (seed as usize / 32) % list.len();
                    let value = list[index].clone();
                    ops.push(Op::At {
                        owner,
                        index: n(index as u64),
                        dest: 2,
                    });
                    Expected::At(index as u64, value)
                }
                _ => {
                    ops.push(Op::Len { owner, dest: 3 });
                    Expected::Len(list.len() as u64)
                }
            }
        };
        states.push(State {
            local: Some(owner),
            capacity,
            prefix: list.clone(),
            event,
        });
    }
    ops.push(Op::Drop { owner });
    states.push(State {
        local: None,
        capacity: 0,
        prefix: vec![],
        event: Expected::Drop(list, capacity),
    });
    let candidate = program(ty, ops);
    assert_eq!(ir::shape(&candidate.shapes[0]).unwrap().cap, cap_limit);
    let report = run(&candidate, &responses, 65_536).unwrap();
    // Distinguish genuine growth decisions from successful no-ops.
    assert_eq!(report.reserves_consumed, responses.len());
    assert_eq!(report.peak_owners, 1);
    assert!(report.peak_cells <= 64);
    audit(&report, &states);
}

#[test]
fn initialized_scalar_record_record_array_and_empty_array_histories() {
    let v1 = outer(true, -32768, 0, 255);
    let v2 = outer(false, 32767, 254, 1);
    let array_ty = Ty::Array(Box::new(outer_ty()), 2);
    let wide_ty = Ty::Array(Box::new(Ty::U8), 32);
    let cases = [
        (Ty::I8, vec![Value::I8(i8::MIN), Value::I8(i8::MAX)], 64),
        (
            Ty::I16,
            vec![Value::I16(i16::MIN), Value::I16(i16::MAX)],
            64,
        ),
        (
            Ty::I32,
            vec![Value::I32(i32::MIN), Value::I32(i32::MAX)],
            64,
        ),
        (
            Ty::I64,
            vec![Value::I64(i64::MIN), Value::I64(i64::MAX)],
            64,
        ),
        (Ty::U8, vec![Value::U8(0), Value::U8(u8::MAX)], 64),
        (Ty::U32, vec![Value::U32(0), Value::U32(u32::MAX)], 64),
        (Ty::U64, vec![Value::U64(0), Value::U64(u64::MAX)], 64),
        (
            Ty::U16,
            vec![Value::U16(0), Value::U16(u16::MAX), Value::U16(17)],
            64,
        ),
        (Ty::Bool, vec![Value::Bool(false), Value::Bool(true)], 64),
        (outer_ty(), vec![v1.clone(), v2.clone()], 16),
        (
            array_ty,
            vec![
                Value::Array(vec![v1.clone(), v2.clone()]),
                Value::Array(vec![v2, v1]),
            ],
            8,
        ),
        (
            Ty::Array(Box::new(Ty::U16), 0),
            vec![Value::Array(vec![])],
            64,
        ),
        (
            wide_ty,
            vec![Value::Array((0..32).map(Value::U8).collect())],
            2,
        ),
    ];
    for (ty, values, cap) in cases {
        for seed in 0..8 {
            sample(ty.clone(), &values, cap, seed);
        }
    }
}

#[test]
fn two_peers_growth_denial_full_push_and_copy_read() {
    let a = outer(true, -7, 11, 22);
    let b = outer(false, 19, 33, 44);
    let c = outer(true, 99, 55, 66);
    // Keep distinct owners with equal or unequal data. Move owner 0
    // while owner 4 remains live. Read returns a copy to local 2.
    let p = SequenceProgram {
        shapes: vec![outer_ty(), Ty::Bool, Ty::U64],
        locals: vec![own(0), val(1), val(0), val(2), own(0), own(0), val(1)],
        entry: 0,
        result: Some(0),
        blocks: vec![
            Block {
                ops: vec![
                    Op::Empty { owner: 0 },
                    Op::ReserveTo {
                        owner: 0,
                        target: n(1),
                        success: 6,
                    },
                    Op::Push {
                        owner: 0,
                        value: lit(0, a.clone()),
                        success: 1,
                    },
                    Op::Push {
                        owner: 0,
                        value: lit(0, b.clone()),
                        success: 1,
                    },
                    Op::Empty { owner: 4 },
                    Op::ReserveTo {
                        owner: 4,
                        target: n(1),
                        success: 1,
                    },
                    Op::Push {
                        owner: 4,
                        value: lit(0, c.clone()),
                        success: 1,
                    },
                    Op::Move { source: 0, dest: 5 },
                ],
                exit: Exit::Branch {
                    condition: Operand::Local(6),
                    then_block: 1,
                    else_block: 2,
                },
            },
            Block {
                ops: vec![
                    Op::At {
                        owner: 5,
                        index: n(0),
                        dest: 2,
                    },
                    Op::Copy {
                        dest: 2,
                        value: lit(0, b.clone()),
                    },
                    Op::At {
                        owner: 5,
                        index: n(0),
                        dest: 2,
                    },
                    Op::Drop { owner: 5 },
                    Op::Drop { owner: 4 },
                ],
                exit: Exit::Return(Some(Operand::Local(2))),
            },
            Block {
                ops: vec![Op::Drop { owner: 5 }, Op::Drop { owner: 4 }],
                exit: Exit::Return(Some(lit(0, b.clone()))),
            },
        ],
    };
    for first in [R::Available, R::Denied] {
        for peer in [R::Available, R::Denied] {
            let r = run(&p, &[first, peer], 65_536).unwrap();
            let result = if first == R::Available {
                a.clone()
            } else {
                b.clone()
            };
            assert_eq!(r.completion, Completion::Returned(Some(result)));
            assert_eq!(r.peak_owners, 2);
            assert_eq!(
                r.peak_cells,
                4 * (u64::from(first == R::Available) + u64::from(peer == R::Available))
            );
            let before_move = &r.steps[6].live;
            let after_move = &r.steps[7].live;
            let source = before_move.iter().find(|s| s.local == 0).unwrap();
            let moved = after_move.iter().find(|s| s.local == 5).unwrap();
            let peer_before = before_move.iter().find(|s| s.local == 4).unwrap();
            let peer_after = after_move.iter().find(|s| s.local == 4).unwrap();
            assert_ne!(source.id, peer_before.id);
            assert_eq!(source.id, moved.id);
            assert_eq!(source.initialized, moved.initialized);
            assert_eq!(source.capacity, moved.capacity);
            assert_eq!(peer_before, peer_after);
            assert_eq!(r.steps[2].live, r.steps[3].live); // full or no-capacity push denied
            if first == R::Available {
                assert_eq!(r.steps[8].live, r.steps[9].live); // replacing a value copy doesn't edit owner
                assert_eq!(r.steps[9].live, r.steps[10].live);
                assert!(matches!(&r.steps[10].event,Event::At {value,..} if value.value==a));
            }
        }
    }
}

#[test]
fn failure_and_wrong_shape_never_invent_an_element_or_response() {
    let wide = Ty::Array(Box::new(Ty::U8), 32);
    let above = program(
        wide,
        vec![
            Op::Empty { owner: 0 },
            Op::ReserveTo {
                owner: 0,
                target: n(3),
                success: 1,
            },
            Op::Drop { owner: 0 },
        ],
    );
    let r = run(&above, &[R::Denied], 65_536).unwrap();
    assert_eq!(
        r.completion,
        Completion::Incomplete(Incomplete::OutsideProfile)
    );
    assert_eq!(r.reserves_consumed, 0);
    assert_eq!(r.live[0].capacity, 0);
    let p = program(
        Ty::U16,
        vec![
            Op::Empty { owner: 0 },
            Op::ReserveTo {
                owner: 0,
                target: n(1),
                success: 1,
            },
            Op::At {
                owner: 0,
                index: n(0),
                dest: 2,
            },
            Op::Drop { owner: 0 },
        ],
    );
    assert_eq!(
        run(&p, &[], 65_536).unwrap().completion,
        Completion::Incomplete(Incomplete::MissingReserveResponse)
    );
    let r = run(&p, &[R::Available], 65_536).unwrap();
    assert_eq!(r.completion, Completion::Fault(Fault::IndexOutsidePrefix));
    assert!(r.live[0].initialized.is_empty() && r.live[0].capacity == 1);
    assert_eq!(
        run(&p, &[], 0).unwrap().completion,
        Completion::Incomplete(Incomplete::Fuel)
    );

    let mut mismatched = program(
        Ty::Array(Box::new(Ty::U8), 0),
        vec![
            Op::Empty { owner: 0 },
            Op::Push {
                owner: 0,
                value: lit(3, Value::Array(vec![])),
                success: 1,
            },
            Op::Drop { owner: 0 },
        ],
    );
    mismatched.shapes.push(Ty::Array(Box::new(Ty::U16), 0));
    // Both empty values have identical payloads. The type still matters,
    // even on the full/zero-capacity path.
    assert!(run(&mismatched, &[], 65_536).is_err());
    let mut malformed = program(
        outer_ty(),
        vec![
            Op::Empty { owner: 0 },
            Op::Push {
                owner: 0,
                value: lit(
                    0,
                    Value::Record {
                        name: "Wrong".into(),
                        fields: vec![],
                    },
                ),
                success: 1,
            },
            Op::Drop { owner: 0 },
        ],
    );
    assert!(run(&malformed, &[], 65_536).is_err());
    malformed.blocks[0].ops = vec![
        Op::Empty { owner: 0 },
        Op::Move { source: 0, dest: 4 },
        Op::Drop { owner: 4 },
    ];
    malformed.shapes.push(Ty::Record {
        name: "Other".into(),
        fields: vec![
            ("inner".into(), inner_ty()),
            ("pair".into(), Ty::Array(Box::new(Ty::U8), 2)),
        ],
    });
    malformed.locals[4] = own(3);
    assert!(run(&malformed, &[], 65_536).is_err());
}

#[test]
fn retired_identity_is_not_recreated_for_equal_zero_leaf_values() {
    let p = program(
        Ty::Array(Box::new(Ty::U16), 0),
        vec![
            Op::Empty { owner: 0 },
            Op::Drop { owner: 0 },
            Op::Empty { owner: 4 },
            Op::Drop { owner: 4 },
        ],
    );
    let r = run(&p, &[], 65_536).unwrap();
    assert_eq!(r.completion, Completion::Returned(None));
    assert_ne!(r.steps[0].live[0].id, r.steps[2].live[0].id);
    assert_eq!(r.peak_owners, 1);
}
