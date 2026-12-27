//! Independent ordinary record field projection. The same concrete
//! nominal/const type is used by pure source and a typed sequence graph.
use rable_mir::Ty;
use rable_mir::owned_sequence::{
    Block, CallArg, CallDest, Effect, Exit, FunctionResult, LocalDecl, LocalKind, Op, Operand,
    ReturnAlternative, ReturnRelation, SequenceFunction, SequenceModule, SequenceProgram, Value,
};
use rable_semantics::owned_sequence_reference::{
    Completion, Event, ModuleCompletion, ModuleEvent, ModuleRejected, Rejected, TypedValue, run,
    run_module,
};
use rable_semantics::resource_reference::ReserveResponse as R;
use rable_semantics::{Outcome, Value as PureValue, execute};

const FUEL: u64 = 65_536;
const SOURCE: &str = r#"
const N:u64=0;
struct Reading<T>{value:T,ready:bool}
struct Packet<T,const N:u64>{reading:Reading<T>,tag:u64,empty:[u8;N]}
#[total] fn make()->Packet<i16,const N>{
 return new Packet<i16,const N>{empty:[],tag:18446744073709551615,reading:new Reading<i16>{ready:true,value:-7}};
}
#[total] fn selected()->i16{
 let mut packet:Packet<i16,const N>=make();
 let reading:Reading<i16>=packet.reading;
 packet=new Packet<i16,const 0>{tag:0,empty:[],reading:new Reading<i16>{value:9,ready:false}};
 return reading.value;
}
#[total] fn empty()->[u8;0]{let packet:Packet<i16,const N>=make();return packet.empty;}
#[total] fn tag()->u64{let packet:Packet<i16,const N>=make();return packet.tag;}
"#;
fn val(shape: usize, mutable: bool) -> LocalDecl {
    LocalDecl {
        kind: LocalKind::Value(shape),
        mutable,
    }
}
fn literal(shape: usize, value: Value) -> Operand {
    Operand::Literal { shape, value }
}

fn typed_case() -> (Vec<Ty>, Value, Value) {
    let source = rable_syntax::parse(SOURCE).unwrap();
    let pure = rable_mir::lower(&source).unwrap();
    let packet = pure
        .functions
        .iter()
        .find(|f| f.name == "make")
        .unwrap()
        .ret
        .clone();
    let Ty::Record { name, fields } = &packet else {
        panic!()
    };
    assert_eq!(
        fields
            .iter()
            .map(|(name, _)| name.as_str())
            .collect::<Vec<_>>(),
        ["reading", "tag", "empty"]
    );
    let reading = fields[0].1.clone();
    let Ty::Record {
        name: reading_name,
        fields: reading_fields,
    } = &reading
    else {
        panic!()
    };
    assert_eq!(
        reading_fields,
        &[("value".into(), Ty::I16), ("ready".into(), Ty::Bool)]
    );
    let make = |n: i16, ready: bool, tag: u64| Value::Record {
        name: name.clone(),
        fields: vec![
            Value::Record {
                name: reading_name.clone(),
                fields: vec![Value::I16(n), Value::Bool(ready)],
            },
            Value::U64(tag),
            Value::Array(vec![]),
        ],
    };
    let original = make(-7, true, u64::MAX);
    let changed = make(9, false, 0);
    assert_eq!(
        execute(&pure, "selected", &[], FUEL),
        Outcome::Returned(PureValue::I16(-7))
    );
    assert_eq!(
        execute(&pure, "empty", &[], FUEL),
        Outcome::Returned(PureValue::Array(vec![]))
    );
    assert_eq!(
        execute(&pure, "tag", &[], FUEL),
        Outcome::Returned(PureValue::U64(u64::MAX))
    );
    (
        vec![
            packet,
            reading,
            Ty::I16,
            Ty::U64,
            Ty::Array(Box::new(Ty::U8), 0),
            Ty::Bool,
        ],
        original,
        changed,
    )
}

fn program() -> SequenceProgram {
    let (shapes, original, changed) = typed_case();
    SequenceProgram {
        shapes,
        locals: vec![
            LocalDecl {
                kind: LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
                mutable: true,
            },
            val(5, true),
            val(0, true),
            val(0, false),
            val(1, false),
            val(2, false),
            val(3, false),
            val(4, false),
            val(5, false),
        ],
        entry: 0,
        result: Some(2),
        blocks: vec![
            Block {
                ops: vec![
                    Op::Empty { owner: 0 },
                    Op::ReserveTo {
                        owner: 0,
                        target: literal(3, Value::U64(1)),
                        success: 1,
                    },
                    Op::Copy {
                        dest: 2,
                        value: literal(0, original),
                    },
                    Op::Push {
                        owner: 0,
                        value: Operand::Local(2),
                        success: 1,
                    },
                ],
                exit: Exit::TryPop {
                    owner: 0,
                    dest: 3,
                    some_block: 1,
                    none_block: 2,
                },
            },
            Block {
                ops: vec![
                    Op::Project {
                        source: 3,
                        field: 0,
                        dest: 4,
                    },
                    Op::Copy {
                        dest: 2,
                        value: literal(0, changed),
                    },
                    Op::Project {
                        source: 4,
                        field: 0,
                        dest: 5,
                    },
                    Op::Project {
                        source: 3,
                        field: 1,
                        dest: 6,
                    },
                    Op::Project {
                        source: 3,
                        field: 2,
                        dest: 7,
                    },
                    Op::Project {
                        source: 4,
                        field: 1,
                        dest: 8,
                    },
                    Op::Drop { owner: 0 },
                ],
                exit: Exit::Return(Some(Operand::Local(5))),
            },
            Block {
                ops: vec![Op::Drop { owner: 0 }],
                exit: Exit::Return(Some(literal(2, Value::I16(0)))),
            },
        ],
    }
}

#[test]
fn exact_generic_fields_nested_through_copy_and_some_payload() {
    let p = program();
    let granted = run(&p, &[R::Available], FUEL).unwrap();
    assert_eq!(
        granted.completion,
        Completion::Returned(Some(Value::I16(-7)))
    );
    assert_eq!(granted.reserves_consumed, 1);
    let rows = granted
        .steps
        .iter()
        .filter_map(|s| match &s.event {
            Event::Project {
                source,
                field,
                dest,
                value,
            } => Some((s, *source, *field, *dest, value)),
            _ => None,
        })
        .collect::<Vec<_>>();
    let Ty::Record { name, .. } = &p.shapes[1] else {
        panic!()
    };
    let selected = Value::Record {
        name: name.clone(),
        fields: vec![Value::I16(-7), Value::Bool(true)],
    };
    assert_eq!(
        rows.iter()
            .map(|(_, source, field, dest, value)| (
                *source,
                *field,
                *dest,
                value.shape,
                value.value.clone()
            ))
            .collect::<Vec<_>>(),
        [
            (3, 0, 4, 1, selected),
            (4, 0, 5, 2, Value::I16(-7)),
            (3, 1, 6, 3, Value::U64(u64::MAX)),
            (3, 2, 7, 4, Value::Array(vec![])),
            (4, 1, 8, 5, Value::Bool(true))
        ]
    );
    let owner = &rows[0].0.live[0];
    assert_eq!(owner.capacity, 1);
    assert!(owner.initialized.is_empty());
    assert!(
        rows.iter()
            .all(|(step, ..)| step.live.as_slice() == std::slice::from_ref(owner))
    );
    assert!(granted.live.is_empty());
    let denied = run(&p, &[R::Denied], FUEL).unwrap();
    assert_eq!(denied.completion, Completion::Returned(Some(Value::I16(0))));
    assert_eq!(denied.reserves_consumed, 1);
    assert!(
        !denied
            .steps
            .iter()
            .any(|s| matches!(s.event, Event::Project { .. }))
    );
    assert!(denied.live.is_empty());
}

fn module() -> SequenceModule {
    let (shapes, original, _) = typed_case();
    SequenceModule {
        shapes,
        entry: 0,
        functions: vec![
            SequenceFunction {
                name: "main".into(),
                entry: 0,
                params: vec![],
                locals: vec![
                    LocalDecl {
                        kind: LocalKind::Owner(rable_mir::owned_sequence::OwnerType::vector(0)),
                        mutable: false,
                    },
                    val(0, false),
                    val(2, false),
                ],
                blocks: vec![Block {
                    ops: vec![
                        Op::Empty { owner: 0 },
                        Op::Copy {
                            dest: 1,
                            value: literal(0, original),
                        },
                        Op::Call {
                            callee: 1,
                            args: vec![CallArg::Copy(Operand::Local(1))],
                            dest: CallDest::Copy(2),
                        },
                        Op::Drop { owner: 0 },
                    ],
                    exit: Exit::Return(Some(Operand::Local(2))),
                }],
                result: FunctionResult::Copy(2),
                effects: vec![Effect::Alloc],
                returns: ReturnRelation::Copy(vec![ReturnAlternative::Literal(Value::I16(-7))]),
            },
            SequenceFunction {
                name: "select".into(),
                entry: 0,
                params: vec![0],
                locals: vec![val(0, false), val(1, false), val(2, false), val(4, false)],
                blocks: vec![Block {
                    ops: vec![
                        Op::Project {
                            source: 0,
                            field: 0,
                            dest: 1,
                        },
                        Op::Project {
                            source: 1,
                            field: 0,
                            dest: 2,
                        },
                        Op::Project {
                            source: 0,
                            field: 2,
                            dest: 3,
                        },
                    ],
                    exit: Exit::Return(Some(Operand::Local(2))),
                }],
                result: FunctionResult::Copy(2),
                effects: vec![],
                returns: ReturnRelation::Copy(vec![ReturnAlternative::Literal(Value::I16(-7))]),
            },
        ],
    }
}

#[test]
fn copy_helper_projection_leaves_suspended_caller_frame_unchanged() {
    let p = module();
    let report = run_module(&p, &[], FUEL).unwrap();
    assert_eq!(
        report.completion,
        ModuleCompletion::Returned(Some(Value::I16(-7)))
    );
    assert_eq!(report.reserves_consumed, 0);
    assert_eq!(report.peak_owners, 1);
    let caller = report
        .steps
        .iter()
        .find(|s| matches!(s.event, ModuleEvent::Call { .. }))
        .unwrap()
        .live
        .clone();
    assert_eq!(caller.len(), 1);
    let fields = report
        .steps
        .iter()
        .filter_map(|s| match &s.event {
            ModuleEvent::Operation(Event::Project { value, .. }) => {
                assert_eq!(s.site.function, 1);
                assert_eq!(s.site.activation, 1);
                assert_eq!(s.live, caller);
                Some(value)
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(fields.len(), 3);
    assert_eq!(
        fields[1],
        &TypedValue {
            shape: 2,
            value: Value::I16(-7)
        }
    );
    assert_eq!(
        fields[2],
        &TypedValue {
            shape: 4,
            value: Value::Array(vec![])
        }
    );
    assert!(report.live.is_empty());
}

#[test]
fn malformed_projection_never_becomes_a_value() {
    let p = program();
    let mut missing = p.clone();
    missing.blocks[1].ops[0] = Op::Project {
        source: 3,
        field: 99,
        dest: 4,
    };
    let mut wrong_shape = p.clone();
    wrong_shape.blocks[1].ops[0] = Op::Project {
        source: 3,
        field: 0,
        dest: 5,
    };
    let mut owner = p.clone();
    owner.blocks[1].ops[0] = Op::Project {
        source: 0,
        field: 0,
        dest: 4,
    };
    let mut none = p.clone();
    none.blocks[2].ops.insert(
        0,
        Op::Project {
            source: 3,
            field: 0,
            dest: 4,
        },
    );
    // Give the None-only projection a unique destination so rejection
    // tests unavailable payload, not duplicate immutable initialization.
    none.locals.push(val(1, false));
    let dest = none.locals.len() - 1;
    none.blocks[2].ops[0] = Op::Project {
        source: 3,
        field: 0,
        dest,
    };
    let mut malformed_record = p.clone();
    let Op::Copy {
        value: Operand::Literal { value, .. },
        ..
    } = &mut malformed_record.blocks[0].ops[2]
    else {
        panic!()
    };
    let Value::Record { fields, .. } = value else {
        panic!()
    };
    fields[2] = Value::Array(vec![Value::U8(7)]); // unselected field must still be well-typed
    let mut nominal = p.clone();
    let new_shape = nominal.shapes.len();
    nominal.shapes.push(Ty::Record {
        name: "Other".into(),
        fields: vec![("value".into(), Ty::I16), ("ready".into(), Ty::Bool)],
    });
    nominal.locals[4] = val(new_shape, false);
    for malformed in [missing, wrong_shape, owner, none, malformed_record, nominal] {
        assert!(matches!(
            run(&malformed, &[R::Available], FUEL),
            Err(Rejected::Structural(_))
        ));
    }
    let mut p = module();
    p.functions[1].blocks[0].ops[1] = Op::Project {
        source: 0,
        field: 1,
        dest: 2,
    };
    assert!(matches!(
        run_module(&p, &[], FUEL),
        Err(ModuleRejected::Structural(_))
    ));
}
