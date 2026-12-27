use rable_logic::{
    SequenceByteError as Error, SequenceByteSnapshot, SequenceByteTransactions,
    prepare_native_sequence_layout, verify_sequence_module,
};
use rable_mir::Ty;
use rable_mir::owned_sequence::{self as ir, LocalKind, Op, Value};
use rable_semantics::owned_sequence_reference::{
    Event, Incomplete, ModuleCompletion, ModuleEvent, run_module,
};
use rable_semantics::resource_reference::ReserveResponse as R;

const SAMPLE: &str = include_str!("fixtures/native_sequence_sample.rb");
const A: [u8; 12] = [255, 255, 255, 255, 255, 255, 255, 255, 0, 128, 1, 42];
const B: [u8; 12] = [0, 0, 0, 0, 0, 0, 0, 0, 255, 127, 0, 21];
const C: [u8; 12] = [7, 0, 0, 0, 0, 0, 0, 0, 255, 255, 0, 99];
const PEER: [u8; 2] = [255, 255];

fn sample(tick: u64, reading: i16, active: bool, code: u8) -> Value {
    Value::Record {
        name: "Sample".into(),
        fields: vec![
            Value::U64(tick),
            Value::I16(reading),
            Value::Bool(active),
            Value::U8(code),
        ],
    }
}
fn first() -> Value {
    sample(u64::MAX, i16::MIN, true, 42)
}
fn second() -> Value {
    sample(0, i16::MAX, false, 21)
}
fn copied() -> Value {
    sample(7, -1, false, 99)
}

// Independent literal byte oracle; deliberately does not call either of
// the layout's encode/decode helpers, even to construct an expected result.
fn expected_bytes(value: &Value) -> &[u8] {
    if value == &first() {
        &A
    } else if value == &second() {
        &B
    } else if value == &copied() {
        &C
    } else if value == &Value::U16(65535) {
        &PEER
    } else {
        panic!("unexpected source fixture value: {value:?}")
    }
}

fn fixture() -> ir::SequenceModule {
    ir::lower_module(&rable_syntax::parse(SAMPLE).unwrap()).unwrap()
}

fn roles(module: &ir::SequenceModule) -> (usize, usize, usize) {
    let main = &module.functions[module.entry];
    let mut moved = None;
    let mut peer = None;
    for op in main.blocks.iter().flat_map(|b| &b.ops) {
        match op {
            Op::Move { source, dest } => {
                assert!(moved.replace((*source, *dest)).is_none());
            }
            Op::Empty { owner } => {
                let LocalKind::Owner(owner_type) = main.locals[*owner].kind else {
                    panic!()
                };
                assert_eq!(owner_type.flavor, ir::OwnerFlavor::Vector);
                if module.shapes[owner_type.shape] == Ty::U16 {
                    assert!(peer.replace(*owner).is_none());
                }
            }
            _ => (),
        }
    }
    let (source, dest) = moved.unwrap();
    (source, peer.unwrap(), dest)
}

#[test]
fn literal_byte_transactions_match_independent_typed_source_all_schedules() {
    let module = fixture();
    let proof = verify_sequence_module(&module).unwrap();
    let prepared = prepare_native_sequence_layout(&proof).unwrap();
    let (samples, peer, moved) = roles(&module);
    for first_response in [R::Denied, R::Available] {
        for peer_response in [R::Denied, R::Available] {
            for grow_response in [R::Denied, R::Available] {
                let mut model = SequenceByteTransactions::new(&prepared);
                let mut trace = Vec::new();
                macro_rules! observe {
                    ($event:literal) => {{
                        assert!(model.well_formed());
                        trace.push(($event, model.snapshots()));
                    }};
                }
                model.create(samples).unwrap();
                observe!("empty");
                let response = model.reserve_to(samples, 2, Some(first_response)).unwrap();
                assert!(response.consumed);
                observe!("reserve");
                let result = if !response.success {
                    assert_eq!(model.retire(samples).unwrap().initialized, []);
                    observe!("drop");
                    20
                } else {
                    assert!(model.push(samples, &first()).unwrap());
                    observe!("push");
                    assert!(model.push(samples, &second()).unwrap());
                    observe!("push");
                    let before = model.snapshots();
                    assert!(!model.push(samples, &first()).unwrap());
                    observe!("push");
                    assert_eq!(model.snapshots(), before);
                    let no_op = model.reserve_to(samples, 1, None).unwrap();
                    assert!(no_op.success && !no_op.consumed);
                    observe!("reserve");
                    assert_eq!(model.snapshots(), before);
                    model.create(peer).unwrap();
                    observe!("empty");
                    let p = model.reserve_to(peer, 1, Some(peer_response)).unwrap();
                    assert!(p.consumed);
                    observe!("reserve");
                    if p.success {
                        assert!(model.push(peer, &Value::U16(65535)).unwrap());
                        observe!("push");
                    }
                    assert_eq!(model.read_copy(samples, 0).unwrap(), first());
                    observe!("at");
                    let before = model.snapshots();
                    let growth = model.reserve_to(samples, 3, Some(grow_response)).unwrap();
                    assert!(growth.consumed);
                    observe!("reserve");
                    if growth.success {
                        assert!(model.push(samples, &copied()).unwrap());
                        observe!("push");
                        model.transfer(samples, moved).unwrap();
                        observe!("move");
                        assert_eq!(model.read_copy(moved, 0).unwrap(), first());
                        observe!("at");
                        model.retire(peer).unwrap();
                        observe!("drop");
                        assert_eq!(model.retire(moved).unwrap().initialized, [A, B, C].concat());
                        observe!("drop");
                        42
                    } else {
                        assert_eq!(model.snapshots(), before);
                        assert_eq!(model.read_copy(samples, 1).unwrap(), second());
                        observe!("at");
                        model.retire(peer).unwrap();
                        observe!("drop");
                        assert_eq!(model.retire(samples).unwrap().initialized, [A, B].concat());
                        observe!("drop");
                        21
                    }
                };
                assert!(model.snapshots().is_empty());

                // Only now execute the ordinary typed source reference.
                // Compare every storage observation, not just final status.
                let reference = run_module(
                    &module,
                    &[first_response, peer_response, grow_response],
                    ir::MAX_WORK as u64,
                )
                .unwrap();
                assert_eq!(
                    reference.completion,
                    ModuleCompletion::Returned(Some(Value::U8(result)))
                );
                assert_eq!(
                    reference.reserves_consumed,
                    if first_response == R::Denied { 1 } else { 3 }
                );
                assert!(reference.live.is_empty());
                let source_trace: Vec<_> = reference
                    .steps
                    .iter()
                    .filter_map(|step| {
                        let event = match &step.event {
                            ModuleEvent::Operation(event) => event,
                            ModuleEvent::Enter { .. } | ModuleEvent::Return { .. } => return None,
                            other => panic!("unexpected non-vector fixture event {other:?}"),
                        };
                        let name = match event {
                            Event::Empty { .. } => "empty",
                            Event::Reserve { .. } => "reserve",
                            Event::Push { .. } => "push",
                            Event::At { .. } => "at",
                            Event::Move { .. } => "move",
                            Event::Drop { retired } => {
                                assert_eq!(retired.flavor, ir::OwnerFlavor::Vector);
                                "drop"
                            }
                            Event::Copy { .. } | Event::Project { .. } | Event::Len { .. } => {
                                return None;
                            }
                            other => panic!("unsupported byte fixture operation {other:?}"),
                        };
                        let mut live: Vec<_> = step
                            .live
                            .iter()
                            .map(|snapshot| {
                                let source = &snapshot.owner;
                                assert_eq!(source.flavor, ir::OwnerFlavor::Vector);
                                let stride = match &module.shapes[source.shape] {
                                    Ty::U16 => 2,
                                    Ty::Record { name, .. } if name == "Sample" => 12,
                                    other => panic!("unexpected owner {other:?}"),
                                };
                                SequenceByteSnapshot {
                                    local: source.local,
                                    identity: source.id.generation(),
                                    shape: source.shape,
                                    byte_capacity: source.capacity * stride,
                                    initialized: source
                                        .initialized
                                        .iter()
                                        .flat_map(|v| expected_bytes(v).iter().copied())
                                        .collect(),
                                }
                            })
                            .collect();
                        live.sort_by_key(|s| s.local);
                        Some((name, live))
                    })
                    .collect();
                assert_eq!(
                    trace, source_trace,
                    "{first_response:?}/{peer_response:?}/{grow_response:?}"
                );
            }
        }
    }
}

#[test]
fn missing_growth_wrong_nominal_spare_read_and_move_do_not_publish_partial_values() {
    let module = fixture();
    let proof = verify_sequence_module(&module).unwrap();
    let prepared = prepare_native_sequence_layout(&proof).unwrap();
    let (samples, peer, moved) = roles(&module);
    let mut model = SequenceByteTransactions::new(&prepared);
    model.create(samples).unwrap();
    let before = model.snapshots();
    assert_eq!(
        model.reserve_to(samples, 1, None),
        Err(Error::MissingResponse)
    );
    assert_eq!(
        model.reserve_to(samples, 17, None),
        Err(Error::OutsideProfile)
    );
    assert_eq!(model.snapshots(), before);
    assert!(
        model
            .reserve_to(samples, 2, Some(R::Available))
            .unwrap()
            .success
    );
    assert!(model.push(samples, &first()).unwrap());
    let before = model.snapshots();
    assert_eq!(model.len(samples), Ok(1));
    assert_eq!(model.read_copy(samples, 1), Err(Error::Uninitialized));
    assert_eq!(model.push(samples, &Value::U16(42)), Err(Error::WrongType));
    assert_eq!(model.transfer(samples, peer), Err(Error::WrongType));
    assert_eq!(
        model.reserve_to(samples, 3, None),
        Err(Error::MissingResponse)
    );
    assert_eq!(model.snapshots(), before);
    model.transfer(samples, moved).unwrap();
    assert_eq!(model.read_copy(samples, 0), Err(Error::NotLive));
    assert_eq!(model.read_copy(moved, 0), Ok(first()));
    let retired = model.retire(moved).unwrap();
    assert_eq!(retired.identity, before[0].identity);
    assert_eq!(retired.initialized, A);
    assert_eq!(model.retire(moved), Err(Error::NotLive));
    assert!(model.well_formed());
    assert!(model.snapshots().is_empty());
}

#[test]
fn missing_peer_response_preserves_the_complete_sample_prefix() {
    let module = fixture();
    let proof = verify_sequence_module(&module).unwrap();
    let prepared = prepare_native_sequence_layout(&proof).unwrap();
    let (samples, peer, _) = roles(&module);
    let mut model = SequenceByteTransactions::new(&prepared);
    model.create(samples).unwrap();
    assert!(
        model
            .reserve_to(samples, 2, Some(R::Available))
            .unwrap()
            .success
    );
    assert!(model.push(samples, &first()).unwrap());
    assert!(model.push(samples, &second()).unwrap());
    assert!(!model.push(samples, &first()).unwrap());
    assert!(!model.reserve_to(samples, 1, None).unwrap().consumed);
    model.create(peer).unwrap();
    let before = model.snapshots();
    assert_eq!(model.reserve_to(peer, 1, None), Err(Error::MissingResponse));
    assert_eq!(model.snapshots(), before);
    assert_eq!(
        before
            .iter()
            .find(|s| s.local == samples)
            .unwrap()
            .initialized,
        [A, B].concat()
    );
    assert_eq!(
        before
            .iter()
            .find(|s| s.local == samples)
            .unwrap()
            .byte_capacity,
        24
    );
    assert!(
        before
            .iter()
            .find(|s| s.local == peer)
            .unwrap()
            .initialized
            .is_empty()
    );
    assert_eq!(
        before
            .iter()
            .find(|s| s.local == peer)
            .unwrap()
            .byte_capacity,
        0
    );
    assert!(model.well_formed());

    // The logical source independently consumes its first response, then
    // stops at the actual peer allocation. Missing is not ordinary denial.
    let report = run_module(&module, &[R::Available], ir::MAX_WORK as u64).unwrap();
    assert_eq!(
        report.completion,
        ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
    );
    assert_eq!(report.reserves_consumed, 1);
    let mut source_live: Vec<_> = report
        .live
        .iter()
        .map(|snapshot| {
            let owner = &snapshot.owner;
            let stride = if owner.local == samples {
                12
            } else {
                assert_eq!(owner.local, peer);
                2
            };
            SequenceByteSnapshot {
                local: owner.local,
                identity: owner.id.generation(),
                shape: owner.shape,
                byte_capacity: owner.capacity * stride,
                initialized: owner
                    .initialized
                    .iter()
                    .flat_map(|v| expected_bytes(v).iter().copied())
                    .collect(),
            }
        })
        .collect();
    source_live.sort_by_key(|s| s.local);
    assert_eq!(before, source_live);
}

#[test]
fn equal_width_distinct_nominal_owner_bindings_are_not_interchangeable() {
    let source = r#"
        struct Left { code:u64 }
        struct Right { code:u64 }
        #[verified] fn main()->u8 effects [Alloc] ensures{result==42}
        {
            let mut left:Vec<Left>=vec_empty::<Left>();
            let mut right:Vec<Right>=vec_empty::<Right>();
            let l:bool=vec_try_reserve(&mut left,1);
            let r:bool=vec_try_reserve(&mut right,1);
            if l {let added:bool=vec_try_push(&mut left,new Left{code:18446744073709551615});} else {}
            if r {let added:bool=vec_try_push(&mut right,new Right{code:18446744073709551615});} else {}
            vec_drop(right);vec_drop(left);return 42;
        }
    "#;
    let module = ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
    let proof = verify_sequence_module(&module).unwrap();
    let prepared = prepare_native_sequence_layout(&proof).unwrap();
    let find_role = |wanted: &str| {
        module.functions[module.entry]
            .locals
            .iter()
            .enumerate()
            .find_map(|(id, local)| {
                let LocalKind::Owner(owner) = local.kind else {
                    return None;
                };
                assert_eq!(owner.flavor, ir::OwnerFlavor::Vector);
                matches!(&module.shapes[owner.shape], Ty::Record { name, .. } if name == wanted)
                    .then_some((id, owner.shape))
            })
            .unwrap()
    };
    let (left, left_shape) = find_role("Left");
    let (right, right_shape) = find_role("Right");
    let l = prepared.layout(left_shape).unwrap();
    let r = prepared.layout(right_shape).unwrap();
    assert_ne!(left_shape, right_shape);
    assert_eq!(l.stride(), 8);
    assert_eq!(l.stride(), r.stride());
    let left_value = Value::Record {
        name: "Left".into(),
        fields: vec![Value::U64(u64::MAX)],
    };
    let right_value = Value::Record {
        name: "Right".into(),
        fields: vec![Value::U64(u64::MAX)],
    };
    let mut model = SequenceByteTransactions::new(&prepared);
    model.create(left).unwrap();
    assert!(
        model
            .reserve_to(left, 1, Some(R::Available))
            .unwrap()
            .success
    );
    assert!(model.push(left, &left_value).unwrap());
    let before = model.snapshots();
    assert_eq!(model.transfer(left, right), Err(Error::WrongType));
    assert_eq!(model.push(left, &right_value), Err(Error::WrongType));
    assert_eq!(model.snapshots(), before);
    model.create(right).unwrap();
    assert!(
        model
            .reserve_to(right, 1, Some(R::Available))
            .unwrap()
            .success
    );
    assert!(model.push(right, &right_value).unwrap());
    assert_eq!(model.read_copy(left, 0), Ok(left_value));
    assert_eq!(model.read_copy(right, 0), Ok(right_value));
    let left_retired = model.retire(left).unwrap();
    let right_retired = model.retire(right).unwrap();
    assert_eq!(left_retired.initialized, [255; 8]);
    assert_eq!(left_retired.initialized, right_retired.initialized);
    assert_ne!(left_retired.identity, right_retired.identity);
    assert_ne!(left_retired.shape, right_retired.shape);
    assert!(model.well_formed());
    assert!(model.snapshots().is_empty());
}
