//! Independent generic typed graph comparison. Only the private decoded model is
//! exercised: no native child, source-visible build or artifact publication.
use super::{
    FUEL,
    graph_compare::{compare_all, compare_case, compare_decoded},
    prepare_model_fixture,
};
use rable_logic::{
    ByteSequenceCompletion, ByteSequenceEvent, ByteSequenceStep, PackedSequenceCopy,
    PreparedTypedMachineLayout, SequenceByteSnapshot, SequenceSite, TypedMachineRole,
    evaluate_byte_sequence_graph, lower_byte_sequence_graph, prepare_native_sequence_layout,
    prepare_typed_machine_layout, verify_sequence_module,
};
use rable_mir::Ty;
use rable_mir::owned_sequence::{self as ir, Value};
use rable_semantics::owned_sequence_reference::{
    Event, ModuleCompletion, ModuleEvent, ModuleReport, ModuleResult, Snapshot, TypedValue,
    run_module,
};
use rable_semantics::resource_reference::ReserveResponse as R;
use rable_semantics::{
    ResourceFixtureAllocation as A, ResourceFixturePrimitive as P, TypedGraphFixtureFrame,
    TypedGraphShape, TypedSampleCopy, TypedSampleOwner, model_closed_typed_graph_elf,
};

#[path = "typed_graph_fixture_native.rs"]
mod native;

const SCALARS: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==7||result==11||result==173}
{
    let mut v:Vec<i16>=vec_empty::<i16>();
    let ready:bool=vec_try_reserve(&mut v,2);
    if ready {} else {vec_drop(v);return 7;}
    let lo:bool=vec_try_push(&mut v,-32768);
    if lo {} else {vec_drop(v);return 99;}
    let hi:bool=vec_try_push(&mut v,32767);
    if hi {} else {vec_drop(v);return 99;}
    let full:bool=vec_try_push(&mut v,-1);
    if full {vec_drop(v);return 99;} else {}
    let lower:bool=vec_try_reserve(&mut v,1);
    if lower {} else {vec_drop(v);return 99;}
    let zero_no_op:bool=vec_try_reserve(&mut v,0);
    if zero_no_op {} else {vec_drop(v);return 99;}
    let count:u64=vec_len(&v);
    let first:i16=vec_at(&v,0);let second:i16=vec_at(&v,1);
    let grown:bool=vec_try_reserve(&mut v,3);
    if grown {
        let last:bool=vec_try_push(&mut v,-1);
        if last {} else {vec_drop(v);return 99;}
        let moved:Vec<i16>=v;let final_count:u64=vec_len(&moved);
        let final_first:i16=vec_at(&moved,0);let final_last:i16=vec_at(&moved,2);
        vec_drop(moved);return 173;
    } else {
        let retained:u64=vec_len(&v);let retained_second:i16=vec_at(&v,1);
        vec_drop(v);return 11;
    }
}
"#;

const NOMINALS: &str = r#"
struct Left { flag:bool, reading:i32, code:u8 }
struct Right { flag:bool, reading:i32, code:u8 }
#[verified] fn main()->u8 effects [Alloc] ensures{result==51||result==52||result==199||result==231}
{
    let mut left:Vec<Left>=vec_empty::<Left>();
    let ready:bool=vec_try_reserve(&mut left,1);
    if ready {} else {vec_drop(left);return 51;}
    let left_item:Left=new Left{flag:true,reading:-2147483648,code:199};
    let added:bool=vec_try_push(&mut left,left_item);
    if added {} else {vec_drop(left);return 99;}
    let mut right:Vec<Right>=vec_empty::<Right>();
    let peer_ready:bool=vec_try_reserve(&mut right,1);
    if peer_ready {} else {let retained_item:Left=vec_at(&left,0);vec_drop(right);vec_drop(left);return 52;}
    let right_item:Right=new Right{flag:true,reading:-2147483648,code:199};
    let peer_added:bool=vec_try_push(&mut right,right_item);
    if peer_added {} else {vec_drop(right);vec_drop(left);return 99;}
    let mut changed:Left=vec_at(&left,0);
    changed=new Left{flag:false,reading:2147483647,code:231};
    let mut moved:Vec<Left>=left;
    let grown:bool=vec_try_reserve(&mut moved,2);
    if grown {
        let pushed:bool=vec_try_push(&mut moved,changed);
        if pushed {} else {vec_drop(right);vec_drop(moved);return 99;}
        let left_count:u64=vec_len(&moved);let peer_count:u64=vec_len(&right);
        let original:Left=vec_at(&moved,0);let next:Left=vec_at(&moved,1);
        let peer:Right=vec_at(&right,0);
        let sign:i32=next.reading;
        if original.flag {} else {vec_drop(right);vec_drop(moved);return 99;}
        if next.flag {vec_drop(right);vec_drop(moved);return 99;} else {}
        if peer.flag {} else {vec_drop(right);vec_drop(moved);return 99;}
        vec_drop(right);vec_drop(moved);return next.code;
    } else {
        let left_count:u64=vec_len(&moved);let peer_count:u64=vec_len(&right);
        let original:Left=vec_at(&moved,0);let peer:Right=vec_at(&right,0);
        let sign:i32=original.reading;
        vec_drop(right);vec_drop(moved);return original.code;
    }
}
"#;

const ZERO_ONLY: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==83}
{
    let mut v:Vec<i16>=vec_empty::<i16>();
    let ready:bool=vec_try_reserve(&mut v,0);
    if ready {
        let n:u64=vec_len(&v);
        vec_drop(v);return 83;
    } else {vec_drop(v);return 99;}
}
"#;

fn lower(source: &str) -> ir::SequenceModule {
    ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap()
}

// Literal independent oracle for full record bytes, including zero stores,
// signed minima/maxima and changed local copy. No prepared encoder
// or model observation contributes expected bytes.
fn bytes(value: &Value) -> Vec<u8> {
    let scalar = |mut n: u64, width: usize| {
        (0..width)
            .map(|_| {
                let b = (n % 256) as u8;
                n /= 256;
                b
            })
            .collect()
    };
    match value {
        Value::U64(n) => scalar(*n, 8),
        Value::U8(n) => vec![*n],
        Value::Bool(b) => vec![u8::from(*b)],
        Value::I16(i16::MIN) => vec![0, 128],
        Value::I16(i16::MAX) => vec![255, 127],
        Value::I16(-1) => vec![255, 255],
        Value::I32(i32::MIN) => vec![0, 0, 0, 128],
        Value::I32(i32::MAX) => vec![255, 255, 255, 127],
        Value::Record { name, fields } if name == "Left" || name == "Right" => match fields
            .as_slice()
        {
            [Value::Bool(true), Value::I32(i32::MIN), Value::U8(199)] => vec![1, 0, 0, 0, 128, 199],
            [Value::Bool(false), Value::I32(i32::MAX), Value::U8(231)] if name == "Left" => {
                vec![0, 255, 255, 255, 127, 231]
            }
            _ => panic!("unexpected nominal fixture {name} {fields:?}"),
        },
        other => panic!("unexpected fixture value {other:?}"),
    }
}
fn packed(value: &TypedValue) -> PackedSequenceCopy {
    PackedSequenceCopy {
        shape: value.shape,
        bytes: bytes(&value.value),
    }
}
fn stride(module: &ir::SequenceModule, shape: ir::ShapeId) -> u64 {
    match &module.shapes[shape] {
        Ty::Record { name, .. } if name == "Left" || name == "Right" => 6,
        Ty::I16 => 2,
        other => panic!("unexpected fixture owner type {other:?}"),
    }
}
fn snapshot(module: &ir::SequenceModule, owner: &Snapshot) -> SequenceByteSnapshot {
    assert_eq!(
        owner.flavor,
        ir::OwnerFlavor::Vector,
        "only raw vector snapshots may enter this byte profile"
    );
    SequenceByteSnapshot {
        local: owner.local,
        identity: owner.id.generation(),
        shape: owner.shape,
        byte_capacity: owner.capacity * stride(module, owner.shape),
        initialized: owner.initialized.iter().flat_map(bytes).collect(),
    }
}

// Translate observations from the *ordinary typed source* reference, never
// from the byte evaluator or decoded machine. Retain all actual operation
// arguments, sites, results and every source owner, including retired state.
fn source_steps(module: &ir::SequenceModule, source: &ModuleReport) -> Vec<ByteSequenceStep> {
    source
        .steps
        .iter()
        .filter_map(|step| {
            assert_eq!(step.site.function, module.entry);
            assert_eq!(step.site.activation, 0);
            use ByteSequenceEvent as E;
            let event = match &step.event {
                ModuleEvent::Enter { caller, arguments } => {
                    assert!(caller.is_none() && arguments.is_empty());
                    return None;
                }
                ModuleEvent::Return {
                    caller,
                    arguments,
                    value: ModuleResult::Copy(value),
                    relation_holds,
                } => {
                    assert!(caller.is_none() && arguments.is_empty() && *relation_holds);
                    E::Return(packed(value))
                }
                ModuleEvent::Operation(event) => match event {
                    Event::Copy { dest, value } => E::Copy {
                        dest: *dest,
                        value: packed(value),
                    },
                    Event::Project {
                        source,
                        field,
                        dest,
                        value,
                    } => E::Project {
                        source: *source,
                        field: *field,
                        dest: *dest,
                        value: packed(value),
                    },
                    Event::Empty { owner } => E::Empty { owner: *owner },
                    Event::Reserve {
                        owner,
                        target,
                        response,
                        success,
                    } => E::Reserve {
                        owner: *owner,
                        target: *target,
                        response: *response,
                        success: *success,
                    },
                    Event::Push {
                        owner,
                        value,
                        success,
                    } => E::Push {
                        owner: *owner,
                        value: packed(value),
                        success: *success,
                    },
                    Event::At {
                        owner,
                        index,
                        dest,
                        value,
                    } => E::At {
                        owner: *owner,
                        index: *index,
                        dest: *dest,
                        value: packed(value),
                    },
                    Event::Len {
                        owner,
                        dest,
                        length,
                    } => E::Len {
                        owner: *owner,
                        dest: *dest,
                        length: *length,
                    },
                    Event::Move { source, dest, id } => E::Move {
                        source: *source,
                        dest: *dest,
                        identity: id.generation(),
                    },
                    Event::Drop { retired } => E::Drop {
                        retired: snapshot(module, retired),
                    },
                    other => panic!("unsupported source event {other:?}"),
                },
                other => panic!("unsupported source module event {other:?}"),
            };
            let mut live: Vec<_> = step
                .live
                .iter()
                .map(|s| snapshot(module, &s.owner))
                .collect();
            live.sort_by_key(|s| s.local);
            Some(ByteSequenceStep {
                site: SequenceSite {
                    block: step.site.block,
                    op: step.site.op,
                },
                event,
                live,
            })
        })
        .collect()
}

fn descriptor_roles_match(
    plan: &PreparedTypedMachineLayout<'_>,
    frame: &TypedGraphFixtureFrame,
) -> bool {
    let module = plan.graph().prepared().verified_module().module();
    let mut owners = Vec::new();
    let mut copies = Vec::new();
    for (local, slot) in plan.slots().iter().enumerate() {
        let local = local.try_into().unwrap();
        let word = (slot.offset() / 8).try_into().unwrap();
        match slot.role() {
            TypedMachineRole::Owner { shape, .. } => owners.push(TypedSampleOwner {
                local,
                slot: word,
                shape: shape.try_into().unwrap(),
                stride: stride(module, shape).try_into().unwrap(),
            }),
            TypedMachineRole::Copy { shape, .. } => copies.push(TypedSampleCopy {
                local,
                slot: word,
                shape: shape.try_into().unwrap(),
                width: slot.width().try_into().unwrap(),
            }),
        }
    }
    frame.owners == owners && frame.copies == copies
}

fn assert_descriptor(plan: &PreparedTypedMachineLayout<'_>, frame: &TypedGraphFixtureFrame) {
    assert!(descriptor_roles_match(plan, frame));
    let module = plan.graph().prepared().verified_module().module();
    // Independent representation specification: equal-width nominal
    // records keep different exact shape IDs even with identical bytes.
    let shapes: Vec<_> = module
        .shapes
        .iter()
        .enumerate()
        .map(|(shape, ty)| {
            let (width, bool_lanes) = match ty {
                Ty::Bool => (1, vec![0]),
                Ty::U8 => (1, vec![]),
                Ty::I16 => (2, vec![]),
                Ty::I32 => (4, vec![]),
                Ty::U64 => (8, vec![]),
                Ty::Record { name, fields } if name == "Left" || name == "Right" => {
                    assert_eq!(
                        fields,
                        &[
                            ("flag".into(), Ty::Bool),
                            ("reading".into(), Ty::I32),
                            ("code".into(), Ty::U8)
                        ]
                    );
                    (6, vec![0])
                }
                other => panic!("unexpected shape catalog entry {other:?}"),
            };
            TypedGraphShape {
                shape: shape.try_into().unwrap(),
                width,
                bool_lanes,
            }
        })
        .collect();
    assert_eq!(frame.shapes, shapes);
    assert_eq!(
        usize::from(frame.max_growth_responses),
        plan.max_growth_responses()
    );
    assert_eq!(u32::from(frame.marker_slot), plan.frame_bytes() / 8);
    assert_eq!(u32::from(frame.slot_words), plan.frame_bytes() / 8 + 1);
    assert!(frame.slot_offset + 8 * u32::from(frame.slot_words) <= frame.frame_size);
}

fn response(input: A) -> R {
    match input {
        A::Available => R::Available,
        A::Denied => R::Denied,
    }
}

fn expected_scalars(schedule: &[R]) -> (u8, usize, Vec<Vec<u8>>) {
    if schedule[0] == R::Denied {
        (7, 1, vec![vec![]])
    } else if schedule[1] == R::Denied {
        (11, 2, vec![vec![0, 128, 255, 127]])
    } else {
        (173, 2, vec![vec![0, 128, 255, 127, 255, 255]])
    }
}

fn expected_nominals(schedule: &[R]) -> (u8, usize, Vec<Vec<u8>>) {
    let a = vec![1, 0, 0, 0, 128, 199];
    let b = vec![0, 255, 255, 255, 127, 231];
    if schedule[0] == R::Denied {
        (51, 1, vec![vec![]])
    } else if schedule[1] == R::Denied {
        (52, 2, vec![vec![], a])
    } else if schedule[2] == R::Denied {
        (199, 3, vec![a.clone(), a])
    } else {
        (231, 3, vec![a.clone(), [a, b].concat()])
    }
}

fn all_schedules(count: usize) -> Vec<Vec<A>> {
    assert!((1..=3).contains(&count));
    (0..1usize << count)
        .map(|mask| {
            (0..count)
                .rev()
                .map(|bit| {
                    if mask & (1 << bit) == 0 {
                        A::Denied
                    } else {
                        A::Available
                    }
                })
                .collect()
        })
        .chain(std::iter::once(vec![A::Denied]))
        .collect()
}

fn compare_fixture(
    source_text: &str,
    count: usize,
    expected: impl Fn(&[R]) -> (u8, usize, Vec<Vec<u8>>),
) {
    let module = lower(source_text);
    let proof = verify_sequence_module(&module).unwrap();
    let typed = prepare_native_sequence_layout(&proof).unwrap();
    let graph = lower_byte_sequence_graph(&typed).unwrap();
    let plan = prepare_typed_machine_layout(&graph).unwrap();
    assert_eq!(plan.max_growth_responses(), count);
    let fixture = prepare_model_fixture(&plan).unwrap();
    assert_descriptor(&plan, &fixture.frame);
    let complete =
        compare_all(&plan, &fixture.frame, |schedule| fixture.observe(schedule)).unwrap();
    assert_eq!(complete.len(), 1 << count);
    for history in &complete {
        let logical: Vec<_> = history.schedule.iter().copied().map(response).collect();
        let (status, consumed, _) = expected(&logical);
        assert_eq!((history.status, history.consumed), (status, consumed));
    }
    let short = compare_case(&plan, &fixture.frame, &[A::Denied], |schedule| {
        fixture.observe(schedule)
    })
    .unwrap();
    let (status, consumed, _) = expected(&[R::Denied]);
    assert_eq!((short.status, short.consumed), (status, consumed));
    for schedule in all_schedules(count) {
        let logical: Vec<_> = schedule.iter().copied().map(response).collect();
        let (status, consumed, dropped) = expected(&logical);
        let source = run_module(&module, &logical, ir::MAX_WORK as u64).unwrap();
        assert_eq!(
            source.completion,
            ModuleCompletion::Returned(Some(Value::U8(status)))
        );
        assert_eq!(source.reserves_consumed, consumed);
        assert!(source.live.is_empty());
        let steps = source_steps(&module, &source);
        let retired: Vec<_> = steps
            .iter()
            .filter_map(|s| match &s.event {
                ByteSequenceEvent::Drop { retired } => Some(retired.initialized.clone()),
                _ => None,
            })
            .collect();
        assert_eq!(retired, dropped);
        if source_text == NOMINALS && consumed == 3 {
            // Both actual owners contain identical bytes yet must retain
            // their distinct nominal identity and independent owner IDs.
            let peers = steps
                .iter()
                .find(|step| {
                    step.live.len() == 2
                        && step.live[0].initialized == vec![1, 0, 0, 0, 128, 199]
                        && step.live[0].initialized == step.live[1].initialized
                })
                .unwrap();
            assert_ne!(peers.live[0].shape, peers.live[1].shape);
            assert_ne!(peers.live[0].identity, peers.live[1].identity);
        }
        let byte_model = evaluate_byte_sequence_graph(&graph, &logical);
        assert_eq!(
            byte_model.completion,
            ByteSequenceCompletion::Returned(status)
        );
        assert_eq!(byte_model.steps, steps);
        assert!(byte_model.live.is_empty());
        assert_eq!(byte_model.responses_consumed, consumed);
        assert_eq!(byte_model.unused_responses, schedule.len() - consumed);
        let actual = fixture.observe(&schedule).unwrap();
        assert_eq!(actual.elf.exit_arg, u64::from(status));
        assert_eq!(actual.elf.exit, status);
        assert_eq!(actual.allocations_consumed, consumed);
        assert_eq!(actual.unused_allocations, schedule.len() - consumed);
        compare_decoded(&module, &steps, &fixture.frame, &actual).unwrap();
        if source_text == SCALARS && logical[0] == R::Available {
            // Both a positive lower reserve and a literal-zero reserve
            // retain the full prefix, consume no reply and actually issue
            // one Cap call with their complete source-operation marker.
            for target in [0, 1] {
                let (index, step) = steps
                    .iter()
                    .enumerate()
                    .find(|(_, step)| {
                        matches!(step.event, ByteSequenceEvent::Reserve {
                        target: n, response: None, success: true, ..
                    } if n == target)
                    })
                    .unwrap();
                let previous = &actual.boundaries[index - 1];
                let observed = &actual.boundaries[index];
                assert_eq!(observed.live, previous.live);
                assert_eq!(observed.owners, previous.owners);
                assert_eq!(observed.primitive_count, previous.primitive_count + 1);
                assert_eq!(
                    actual.events[previous.primitive_count].site.operation,
                    P::Cap
                );
                assert_eq!(usize::from(observed.site.block), step.site.block);
                assert_eq!(observed.site.instruction.map(usize::from), step.site.op);
            }
        }
        fixture.check_bytes().unwrap();
    }
}

#[test]
fn generic_signed_scalar_graph_matches_source_byte_decoder_all_schedules() {
    compare_fixture(SCALARS, 2, expected_scalars);
}

#[test]
fn generic_same_width_distinct_nominal_graph_matches_full_source_and_decoder() {
    compare_fixture(NOMINALS, 3, expected_nominals);
}

#[test]
fn neutral_single_graph_observer_preserves_exact_before_after_checks() {
    use crate::typed_graph_common::observe_held;
    use std::cell::Cell;

    let module = lower(ZERO_ONLY);
    let proof = verify_sequence_module(&module).unwrap();
    let typed = prepare_native_sequence_layout(&proof).unwrap();
    let graph = lower_byte_sequence_graph(&typed).unwrap();
    let plan = prepare_typed_machine_layout(&graph).unwrap();
    let fixture = prepare_model_fixture(&plan).unwrap();
    let order = Cell::new(0);
    let facts = compare_all(&plan, &fixture.frame, |schedule| {
        observe_held(
            &fixture.bytes,
            &fixture.frame,
            schedule,
            || {
                assert_eq!(order.replace(1), 0);
                fixture.check_bytes()
            },
            || {
                assert_eq!(order.replace(2), 1);
                fixture.check_bytes()
            },
        )
    })
    .unwrap();
    assert_eq!(order.get(), 2);
    assert_eq!(facts.len(), 1);
    assert_eq!((facts[0].status, facts[0].consumed), (83, 0));

    let before = observe_held(
        &fixture.bytes,
        &fixture.frame,
        &[],
        || Err("before-original-identity".into()),
        || panic!("a rejected precheck must not reach the after check"),
    );
    assert_eq!(before.unwrap_err(), "before-original-identity");
    let after = observe_held(
        &fixture.bytes,
        &fixture.frame,
        &[],
        || fixture.check_bytes(),
        || Err("after-original-identity".into()),
    );
    assert_eq!(after.unwrap_err(), "after-original-identity");
    // The after check also runs when the independent decoder itself rejects.
    let failed = observe_held(
        &[],
        &fixture.frame,
        &[],
        || Ok(()),
        || Err("after-rejected-decoder".into()),
    );
    assert_eq!(failed.unwrap_err(), "after-rejected-decoder");
}

#[test]
fn generic_literal_zero_reserve_uses_only_cap_and_no_allocation_response() {
    let module = lower(ZERO_ONLY);
    let proof = verify_sequence_module(&module).unwrap();
    let typed = prepare_native_sequence_layout(&proof).unwrap();
    let graph = lower_byte_sequence_graph(&typed).unwrap();
    let plan = prepare_typed_machine_layout(&graph).unwrap();
    assert_eq!(plan.max_growth_responses(), 0);
    let fixture = prepare_model_fixture(&plan).unwrap();
    assert_descriptor(&plan, &fixture.frame);
    assert_eq!(fixture.frame.max_growth_responses, 0);
    let complete =
        compare_all(&plan, &fixture.frame, |schedule| fixture.observe(schedule)).unwrap();
    assert_eq!(complete.len(), 1);
    assert!(complete[0].schedule.is_empty());
    assert_eq!((complete[0].status, complete[0].consumed), (83, 0));
    assert!(
        !fixture
            .frame
            .calls
            .iter()
            .any(|site| site.operation == P::Grow)
    );
    let source = run_module(&module, &[], ir::MAX_WORK as u64).unwrap();
    assert_eq!(
        source.completion,
        ModuleCompletion::Returned(Some(Value::U8(83)))
    );
    assert_eq!(source.reserves_consumed, 0);
    let steps = source_steps(&module, &source);
    let byte = evaluate_byte_sequence_graph(&graph, &[]);
    assert_eq!(byte.completion, ByteSequenceCompletion::Returned(83));
    assert_eq!(byte.steps, steps);
    assert!(byte.live.is_empty());
    assert_eq!((byte.responses_consumed, byte.unused_responses), (0, 0));
    let actual = fixture.observe(&[]).unwrap();
    assert_eq!(
        (actual.allocations_consumed, actual.unused_allocations),
        (0, 0)
    );
    assert_eq!((actual.elf.exit_arg, actual.elf.exit), (83, 83));
    compare_decoded(&module, &steps, &fixture.frame, &actual).unwrap();
    assert_eq!(
        actual
            .events
            .iter()
            .map(|event| event.site.operation)
            .collect::<Vec<_>>(),
        [P::New, P::Cap, P::Len, P::Release]
    );
    let reserve = steps
        .iter()
        .position(|step| {
            matches!(
                step.event,
                ByteSequenceEvent::Reserve {
                    target: 0,
                    response: None,
                    success: true,
                    ..
                }
            )
        })
        .unwrap();
    let previous = &actual.boundaries[reserve - 1];
    let observed = &actual.boundaries[reserve];
    assert_eq!(previous.primitive_count + 1, observed.primitive_count);
    assert_eq!(
        actual.events[previous.primitive_count].site.operation,
        P::Cap
    );
    assert_eq!(previous.live, observed.live);
    assert_eq!(previous.owners, observed.owners);
    assert!(
        fixture
            .observe(&[A::Denied])
            .unwrap_err()
            .contains("outside sealed bound")
    );
}

#[test]
fn generic_typed_descriptor_and_schedule_changes_are_not_accepted() {
    for (text, count) in [(SCALARS, 2), (NOMINALS, 3)] {
        let module = lower(text);
        let proof = verify_sequence_module(&module).unwrap();
        let typed = prepare_native_sequence_layout(&proof).unwrap();
        let graph = lower_byte_sequence_graph(&typed).unwrap();
        let plan = prepare_typed_machine_layout(&graph).unwrap();
        let fixture = prepare_model_fixture(&plan).unwrap();
        let available = vec![A::Available; count];
        for missing in 0..count {
            let schedule = &available[..missing];
            let choices: Vec<_> = schedule.iter().copied().map(response).collect();
            let reference = run_module(&module, &choices, ir::MAX_WORK as u64).unwrap();
            assert_eq!(
                reference.completion,
                ModuleCompletion::Incomplete(
                    rable_semantics::owned_sequence_reference::Incomplete::MissingReserveResponse
                )
            );
            assert_eq!(reference.reserves_consumed, missing);
            let mut observed = false;
            assert!(
                compare_case(&plan, &fixture.frame, schedule, |schedule| {
                    observed = true;
                    fixture.observe(schedule)
                })
                .is_err()
            );
            assert!(
                !observed,
                "incomplete source history must not request decoded observation"
            );
            let error = fixture.observe(schedule).unwrap_err();
            assert!(
                error.contains("allocation schedule exhausted"),
                "unexpected missing schedule error {error}"
            );
        }
        assert!(
            fixture
                .observe(&vec![A::Available; count + 1])
                .unwrap_err()
                .contains("outside sealed bound")
        );
        // Actual marker mismatch on the exact retained model-only image.
        let actual = fixture.observe(&available).unwrap();
        // The fallible comparator must reject a malformed actual observation
        // without indexing into an invalid event range or panicking.
        assert!(
            compare_case(&plan, &fixture.frame, &available, |_| {
                let mut malformed = actual.clone();
                malformed.boundaries[0].primitive_count = usize::MAX;
                Ok(malformed)
            })
            .is_err()
        );
        let first = actual.boundaries.first().unwrap().site;
        let mut changed = fixture.frame.clone();
        changed
            .markers
            .iter_mut()
            .find(|marker| **marker == first)
            .unwrap()
            .value = u64::MAX;
        fixture.check_bytes().unwrap();
        let error =
            model_closed_typed_graph_elf(&fixture.bytes, FUEL, &changed, &available).unwrap_err();
        assert!(
            error.contains("marker value/identity mismatch"),
            "unexpected marker rejection {error}"
        );
        fixture.check_bytes().unwrap();

        if text == NOMINALS {
            let left = module
                .shapes
                .iter()
                .position(|ty| matches!(ty,Ty::Record{name,..} if name=="Left"))
                .unwrap() as u16;
            let right = module
                .shapes
                .iter()
                .position(|ty| matches!(ty,Ty::Record{name,..} if name=="Right"))
                .unwrap() as u16;
            let mut changed = fixture.frame.clone();
            let left_owner = changed
                .owners
                .iter_mut()
                .find(|owner| owner.shape == left)
                .unwrap();
            assert_eq!(left_owner.stride, 6);
            left_owner.shape = right;
            // Width and the physical bytes alone cannot identify a nominal
            // type. Reject this metadata at the exact source-plan boundary
            // even if its raw byte shape would be internally consistent.
            assert!(!descriptor_roles_match(&plan, &changed));
            assert!(
                compare_case(&plan, &changed, &available, |_| panic!(
                    "mismatched descriptor must reject before decoder"
                ))
                .is_err()
            );
            let mut malformed = fixture.frame.clone();
            let shape = malformed
                .shapes
                .iter_mut()
                .find(|shape| shape.shape == left)
                .unwrap();
            shape.bool_lanes.push(shape.width);
            fixture.check_bytes().unwrap();
            assert!(
                model_closed_typed_graph_elf(&fixture.bytes, FUEL, &malformed, &available).is_err()
            );
            fixture.check_bytes().unwrap();
        }
    }
    let wrong_nominal = NOMINALS.replace(
        "vec_try_push(&mut right,right_item)",
        "vec_try_push(&mut right,left_item)",
    );
    assert!(ir::lower_module(&rable_syntax::parse(&wrong_nominal).unwrap()).is_err());
}

// Explicit native build regressions are separate from the model-only tests
// above. The only process is the production gate's controlled normal child.
fn published_typed_fixture(text: &str, k: usize, status: u8) {
    let checked = verify_sequence_module(&lower(text)).unwrap();
    let directory = tempfile::tempdir().unwrap();
    let output = directory.path().join("published");
    let report = crate::build_typed_sequence_elf(&checked, &output).unwrap();
    assert_eq!(report.max_growth_responses, k);
    assert_eq!(report.modeled_histories, 1usize << k);
    assert_eq!(report.native_status, status);
    let bytes = std::fs::read(&output).unwrap();
    assert!(bytes.starts_with(b"\x7fELF"));
    // Refuse existing outputs and leave the exact published bytes unchanged.
    assert!(crate::build_typed_sequence_elf(&checked, &output).is_err());
    assert_eq!(std::fs::read(&output).unwrap(), bytes);
    let dangling = directory.path().join("dangling");
    std::os::unix::fs::symlink("absent", &dangling).unwrap();
    assert!(crate::build_typed_sequence_elf(&checked, &dangling).is_err());
    assert!(std::fs::symlink_metadata(&dangling).unwrap().is_symlink());
}
#[test]
fn production_native_typed_scalar_build_publishes_only_after_exact_gate() {
    published_typed_fixture(SCALARS, 2, 173);
}
#[test]
fn production_native_typed_nominal_build_publishes_only_after_exact_gate() {
    published_typed_fixture(NOMINALS, 3, 231);
}
#[test]
fn production_native_typed_zero_build_publishes_only_after_exact_gate() {
    published_typed_fixture(ZERO_ONLY, 0, 83);
}

#[test]
fn private_original_single_vector_caller_captures_fixed_source_roles_calls_and_markers() {
    use crate::o0::single_vector_caller::emit;

    for (text, k) in [(SCALARS, 2), (NOMINALS, 3), (ZERO_ONLY, 0)] {
        let module = lower(text);
        let proof = verify_sequence_module(&module).unwrap();
        let typed = prepare_native_sequence_layout(&proof).unwrap();
        let graph = lower_byte_sequence_graph(&typed).unwrap();
        let plan = prepare_typed_machine_layout(&graph).unwrap();
        assert_eq!(plan.max_growth_responses(), k);
        let own = emit(&proof, &plan).unwrap();
        let descriptor = own.descriptor();
        assert_descriptor(&plan, descriptor);
        own.check_capture(own.text(), descriptor).unwrap();
        // Static semantic tags, not byte addresses, agree with the original
        // legacy fixture. The old retained image alone is CPU-replayed below.
        let legacy = prepare_model_fixture(&plan).unwrap();
        let logical_calls = |frame: &TypedGraphFixtureFrame| {
            frame
                .calls
                .iter()
                .map(|c| {
                    (
                        c.block,
                        c.instruction,
                        c.ordinal,
                        c.operation,
                        c.owner,
                        c.lane,
                    )
                })
                .collect::<std::collections::BTreeSet<_>>()
        };
        let logical_markers = |frame: &TypedGraphFixtureFrame| {
            frame
                .markers
                .iter()
                .map(|m| (m.block, m.instruction, m.value))
                .collect::<std::collections::BTreeSet<_>>()
        };
        assert_eq!(logical_calls(descriptor), logical_calls(&legacy.frame));
        assert_eq!(logical_markers(descriptor), logical_markers(&legacy.frame));
        assert_eq!(descriptor.owners, legacy.frame.owners);
        assert_eq!(descriptor.copies, legacy.frame.copies);
        assert_eq!(descriptor.shapes, legacy.frame.shapes);
        assert_eq!(descriptor.slot_words, legacy.frame.slot_words);
        assert_eq!(descriptor.marker_slot, legacy.frame.marker_slot);
        let histories =
            compare_all(&plan, &legacy.frame, |schedule| legacy.observe(schedule)).unwrap();
        assert_eq!(histories.len(), 1 << k);
        legacy.check_bytes().unwrap();
    }
}

#[test]
fn private_original_single_vector_caller_rejects_detached_proof_and_paired_evidence() {
    use crate::o0::single_vector_caller::emit;
    let module = lower(SCALARS);
    let proof = verify_sequence_module(&module).unwrap();
    let detached = verify_sequence_module(&module).unwrap();
    let typed = prepare_native_sequence_layout(&proof).unwrap();
    let graph = lower_byte_sequence_graph(&typed).unwrap();
    let plan = prepare_typed_machine_layout(&graph).unwrap();
    assert!(emit(&detached, &plan).is_err());
    let caller = emit(&proof, &plan).unwrap();
    let mut descriptor = caller.descriptor().clone();
    let mut text = caller.text().to_vec();
    let at = descriptor.calls[0].offset as usize;
    text[at + 1] = 1;
    descriptor.calls[0].operation = P::Release;
    assert!(caller.check_capture(&text, &descriptor).is_err());
    let mut descriptor = caller.descriptor().clone();
    let mut text = caller.text().to_vec();
    let at = descriptor.markers[0].start as usize;
    text[at - 8] ^= 1;
    descriptor.markers[0].value ^= 1;
    assert!(caller.check_capture(&text, &descriptor).is_err());
    let mut descriptor = caller.descriptor().clone();
    descriptor.owners[0].slot += 1;
    assert!(caller.check_capture(caller.text(), &descriptor).is_err());
    let peer = lower(ZERO_ONLY);
    let peer_proof = verify_sequence_module(&peer).unwrap();
    let peer_typed = prepare_native_sequence_layout(&peer_proof).unwrap();
    let peer_graph = lower_byte_sequence_graph(&peer_typed).unwrap();
    let peer_plan = prepare_typed_machine_layout(&peer_graph).unwrap();
    let peer_caller = emit(&peer_proof, &peer_plan).unwrap();
    assert!(
        caller
            .check_capture(peer_caller.text(), peer_caller.descriptor())
            .is_err()
    );
    caller
        .check_capture(caller.text(), caller.descriptor())
        .unwrap();
}

#[cfg(feature = "own-o0-typed-vector-model")]
#[test]
fn original_single_vector_linked_own_all_source_cpu_owner_histories() {
    use crate::o0::single_vector_caller::linked::Linked;

    for (source, k, literal_statuses) in [
        (SCALARS, 2, &[7, 11, 173][..]),
        (NOMINALS, 3, &[51, 52, 199, 231][..]),
        (ZERO_ONLY, 0, &[83][..]),
    ] {
        let module = lower(source);
        let proof = verify_sequence_module(&module).unwrap();
        let typed = prepare_native_sequence_layout(&proof).unwrap();
        let graph = lower_byte_sequence_graph(&typed).unwrap();
        let plan = prepare_typed_machine_layout(&graph).unwrap();
        assert_eq!(plan.max_growth_responses(), k);
        let own = Linked::new(&proof, &plan).unwrap();
        assert_eq!(own.runtime_counts(), (8, 131, 16, 18, 520, 8));

        // Actual held own image on every path of the original source proof;
        // compare_all independently checks source semantics, byte graph,
        // primitive data, ownership and all proof observations.
        let histories =
            compare_all(&plan, own.descriptor(), |schedule| own.observe(schedule)).unwrap();
        assert_eq!(histories.len(), 1 << k);
        let statuses = histories
            .iter()
            .map(|h| h.status)
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(statuses, literal_statuses.iter().copied().collect());
        for h in &histories {
            if h.consumed < h.schedule.len() {
                let prefix = &h.schedule[..h.consumed];
                let short = compare_case(&plan, own.descriptor(), prefix, |schedule| {
                    own.observe(schedule)
                })
                .unwrap();
                assert_eq!((short.status, short.consumed), (h.status, h.consumed));
            }
        }
        let available = vec![A::Available; k];
        for missing in 0..k {
            let schedule = &available[..missing];
            let choices = schedule.iter().copied().map(response).collect::<Vec<_>>();
            let reference = run_module(&module, &choices, ir::MAX_WORK as u64).unwrap();
            assert_eq!(
                reference.completion,
                ModuleCompletion::Incomplete(
                    rable_semantics::owned_sequence_reference::Incomplete::MissingReserveResponse
                )
            );
            assert_eq!(reference.reserves_consumed, missing);
            let mut observed = false;
            assert!(
                compare_case(&plan, own.descriptor(), schedule, |schedule| {
                    observed = true;
                    own.observe(schedule)
                })
                .is_err()
            );
            assert!(!observed);
            assert!(
                own.observe(schedule)
                    .unwrap_err()
                    .contains("allocation schedule exhausted")
            );
        }
        assert!(
            own.observe(&vec![A::Available; k + 1])
                .unwrap_err()
                .contains("outside sealed bound")
        );
        own.check().unwrap();
    }
}

#[cfg(feature = "own-o0-typed-vector-model")]
#[test]
fn original_single_vector_linked_own_rejects_detached_proof_and_corrupt_correspondence() {
    use crate::o0::single_vector_caller::linked::Linked;
    let module = lower(SCALARS);
    let proof = verify_sequence_module(&module).unwrap();
    let detached = verify_sequence_module(&module).unwrap();
    let typed = prepare_native_sequence_layout(&proof).unwrap();
    let graph = lower_byte_sequence_graph(&typed).unwrap();
    let plan = prepare_typed_machine_layout(&graph).unwrap();
    assert!(Linked::new(&detached, &plan).is_err());
    let own = Linked::new(&proof, &plan).unwrap();
    own.rejection_controls();

    let schedule = [A::Available, A::Available];
    let actual = own.observe(&schedule).unwrap();
    // The full independent owner/event check, not just status, is mandatory.
    assert!(
        compare_case(&plan, own.descriptor(), &schedule, |_| {
            let mut malformed = actual.clone();
            malformed.boundaries[0].primitive_count = usize::MAX;
            Ok(malformed)
        })
        .is_err()
    );
    let mut wrong_descriptor = own.descriptor().clone();
    wrong_descriptor.markers[0].value ^= 1;
    assert!(compare_case(&plan, &wrong_descriptor, &schedule, |_| Ok(actual.clone())).is_err());
    own.check().unwrap();
}

#[cfg(feature = "own-o0-typed-sequence-profile-model")]
#[test]
fn original_single_vector_short_classification_rejects_nonexhaustion_and_detached_outcomes() {
    use crate::{o0::single_vector_caller::linked::Linked, typed_graph_compare::compare_short};
    let module = lower(SCALARS);
    let proof = verify_sequence_module(&module).unwrap();
    let typed = prepare_native_sequence_layout(&proof).unwrap();
    let graph = lower_byte_sequence_graph(&typed).unwrap();
    let plan = prepare_typed_machine_layout(&graph).unwrap();
    let own = Linked::new(&proof, &plan).unwrap();
    let desc = own.descriptor();
    assert!(
        compare_short(&plan, desc, &[], |s| own.observe(s))
            .unwrap()
            .is_none()
    );
    assert!(
        compare_short(&plan, desc, &[A::Available], |s| own.observe(s))
            .unwrap()
            .is_none()
    );
    assert_eq!(
        compare_short(&plan, desc, &[A::Denied], |s| own.observe(s))
            .unwrap()
            .unwrap()
            .status,
        7
    );
    for why in [
        "fuel",
        "resource fixture allocation schedule exhausted (inconclusive) at 0xZZ (Syscall)",
        "outside sealed bound",
    ] {
        assert!(compare_short(&plan, desc, &[], |_| Err(why.into())).is_err());
    }
    let complete = own.observe(&[A::Denied]).unwrap();
    assert!(compare_short(&plan, desc, &[], |_| Ok(complete.clone())).is_err());
    assert!(
        compare_short(&plan, desc, &[A::Denied], |_| Err(
            "resource fixture allocation schedule exhausted (inconclusive)".into()
        ))
        .is_err()
    );
    assert!(
        compare_short(&plan, desc, &[A::Available, A::Available], |s| own
            .observe(s))
        .is_err()
    );
    own.finish().unwrap();
    // Exercise the normal profile API at its maximal original K=3 as well:
    // all seven strict prefixes include four complete and three incomplete.
    let nominal = verify_sequence_module(&lower(NOMINALS)).unwrap();
    let report = crate::validate_experimental_own_original_typed_sequence_model(&nominal).unwrap();
    assert_eq!(report.max_growth_responses(), 3);
    assert_eq!(report.history_counts(), (8, 4, 3));
    assert_eq!(report.modeled_normal_status(), 231);
    assert_eq!(
        report.checked_full_statuses(),
        &std::collections::BTreeSet::from([51, 52, 199, 231])
    );
}
