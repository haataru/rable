use rable_logic::{
    ByteMutationEvent, ByteMutationExit, ByteReplaceEvent, ByteReplaceExit, ByteReplaceReport,
    ByteReplaceStep, ByteSequenceCompletion, ByteSequenceEvent, ByteSequenceReport,
    PackedSequenceCopy, SequenceByteError, SequenceByteSnapshot, SequenceSite,
    evaluate_byte_pop_graph, evaluate_byte_replace_graph, evaluate_byte_sequence_graph,
    lower_byte_sequence_graph, prepare_byte_pop_graph, prepare_byte_replace_graph,
    prepare_composed_byte_graph, prepare_native_sequence_layout, verify_sequence_module,
};
use rable_mir::Ty;
use rable_mir::owned_sequence::{self as ir, SequenceModule, Value};
use rable_semantics::owned_sequence_reference::{
    Event, Incomplete, ModuleCompletion, ModuleEvent, ModuleReport, ModuleResult, Snapshot,
    TypedValue, run_module,
};
use rable_semantics::resource_reference::ReserveResponse as R;

const SAMPLE: &str = include_str!("fixtures/native_sequence_sample.rb");

fn lower(source: &str) -> SequenceModule {
    ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap()
}

// Test oracle deliberately uses literal Sample encodings, and mathematical
// division for scalar bytes, not any prepared layout/encode/decode helper.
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
        Value::U16(n) => scalar(u64::from(*n), 2),
        Value::U8(n) => vec![*n],
        Value::Bool(b) => vec![u8::from(*b)],
        Value::I16(n) => scalar((i64::from(*n).rem_euclid(65_536)) as u64, 2),
        Value::Record { name, fields } if name == "Sample" => match fields.as_slice() {
            [
                Value::U64(u64::MAX),
                Value::I16(i16::MIN),
                Value::Bool(true),
                Value::U8(42),
            ] => vec![255, 255, 255, 255, 255, 255, 255, 255, 0, 128, 1, 42],
            [
                Value::U64(0),
                Value::I16(i16::MAX),
                Value::Bool(false),
                Value::U8(21),
            ] => vec![0, 0, 0, 0, 0, 0, 0, 0, 255, 127, 0, 21],
            [
                Value::U64(7),
                Value::I16(-1),
                Value::Bool(false),
                Value::U8(99),
            ] => vec![7, 0, 0, 0, 0, 0, 0, 0, 255, 255, 0, 99],
            _ => panic!("unexpected sample {fields:?}"),
        },
        _ => panic!("unexpected oracle fixture {value:?}"),
    }
}
fn packed(value: &TypedValue) -> PackedSequenceCopy {
    PackedSequenceCopy {
        shape: value.shape,
        bytes: bytes(&value.value),
    }
}
fn snapshot(module: &SequenceModule, owner: &Snapshot) -> SequenceByteSnapshot {
    assert_eq!(
        owner.flavor,
        ir::OwnerFlavor::Vector,
        "only raw vector snapshots may enter this byte profile"
    );
    let stride = match &module.shapes[owner.shape] {
        Ty::Record { name, .. } if name == "Sample" => 12,
        Ty::U16 => 2,
        Ty::U8 => 1,
        other => panic!("unknown fixture owner shape {other:?}"),
    };
    SequenceByteSnapshot {
        local: owner.local,
        identity: owner.id.generation(),
        shape: owner.shape,
        byte_capacity: owner.capacity * stride,
        initialized: owner.initialized.iter().flat_map(bytes).collect(),
    }
}
fn reference_steps(module: &SequenceModule, reference: &ModuleReport) -> Vec<ByteReplaceStep> {
    reference
        .steps
        .iter()
        .filter_map(|step| {
            assert_eq!(step.site.function, module.entry);
            assert_eq!(step.site.activation, 0);
            use ByteSequenceEvent as P;
            let event = if let ModuleEvent::Operation(Event::TryReplace {
                owner,
                index,
                value,
                dest,
                old,
            }) = &step.event
            {
                ByteReplaceEvent::TryReplace {
                    owner: *owner,
                    index: *index,
                    value: packed(value),
                    dest: *dest,
                    old: old.as_ref().map(packed),
                }
            } else if let ModuleEvent::Operation(Event::TryPop { owner, dest, old }) = &step.event {
                ByteMutationEvent::TryPop {
                    owner: *owner,
                    dest: *dest,
                    old: old.as_ref().map(packed),
                }
            } else {
                ByteReplaceEvent::Ordinary(match &step.event {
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
                        P::Return(packed(value))
                    }
                    ModuleEvent::Operation(event) => match event {
                        Event::Copy { dest, value } => P::Copy {
                            dest: *dest,
                            value: packed(value),
                        },
                        Event::Project {
                            source,
                            field,
                            dest,
                            value,
                        } => P::Project {
                            source: *source,
                            field: *field,
                            dest: *dest,
                            value: packed(value),
                        },
                        Event::Empty { owner } => P::Empty { owner: *owner },
                        Event::Reserve {
                            owner,
                            target,
                            response,
                            success,
                        } => P::Reserve {
                            owner: *owner,
                            target: *target,
                            response: *response,
                            success: *success,
                        },
                        Event::Push {
                            owner,
                            value,
                            success,
                        } => P::Push {
                            owner: *owner,
                            value: packed(value),
                            success: *success,
                        },
                        Event::At {
                            owner,
                            index,
                            dest,
                            value,
                        } => P::At {
                            owner: *owner,
                            index: *index,
                            dest: *dest,
                            value: packed(value),
                        },
                        Event::Len {
                            owner,
                            dest,
                            length,
                        } => P::Len {
                            owner: *owner,
                            dest: *dest,
                            length: *length,
                        },
                        Event::Move { source, dest, id } => P::Move {
                            source: *source,
                            dest: *dest,
                            identity: id.generation(),
                        },
                        Event::Drop { retired } => P::Drop {
                            retired: snapshot(module, retired),
                        },
                        other => panic!("unsupported source event {other:?}"),
                    },
                    other => panic!("unsupported module event {other:?}"),
                })
            };
            let mut live: Vec<_> = step
                .live
                .iter()
                .map(|s| snapshot(module, &s.owner))
                .collect();
            live.sort_by_key(|s| s.local);
            Some(ByteReplaceStep {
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

fn compare(module: &SequenceModule, response: &[R], actual: &ByteSequenceReport) {
    let report = ByteReplaceReport {
        completion: actual.completion,
        steps: actual
            .steps
            .iter()
            .map(|step| ByteReplaceStep {
                site: step.site,
                event: ByteReplaceEvent::Ordinary(step.event.clone()),
                live: step.live.clone(),
            })
            .collect(),
        live: actual.live.clone(),
        responses_consumed: actual.responses_consumed,
        unused_responses: actual.unused_responses,
    };
    compare_replace(module, response, &report);
}
fn compare_replace(module: &SequenceModule, response: &[R], actual: &ByteReplaceReport) {
    let reference = run_module(module, response, ir::MAX_WORK as u64).unwrap();
    match (&reference.completion, actual.completion) {
        (
            ModuleCompletion::Returned(Some(Value::U8(v))),
            ByteSequenceCompletion::Returned(result),
        ) => assert_eq!(*v, result),
        (
            ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse),
            ByteSequenceCompletion::Stopped {
                site,
                error: SequenceByteError::MissingResponse,
            },
        ) => {
            // There is no successful reserve observation at the stopped site.
            let Some(op) = site.op else {
                panic!("reserve site missing op")
            };
            assert!(matches!(
                module.functions[module.entry].blocks[site.block].ops[op],
                ir::Op::ReserveTo { .. }
            ));
            assert!(!actual.steps.iter().any(|step| step.site == site));
        }
        other => panic!("completion mismatch {other:?}"),
    }
    assert_eq!(actual.responses_consumed, reference.reserves_consumed);
    assert_eq!(
        actual.unused_responses,
        response.len() - reference.reserves_consumed
    );
    assert_eq!(actual.steps, reference_steps(module, &reference));
    let mut live: Vec<_> = reference
        .live
        .iter()
        .map(|s| snapshot(module, &s.owner))
        .collect();
    live.sort_by_key(|s| s.local);
    assert_eq!(actual.live, live);
}

#[test]
fn closed_sample_graph_matches_exact_full_source_trace_for_all_schedules() {
    let module = lower(SAMPLE);
    let verified = verify_sequence_module(&module).unwrap();
    let prepared = prepare_native_sequence_layout(&verified).unwrap();
    let graph = lower_byte_sequence_graph(&prepared).unwrap();
    assert!(std::ptr::eq(graph.prepared(), &prepared));
    assert_eq!(graph.entry(), module.functions[module.entry].entry);
    assert_eq!(
        graph.blocks().len(),
        module.functions[module.entry].blocks.len()
    );
    for (a, b) in graph
        .blocks()
        .iter()
        .zip(&module.functions[module.entry].blocks)
    {
        assert_eq!(a.instructions.len(), b.ops.len());
    }
    for first in [R::Available, R::Denied] {
        for peer in [R::Available, R::Denied] {
            for grow in [R::Available, R::Denied] {
                let schedule = [first, peer, grow];
                let actual = evaluate_byte_sequence_graph(&graph, &schedule);
                compare(&module, &schedule, &actual);
                assert!(actual.live.is_empty());
            }
        }
    }
    for schedule in [
        &[][..],
        &[R::Available][..],
        &[R::Available, R::Denied][..],
        &[R::Denied][..],
    ] {
        compare(
            &module,
            schedule,
            &evaluate_byte_sequence_graph(&graph, schedule),
        );
    }
    let oversized = vec![R::Denied; ir::MAX_OPS + 1];
    let result = evaluate_byte_sequence_graph(&graph, &oversized);
    assert!(matches!(
        result.completion,
        ByteSequenceCompletion::Stopped {
            error: SequenceByteError::Limit,
            ..
        }
    ));
    assert!(result.steps.is_empty() && result.live.is_empty());
    assert_eq!(result.responses_consumed, 0);
}

#[test]
fn scalar_copy_len_branch_and_read_have_exact_source_sites() {
    let module = lower(
        r#"
        #[verified] fn main()->u8 effects [Alloc] ensures{result==0||result==42}
        {
            let mut v:Vec<u8>=vec_empty::<u8>();
            let ready:bool=vec_try_reserve(&mut v,1);
            if ready {
                let added:bool=vec_try_push(&mut v,42);
                if added {
                    let length:u64=vec_len(&v);
                    let value:u8=vec_at(&v,0);
                    let mut copied:u8=value;
                    copied=42;
                    vec_drop(v);return copied;
                } else {vec_drop(v);return 99;}
            } else {vec_drop(v);return 0;}
        }
    "#,
    );
    let proof = verify_sequence_module(&module).unwrap();
    let plan = prepare_native_sequence_layout(&proof).unwrap();
    let graph = lower_byte_sequence_graph(&plan).unwrap();
    for schedule in [&[][..], &[R::Available][..], &[R::Denied][..]] {
        compare(
            &module,
            schedule,
            &evaluate_byte_sequence_graph(&graph, schedule),
        );
    }
}

const REPLACE_SCALAR: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==20||result==42}
{
    let mut v:Vec<u8>=vec_empty::<u8>();
    match vec_try_replace(&mut v,18446744073709551615,7) {
        Option::<u8>::Some(unexpected)=>{vec_drop(v);return 99;},
        Option::<u8>::None=>{},
    }
    let ready:bool=vec_try_reserve(&mut v,2);
    if ready {} else {vec_drop(v);return 20;}
    match vec_try_replace(&mut v,0,9) {
        Option::<u8>::Some(unexpected)=>{vec_drop(v);return 99;},
        Option::<u8>::None=>{},
    }
    let first:bool=vec_try_push(&mut v,1);
    if first {} else {vec_drop(v);return 99;}
    let next:bool=vec_try_push(&mut v,42);
    if next {} else {vec_drop(v);return 99;}
    let mut saved:u8=0;
    match vec_try_replace(&mut v,1,7) {
        Option::<u8>::Some(previous)=>{saved=previous;},
        Option::<u8>::None=>{vec_drop(v);return 99;},
    }
    match vec_try_replace(&mut v,2,saved) {
        Option::<u8>::Some(unexpected)=>{vec_drop(v);return 99;},
        Option::<u8>::None=>{},
    }
    match vec_try_replace(&mut v,0,1) {
        Option::<u8>::Some(previous)=>{},
        Option::<u8>::None=>{vec_drop(v);return 99;},
    }
    vec_drop(v);return saved;
}
"#;
const REPLACE_RECORD: &str = r#"
struct Sample { tick:u64, reading:i16, active:bool, code:u8 }
#[verified] fn main()->u8 effects [Alloc] ensures{result==20||result==21||result==42}
{
    let mut samples:Vec<Sample>=vec_empty::<Sample>();
    let ready:bool=vec_try_reserve(&mut samples,2);
    if ready {} else {vec_drop(samples);return 20;}
    let first:Sample=new Sample{tick:18446744073709551615,reading:-32768,active:true,code:42};
    let second:Sample=new Sample{tick:0,reading:32767,active:false,code:21};
    let changed:Sample=new Sample{tick:7,reading:-1,active:false,code:99};
    let a:bool=vec_try_push(&mut samples,first);
    if a {} else {vec_drop(samples);return 99;}
    let b:bool=vec_try_push(&mut samples,second);
    if b {} else {vec_drop(samples);return 99;}
    let mut peer:Vec<u16>=vec_empty::<u16>();
    let peer_ready:bool=vec_try_reserve(&mut peer,1);
    if peer_ready {
        let peer_added:bool=vec_try_push(&mut peer,65535);
        if peer_added {} else {vec_drop(peer);vec_drop(samples);return 99;}
    } else {vec_drop(peer);vec_drop(samples);return 21;}
    match vec_try_replace(&mut samples,0,changed) {
        Option::<Sample>::Some(previous)=>{
            match vec_try_replace(&mut samples,18446744073709551615,previous) {
                Option::<Sample>::Some(unexpected)=>{vec_drop(peer);vec_drop(samples);return 99;},
                Option::<Sample>::None=>{},
            }
            let after:Sample=vec_at(&samples,0);
            let untouched:Sample=vec_at(&samples,1);
            let length:u64=vec_len(&samples);
            if after.active {vec_drop(peer);vec_drop(samples);return 99;} else {}
            vec_drop(peer);vec_drop(samples);
            return previous.code;
        },
        Option::<Sample>::None=>{vec_drop(peer);vec_drop(samples);return 99;},
    }
}
"#;

#[test]
fn isolated_replace_graph_exact_scalar_and_nominal_histories() {
    for (source, growth) in [(REPLACE_SCALAR, 1), (REPLACE_RECORD, 2)] {
        let module = lower(source);
        let proof = verify_sequence_module(&module).unwrap();
        assert!(prepare_native_sequence_layout(&proof).is_err());
        assert!(prepare_composed_byte_graph(&proof).is_err());
        let plan = prepare_byte_replace_graph(&proof).unwrap();
        assert!(std::ptr::eq(plan.verified_module(), &proof));
        assert_eq!(plan.max_growth_responses(), growth);
        for (lowered, source) in plan.blocks().iter().zip(&module.functions[0].blocks) {
            assert_eq!(lowered.instructions.len(), source.ops.len());
            match (&lowered.exit, &source.exit) {
                (
                    ByteReplaceExit::TryReplace {
                        owner,
                        dest,
                        some_block,
                        none_block,
                        ..
                    },
                    ir::Exit::TryReplace {
                        owner: o,
                        dest: d,
                        some_block: s,
                        none_block: n,
                        ..
                    },
                ) => {
                    assert_eq!((*owner, *dest, *some_block, *none_block), (*o, *d, *s, *n));
                }
                (ByteReplaceExit::Ordinary(_), ir::Exit::TryReplace { .. }) => {
                    panic!("lost conditional mutation")
                }
                (ByteReplaceExit::Ordinary(_), _) => {}
                _ => panic!("unexpected conditional mutation"),
            }
        }
        for mask in 0..8 {
            let schedule = std::array::from_fn::<_, 3, _>(|i| {
                if mask & (1 << i) == 0 {
                    R::Denied
                } else {
                    R::Available
                }
            });
            let actual = evaluate_byte_replace_graph(&plan, &schedule);
            compare_replace(&module, &schedule, &actual);
            assert!(actual.live.is_empty());
        }
        for schedule in [&[][..], &[R::Available][..], &[R::Denied][..]] {
            compare_replace(
                &module,
                schedule,
                &evaluate_byte_replace_graph(&plan, schedule),
            );
        }
        let full = evaluate_byte_replace_graph(&plan, &[R::Available, R::Available]);
        assert_eq!(full.completion, ByteSequenceCompletion::Returned(42));
        let changes: Vec<_> = full
            .steps
            .iter()
            .filter_map(|step| match &step.event {
                ByteReplaceEvent::TryReplace { index, old, .. } => Some((
                    *index,
                    old.as_ref().map(|old| old.bytes.clone()),
                    &step.live,
                )),
                _ => None,
            })
            .collect();
        if source == REPLACE_SCALAR {
            assert_eq!(
                changes
                    .iter()
                    .map(|(i, old, _)| (*i, old.clone()))
                    .collect::<Vec<_>>(),
                [
                    (u64::MAX, None),
                    (0, None),
                    (1, Some(vec![42])),
                    (2, None),
                    (0, Some(vec![1]))
                ]
            );
            assert_eq!(changes[0].2[0].byte_capacity, 0);
            assert_eq!(changes[1].2[0].byte_capacity, 2);
            assert_eq!(changes[2].2[0].initialized, [1, 7]);
            assert_eq!(changes[2].2, changes[3].2);
            assert_eq!(changes[3].2, changes[4].2);
        } else {
            assert_eq!(changes.len(), 2);
            assert_eq!(changes[0].0, 0);
            assert_eq!(
                changes[0].1.as_deref(),
                Some(&[255, 255, 255, 255, 255, 255, 255, 255, 0, 128, 1, 42][..])
            );
            assert_eq!(changes[1].0, u64::MAX);
            assert!(changes[1].1.is_none());
            assert_eq!(changes[0].2, changes[1].2);
            let owner = &changes[0].2[0];
            let peer = &changes[0].2[1];
            assert_eq!(owner.byte_capacity, 24);
            assert_eq!(
                owner.initialized,
                [
                    7, 0, 0, 0, 0, 0, 0, 0, 255, 255, 0, 99, 0, 0, 0, 0, 0, 0, 0, 0, 255, 127, 0,
                    21
                ]
            );
            assert_eq!(peer.initialized, [255, 255]);
            assert_ne!(owner.identity, peer.identity);
        }
    }
}

#[test]
fn replacement_profile_still_rejects_pop() {
    let source = REPLACE_SCALAR.replace(
        "vec_try_replace(&mut v,18446744073709551615,7)",
        "vec_try_pop(&mut v)",
    );
    let module = lower(&source);
    let proof = verify_sequence_module(&module).unwrap();
    assert!(prepare_byte_replace_graph(&proof).is_err());
    assert!(prepare_native_sequence_layout(&proof).is_err());
    assert!(prepare_composed_byte_graph(&proof).is_err());
}

const POP_SCALAR: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==20||result==42}
{
    let mut v:Vec<u8>=vec_empty::<u8>();
    match vec_try_pop(&mut v) {
        Option::<u8>::Some(unexpected)=>{vec_drop(v);return 99;},
        Option::<u8>::None=>{},
    }
    let ready:bool=vec_try_reserve(&mut v,2);
    if ready {} else {vec_drop(v);return 20;}
    match vec_try_pop(&mut v) {
        Option::<u8>::Some(unexpected)=>{vec_drop(v);return 99;},
        Option::<u8>::None=>{},
    }
    let first:bool=vec_try_push(&mut v,0);
    if first {} else {vec_drop(v);return 99;}
    let second:bool=vec_try_push(&mut v,42);
    if second {} else {vec_drop(v);return 99;}
    let mut saved:u8=0;
    match vec_try_pop(&mut v) {
        Option::<u8>::Some(previous)=>{saved=previous;},
        Option::<u8>::None=>{vec_drop(v);return 99;},
    }
    match vec_try_pop(&mut v) {
        Option::<u8>::Some(previous)=>{},
        Option::<u8>::None=>{vec_drop(v);return 99;},
    }
    match vec_try_pop(&mut v) {
        Option::<u8>::Some(unexpected)=>{vec_drop(v);return 99;},
        Option::<u8>::None=>{},
    }
    let reused:bool=vec_try_push(&mut v,saved);
    if reused {} else {vec_drop(v);return 99;}
    let mut moved:Vec<u8>=v;
    match vec_try_pop(&mut moved) {
        Option::<u8>::Some(previous)=>{vec_drop(moved);return previous;},
        Option::<u8>::None=>{vec_drop(moved);return 99;},
    }
}
"#;
const POP_RECORD: &str = r#"
struct Sample { tick:u64, reading:i16, active:bool, code:u8 }
#[verified] fn main()->u8 effects [Alloc] ensures{result==20||result==21||result==42}
{
    let mut samples:Vec<Sample>=vec_empty::<Sample>();
    let ready:bool=vec_try_reserve(&mut samples,2);
    if ready {} else {vec_drop(samples);return 20;}
    let first:Sample=new Sample{tick:18446744073709551615,reading:-32768,active:true,code:42};
    let second:Sample=new Sample{tick:0,reading:32767,active:false,code:21};
    let a:bool=vec_try_push(&mut samples,first);
    if a {} else {vec_drop(samples);return 99;}
    let b:bool=vec_try_push(&mut samples,second);
    if b {} else {vec_drop(samples);return 99;}
    let mut peer:Vec<u16>=vec_empty::<u16>();
    let peer_ready:bool=vec_try_reserve(&mut peer,1);
    if peer_ready {
        let peer_added:bool=vec_try_push(&mut peer,65535);
        if peer_added {} else {vec_drop(peer);vec_drop(samples);return 99;}
    } else {vec_drop(peer);vec_drop(samples);return 21;}
    match vec_try_pop(&mut samples) {
        Option::<Sample>::Some(previous)=>{
            let mut moved:Vec<Sample>=samples;
            let reused:bool=vec_try_push(&mut moved,previous);
            if reused {} else {vec_drop(peer);vec_drop(moved);return 99;}
            match vec_try_pop(&mut moved) {
                Option::<Sample>::Some(repeated)=>{},
                Option::<Sample>::None=>{vec_drop(peer);vec_drop(moved);return 99;},
            }
            match vec_try_pop(&mut moved) {
                Option::<Sample>::Some(initial)=>{
                    match vec_try_pop(&mut moved) {
                        Option::<Sample>::Some(unexpected)=>{vec_drop(peer);vec_drop(moved);return 99;},
                        Option::<Sample>::None=>{},
                    }
                    vec_drop(peer);vec_drop(moved);return initial.code;
                },
                Option::<Sample>::None=>{vec_drop(peer);vec_drop(moved);return 99;},
            }
        },
        Option::<Sample>::None=>{vec_drop(peer);vec_drop(samples);return 99;},
    }
}
"#;

#[test]
fn isolated_pop_graph_exact_scalar_and_nominal_histories() {
    for (source, growth) in [(POP_SCALAR, 1), (POP_RECORD, 2)] {
        let module = lower(source);
        let proof = verify_sequence_module(&module).unwrap();
        assert!(prepare_native_sequence_layout(&proof).is_err());
        assert!(prepare_composed_byte_graph(&proof).is_err());
        assert!(prepare_byte_replace_graph(&proof).is_err());
        let plan = prepare_byte_pop_graph(&proof).unwrap();
        assert!(std::ptr::eq(plan.verified_module(), &proof));
        assert_eq!(plan.max_growth_responses(), growth);
        for (lowered, source) in plan.blocks().iter().zip(&module.functions[0].blocks) {
            assert_eq!(lowered.instructions.len(), source.ops.len());
            match (&lowered.exit, &source.exit) {
                (
                    ByteMutationExit::TryPop {
                        owner,
                        dest,
                        some_block,
                        none_block,
                    },
                    ir::Exit::TryPop {
                        owner: o,
                        dest: d,
                        some_block: s,
                        none_block: n,
                    },
                ) => assert_eq!((*owner, *dest, *some_block, *none_block), (*o, *d, *s, *n)),
                (ByteMutationExit::Ordinary(_), ir::Exit::TryPop { .. }) => {
                    panic!("lost conditional pop")
                }
                (ByteMutationExit::Ordinary(_), _) => {}
                _ => panic!("unexpected conditional mutation"),
            }
        }
        for mask in 0..8 {
            let schedule = std::array::from_fn::<_, 3, _>(|i| {
                if mask & (1 << i) == 0 {
                    R::Denied
                } else {
                    R::Available
                }
            });
            let actual = evaluate_byte_pop_graph(&plan, &schedule);
            compare_replace(&module, &schedule, &actual);
            assert!(actual.live.is_empty());
        }
        for schedule in [&[][..], &[R::Available][..], &[R::Denied][..]] {
            compare_replace(&module, schedule, &evaluate_byte_pop_graph(&plan, schedule));
        }
        let full = evaluate_byte_pop_graph(&plan, &[R::Available, R::Available]);
        assert_eq!(full.completion, ByteSequenceCompletion::Returned(42));
        assert_eq!(full.responses_consumed, growth);
        let pops: Vec<_> = full
            .steps
            .iter()
            .filter_map(|step| match &step.event {
                ByteMutationEvent::TryPop { owner, old, .. } => Some((
                    old.as_ref().map(|old| old.bytes.clone()),
                    step.live.iter().find(|s| s.local == *owner).unwrap(),
                    &step.live,
                )),
                _ => None,
            })
            .collect();
        assert!(pops.iter().all(|(_, owner, _)| owner.identity == 0));
        if source == POP_SCALAR {
            assert_eq!(
                pops.iter()
                    .map(|(old, _, _)| old.clone())
                    .collect::<Vec<_>>(),
                [
                    None,
                    None,
                    Some(vec![42]),
                    Some(vec![0]),
                    None,
                    Some(vec![42])
                ]
            );
            assert_eq!(
                pops.iter()
                    .map(|(_, owner, _)| (owner.byte_capacity, owner.initialized.clone()))
                    .collect::<Vec<_>>(),
                [
                    (0, vec![]),
                    (2, vec![]),
                    (2, vec![0]),
                    (2, vec![]),
                    (2, vec![]),
                    (2, vec![])
                ]
            );
            assert_eq!(pops[3].2, pops[4].2);
            assert_ne!(pops[4].1.local, pops[5].1.local);
        } else {
            let first = vec![255, 255, 255, 255, 255, 255, 255, 255, 0, 128, 1, 42];
            let second = vec![0, 0, 0, 0, 0, 0, 0, 0, 255, 127, 0, 21];
            assert_eq!(
                pops.iter()
                    .map(|(old, _, _)| old.clone())
                    .collect::<Vec<_>>(),
                [
                    Some(second.clone()),
                    Some(second),
                    Some(first.clone()),
                    None
                ]
            );
            assert_eq!(
                pops.iter()
                    .map(|(_, owner, _)| (owner.byte_capacity, owner.initialized.clone()))
                    .collect::<Vec<_>>(),
                [(24, first.clone()), (24, first), (24, vec![]), (24, vec![])]
            );
            assert_ne!(pops[0].1.local, pops[1].1.local);
            assert_eq!(pops[2].2, pops[3].2);
            let peer = pops[0].2.iter().find(|s| s.identity == 1).unwrap();
            assert_eq!(peer.initialized, [255, 255]);
            assert_eq!(peer.byte_capacity, 2);
            assert!(pops.iter().all(|(_, _, live)| live.contains(peer)));
        }
    }
}

#[test]
fn pop_profile_does_not_admit_replace_or_widen_legacy() {
    let module = lower(REPLACE_SCALAR);
    let proof = verify_sequence_module(&module).unwrap();
    assert!(prepare_byte_pop_graph(&proof).is_err());
    assert!(prepare_byte_replace_graph(&proof).is_ok());
    assert!(prepare_native_sequence_layout(&proof).is_err());
    assert!(prepare_composed_byte_graph(&proof).is_err());
}
