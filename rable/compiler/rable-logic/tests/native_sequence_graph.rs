use rable_logic::{
    ByteSequenceCompletion, ByteSequenceEvent, ByteSequenceReport, ByteSequenceStep,
    PackedSequenceCopy, SequenceByteError, SequenceByteSnapshot, SequenceSite,
    evaluate_byte_sequence_graph, lower_byte_sequence_graph, prepare_native_sequence_layout,
    verify_sequence_module,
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
fn reference_steps(module: &SequenceModule, reference: &ModuleReport) -> Vec<ByteSequenceStep> {
    reference
        .steps
        .iter()
        .filter_map(|step| {
            assert_eq!(step.site.function, module.entry);
            assert_eq!(step.site.activation, 0);
            use ByteSequenceEvent as P;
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

fn compare(module: &SequenceModule, response: &[R], actual: &ByteSequenceReport) {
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
