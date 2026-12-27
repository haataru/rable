//! Independent fixed-fixture comparison. Only the private decoded model is
//! exercised: no native child, source-visible build or artifact publication.
use super::{FUEL, prepare_fixture};
use rable_logic::{
    ByteSequenceCompletion, ByteSequenceEvent, ByteSequenceStep, PackedSequenceCopy,
    PreparedTypedMachineLayout, SequenceByteSnapshot, SequenceSite, TypedMachineRole,
    evaluate_byte_sequence_graph, lower_byte_sequence_graph, prepare_native_sequence_layout,
    prepare_typed_machine_layout, verify_sequence_module,
};
use rable_mir::Ty;
use rable_mir::owned_sequence::{self as ir, LocalKind, Value};
use rable_semantics::owned_sequence_reference::{
    Event, ModuleCompletion, ModuleEvent, ModuleReport, ModuleResult, Snapshot, TypedValue,
    run_module,
};
use rable_semantics::resource_reference::ReserveResponse as R;
use rable_semantics::{
    ResourceFixtureAllocation as A, ResourceFixturePrimitive as P, ResourceFixtureSnapshot,
    TypedSampleCopy, TypedSampleCopyObservation, TypedSampleFixtureFrame,
    TypedSampleFixtureObservation, TypedSampleOwner, TypedSampleOwnerBinding,
    TypedSamplePrimitiveObservation, model_closed_typed_sample_fixture_elf,
};
use std::collections::{BTreeMap, BTreeSet};

#[path = "typed_sample_fixture_native.rs"]
mod native;

const SAMPLE: &str = include_str!("../../rable-logic/tests/fixtures/native_sequence_sample.rb");

fn lower(source: &str) -> ir::SequenceModule {
    ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap()
}

// Literal independent oracle for full record bytes, including zero stores,
// signed minima/maxima, u64::MAX and changed local copy. No prepared encoder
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
        Value::U16(n) => scalar(u64::from(*n), 2),
        Value::U8(n) => vec![*n],
        Value::Bool(b) => vec![u8::from(*b)],
        Value::I16(n) => scalar(i64::from(*n).rem_euclid(65_536) as u64, 2),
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
        Ty::Record { name, .. } if name == "Sample" => 12,
        Ty::U16 => 2,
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

fn bindings(
    module: &ir::SequenceModule,
    live: &[SequenceByteSnapshot],
) -> Vec<TypedSampleOwnerBinding> {
    live.iter()
        .map(|s| TypedSampleOwnerBinding {
            local: s.local.try_into().unwrap(),
            shape: s.shape.try_into().unwrap(),
            stride: stride(module, s.shape).try_into().unwrap(),
            id: s.identity + 1,
        })
        .collect()
}
fn memory(live: &[SequenceByteSnapshot]) -> Vec<ResourceFixtureSnapshot> {
    let mut result: Vec<_> = live
        .iter()
        .map(|s| ResourceFixtureSnapshot {
            id: s.identity + 1,
            capacity: s.byte_capacity,
            bytes: s.initialized.clone(),
        })
        .collect();
    result.sort_by_key(|s| s.id);
    result
}

fn assert_descriptor(plan: &PreparedTypedMachineLayout<'_>, frame: &TypedSampleFixtureFrame) {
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
                stride: plan
                    .graph()
                    .prepared()
                    .layout(shape)
                    .unwrap()
                    .stride()
                    .try_into()
                    .unwrap(),
            }),
            TypedMachineRole::Copy { shape, .. } => copies.push(TypedSampleCopy {
                local,
                slot: word,
                shape: shape.try_into().unwrap(),
                width: slot.width().try_into().unwrap(),
            }),
        }
    }
    assert_eq!(frame.owners, owners);
    assert_eq!(frame.copies, copies);
    assert_eq!(u32::from(frame.marker_slot), plan.frame_bytes() / 8);
    assert_eq!(u32::from(frame.slot_words), plan.frame_bytes() / 8 + 1);
    assert!(frame.slot_offset + 8 * u32::from(frame.slot_words) <= frame.frame_size);
}

// The expected byte-primitive group is derived from source pre/post state
// and the fixed ABI contract. Intermediate byte prefixes are expected only
// within a successful full element push; no partial source event is invented.
struct Group<'a> {
    site: SequenceSite,
    actual: &'a [TypedSamplePrimitiveObservation],
    frame: &'a TypedSampleFixtureFrame,
    owners: Vec<TypedSampleOwnerBinding>,
    live: Vec<ResourceFixtureSnapshot>,
    ordinal: usize,
}

impl Group<'_> {
    fn owner(&self, local: usize) -> TypedSampleOwnerBinding {
        *self
            .owners
            .iter()
            .find(|o| usize::from(o.local) == local)
            .unwrap()
    }
    fn state(&self, id: u64) -> &ResourceFixtureSnapshot {
        self.live.iter().find(|s| s.id == id).unwrap()
    }
    #[allow(
        clippy::too_many_arguments,
        reason = "Independently specify every expected ABI call field"
    )]
    fn call(
        &mut self,
        operation: P,
        local: usize,
        id: u64,
        lane: Option<u16>,
        argument: Option<u64>,
        result: i64,
        mut after: Vec<ResourceFixtureSnapshot>,
    ) {
        let observed = &self.actual[self.ordinal];
        let site = &observed.site;
        assert!(self.frame.calls.contains(site));
        assert_eq!(
            (usize::from(site.block), Some(usize::from(site.instruction))),
            (self.site.block, self.site.op)
        );
        assert_eq!(usize::from(site.ordinal), self.ordinal);
        assert_eq!(site.operation, operation);
        assert_eq!(usize::from(site.owner), local);
        assert_eq!(site.lane, lane);
        assert_eq!(observed.owner_id, id);
        assert_eq!(observed.argument, argument);
        assert_eq!(observed.result, result);
        assert_eq!(observed.owners_before, self.owners);
        assert_eq!(observed.before, self.live);
        after.sort_by_key(|s| s.id);
        assert_eq!(observed.after, after);
        self.live = after;
        self.ordinal += 1;
    }
    fn same(
        &mut self,
        op: P,
        local: usize,
        id: u64,
        lane: Option<u16>,
        arg: Option<u64>,
        result: i64,
    ) {
        self.call(op, local, id, lane, arg, result, self.live.clone());
    }
    fn compare(mut self, event: &ByteSequenceEvent, post: &[SequenceByteSnapshot]) -> Option<u64> {
        use ByteSequenceEvent as E;
        let mut retired = None;
        match event {
            E::Empty { owner } => {
                assert!(!self.owners.iter().any(|o| usize::from(o.local) == *owner));
                let new = post.iter().find(|s| s.local == *owner).unwrap();
                assert_eq!(new.byte_capacity, 0);
                assert!(new.initialized.is_empty());
                let id = new.identity + 1;
                let mut after = self.live.clone();
                after.push(ResourceFixtureSnapshot {
                    id,
                    capacity: 0,
                    bytes: vec![],
                });
                self.call(P::New, *owner, id, None, Some(0), id as i64, after);
            }
            E::Reserve {
                owner,
                target,
                response,
                success,
            } => {
                let binding = self.owner(*owner);
                let id = binding.id;
                let cap = self.state(id).capacity;
                let target = target * u64::from(binding.stride);
                self.same(P::Cap, *owner, id, None, None, cap as i64);
                match response {
                    None => {
                        assert!(*success && target <= cap);
                    }
                    Some(response) => {
                        assert!(target > cap);
                        assert_eq!(*success, *response == R::Available);
                        let mut after = self.live.clone();
                        if *success {
                            after.iter_mut().find(|s| s.id == id).unwrap().capacity = target;
                        }
                        self.call(
                            P::Grow,
                            *owner,
                            id,
                            None,
                            Some(target),
                            if *success { 0 } else { -7 },
                            after,
                        );
                    }
                }
            }
            E::Push {
                owner,
                value,
                success,
            } => {
                let binding = self.owner(*owner);
                let id = binding.id;
                assert_eq!(usize::from(binding.shape), value.shape);
                assert_eq!(usize::from(binding.stride), value.bytes.len());
                let cap = self.state(id).capacity;
                let len = self.state(id).bytes.len();
                self.same(P::Cap, *owner, id, None, None, cap as i64);
                self.same(P::Len, *owner, id, None, None, len as i64);
                assert_eq!(*success, len + value.bytes.len() <= cap as usize);
                if *success {
                    for (lane, byte) in value.bytes.iter().copied().enumerate() {
                        let mut after = self.live.clone();
                        after
                            .iter_mut()
                            .find(|s| s.id == id)
                            .unwrap()
                            .bytes
                            .push(byte);
                        self.call(
                            P::Push,
                            *owner,
                            id,
                            Some(lane.try_into().unwrap()),
                            Some(u64::from(byte)),
                            0,
                            after,
                        );
                    }
                }
            }
            E::At {
                owner,
                index,
                value,
                ..
            } => {
                let binding = self.owner(*owner);
                let id = binding.id;
                assert_eq!(usize::from(binding.shape), value.shape);
                assert_eq!(usize::from(binding.stride), value.bytes.len());
                let len = self.state(id).bytes.len();
                let start = *index as usize * value.bytes.len();
                assert_eq!(
                    &self.state(id).bytes[start..start + value.bytes.len()],
                    value.bytes.as_slice()
                );
                self.same(P::Len, *owner, id, None, None, len as i64);
                for (lane, byte) in value.bytes.iter().copied().enumerate() {
                    self.same(
                        P::Read,
                        *owner,
                        id,
                        Some(lane.try_into().unwrap()),
                        Some((start + lane) as u64),
                        i64::from(byte),
                    );
                }
            }
            E::Len { owner, length, .. } => {
                let binding = self.owner(*owner);
                let len = self.state(binding.id).bytes.len();
                assert_eq!(len as u64, length * u64::from(binding.stride));
                self.same(P::Len, *owner, binding.id, None, None, len as i64);
            }
            E::Drop { retired: old } => {
                let binding = self.owner(old.local);
                let id = binding.id;
                assert_eq!(id, old.identity + 1);
                assert_eq!(self.state(id).bytes, old.initialized);
                assert_eq!(self.state(id).capacity, old.byte_capacity);
                let after = self.live.iter().filter(|s| s.id != id).cloned().collect();
                self.call(P::Release, old.local, id, None, None, 0, after);
                retired = Some(id);
            }
            E::Copy { .. } | E::Project { .. } | E::Move { .. } | E::Return(_) => (),
        }
        assert_eq!(
            self.ordinal,
            self.actual.len(),
            "unexpected issued primitive at {:?}",
            self.site
        );
        assert_eq!(self.live, memory(post));
        retired
    }
}

fn copy_write(
    module: &ir::SequenceModule,
    step: &ByteSequenceStep,
) -> Option<(usize, PackedSequenceCopy)> {
    let packed_scalar = |dest: usize, value: Value| {
        let LocalKind::Value(shape) = module.functions[module.entry].locals[dest].kind else {
            panic!("non-copy destination")
        };
        (
            dest,
            PackedSequenceCopy {
                shape,
                bytes: bytes(&value),
            },
        )
    };
    use ByteSequenceEvent as E;
    match &step.event {
        E::Copy { dest, value } | E::Project { dest, value, .. } | E::At { dest, value, .. } => {
            Some((*dest, value.clone()))
        }
        E::Reserve { success, .. } | E::Push { success, .. } => {
            let instruction =
                &module.functions[module.entry].blocks[step.site.block].ops[step.site.op.unwrap()];
            let dest = match instruction {
                ir::Op::ReserveTo { success, .. } | ir::Op::Push { success, .. } => *success,
                _ => panic!("not status operation"),
            };
            Some(packed_scalar(dest, Value::Bool(*success)))
        }
        E::Len { dest, length, .. } => Some(packed_scalar(*dest, Value::U64(*length))),
        _ => None,
    }
}

fn compare_decoded(
    module: &ir::SequenceModule,
    source: &[ByteSequenceStep],
    frame: &TypedSampleFixtureFrame,
    actual: &TypedSampleFixtureObservation,
) {
    assert_eq!(actual.boundaries.len(), source.len());
    let mut previous_live = Vec::new();
    let mut copies = BTreeMap::<usize, PackedSequenceCopy>::new();
    let mut previous_count = 0;
    let mut retired = Vec::new();
    let mut observed_sites = BTreeSet::new();
    for (step, boundary) in source.iter().zip(&actual.boundaries) {
        assert!(frame.markers.contains(&boundary.site));
        assert!(observed_sites.insert((boundary.site.block, boundary.site.instruction)));
        assert_eq!(
            (
                usize::from(boundary.site.block),
                boundary.site.instruction.map(usize::from)
            ),
            (step.site.block, step.site.op)
        );
        assert_eq!(boundary.owners, bindings(module, &step.live));
        assert_eq!(boundary.live, memory(&step.live));
        let destination = copy_write(module, step).map(|(local, value)| {
            copies.insert(local, value);
            local
        });
        let observed_copies: Vec<_> = copies
            .iter()
            .map(|(&local, value)| TypedSampleCopyObservation {
                local: local.try_into().unwrap(),
                shape: value.shape.try_into().unwrap(),
                bytes: value.bytes.clone(),
                freshly_written: vec![destination == Some(local); value.bytes.len()],
            })
            .collect();
        assert_eq!(
            boundary.copies, observed_copies,
            "actual copy frame differs at {:?}",
            step.site
        );
        let group = Group {
            site: step.site,
            actual: &actual.events[previous_count..boundary.primitive_count],
            frame,
            owners: bindings(module, &previous_live),
            live: memory(&previous_live),
            ordinal: 0,
        };
        if let Some(id) = group.compare(&step.event, &step.live) {
            retired.push(id);
        }
        previous_count = boundary.primitive_count;
        previous_live = step.live.clone();
    }
    assert_eq!(previous_count, actual.events.len());
    assert_eq!(retired, actual.retired);
    assert!(previous_live.is_empty());
}

fn response(input: A) -> R {
    match input {
        A::Available => R::Available,
        A::Denied => R::Denied,
    }
}

#[test]
fn exact_typed_sample_source_byte_graph_and_decoded_machine_agree() {
    let module = lower(SAMPLE);
    let proof = verify_sequence_module(&module).unwrap();
    let typed = prepare_native_sequence_layout(&proof).unwrap();
    let graph = lower_byte_sequence_graph(&typed).unwrap();
    let plan = prepare_typed_machine_layout(&graph).unwrap();
    let fixture = prepare_fixture(&plan).unwrap();
    assert_descriptor(&plan, &fixture.frame);
    for schedule in (0u8..8)
        .map(|mask| {
            std::array::from_fn::<_, 3, _>(|i| {
                if mask & (1 << i) == 0 {
                    A::Denied
                } else {
                    A::Available
                }
            })
        })
        .map(|s| s.to_vec())
        .chain(std::iter::once(vec![A::Denied]))
    {
        let logical: Vec<_> = schedule.iter().copied().map(response).collect();
        let source = run_module(&module, &logical, ir::MAX_WORK as u64).unwrap();
        let ModuleCompletion::Returned(Some(Value::U8(status))) = source.completion else {
            panic!("source not complete")
        };
        let expected = if logical[0] == R::Denied {
            20
        } else if logical[2] == R::Denied {
            21
        } else {
            42
        };
        assert_eq!(status, expected);
        assert!(source.live.is_empty());
        let steps = source_steps(&module, &source);
        let byte_model = evaluate_byte_sequence_graph(&graph, &logical);
        assert_eq!(
            byte_model.completion,
            ByteSequenceCompletion::Returned(status)
        );
        assert_eq!(byte_model.steps, steps);
        assert!(byte_model.live.is_empty());
        assert_eq!(byte_model.responses_consumed, source.reserves_consumed);
        assert_eq!(
            byte_model.unused_responses,
            schedule.len() - source.reserves_consumed
        );
        let actual = fixture.observe(&schedule).unwrap();
        assert_eq!(actual.elf.exit_arg, u64::from(status));
        assert_eq!(actual.allocations_consumed, source.reserves_consumed);
        assert_eq!(
            actual.unused_allocations,
            schedule.len() - source.reserves_consumed
        );
        compare_decoded(&module, &steps, &fixture.frame, &actual);
    }
}

#[test]
fn typed_sample_rejects_missing_excess_responses_and_changed_markers() {
    let module = lower(SAMPLE);
    let proof = verify_sequence_module(&module).unwrap();
    let typed = prepare_native_sequence_layout(&proof).unwrap();
    let graph = lower_byte_sequence_graph(&typed).unwrap();
    let plan = prepare_typed_machine_layout(&graph).unwrap();
    let fixture = prepare_fixture(&plan).unwrap();
    for schedule in [&[][..], &[A::Available][..], &[A::Available, A::Denied][..]] {
        let error = fixture.observe(schedule).unwrap_err();
        assert!(
            error.contains("allocation schedule exhausted"),
            "unexpected missing schedule error: {error}"
        );
    }
    assert!(
        fixture
            .observe(&[A::Available; 4])
            .unwrap_err()
            .contains("outside sealed bound")
    );
    assert!(
        model_closed_typed_sample_fixture_elf(
            &fixture.bytes,
            FUEL,
            &fixture.frame,
            &[A::Available; 4]
        )
        .unwrap_err()
        .contains("exceeds fixed budget")
    );
    let schedule = [A::Available; 3];
    let actual = fixture.observe(&schedule).unwrap();
    let first = actual.boundaries.first().unwrap().site;
    let mut changed = fixture.frame.clone();
    changed
        .markers
        .iter_mut()
        .find(|marker| **marker == first)
        .unwrap()
        .value = u64::MAX;
    fixture.check_bytes().unwrap();
    let error = model_closed_typed_sample_fixture_elf(&fixture.bytes, FUEL, &changed, &schedule)
        .unwrap_err();
    assert!(
        error.contains("marker value/identity mismatch"),
        "unexpected marker rejection: {error}"
    );
    fixture.check_bytes().unwrap();
}

#[test]
fn private_fixture_exact_source_binding_rejects_different_nominal_or_value() {
    for changed in [
        SAMPLE.replace("Sample", "Other"),
        SAMPLE.replace("18446744073709551615", "1"),
    ] {
        let module = lower(&changed);
        let proof = verify_sequence_module(&module).unwrap();
        let typed = prepare_native_sequence_layout(&proof).unwrap();
        let graph = lower_byte_sequence_graph(&typed).unwrap();
        let plan = prepare_typed_machine_layout(&graph).unwrap();
        assert!(prepare_fixture(&plan).is_err());
    }
}
