//! Independent generic typed graph comparison. Only the private decoded model is
//! exercised: no native child, source-visible build or artifact publication.
use super::{FUEL, prepare_model_fixture};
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
    TypedGraphFixtureFrame, TypedGraphFixtureObservation, TypedGraphShape, TypedSampleCopy,
    TypedSampleCopyObservation, TypedSampleOwner, TypedSampleOwnerBinding,
    TypedSamplePrimitiveObservation, model_closed_typed_graph_elf,
};
use std::collections::{BTreeMap, BTreeSet};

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

// The expected byte-primitive group is derived from source pre/post state
// and the fixed ABI contract. Intermediate byte prefixes are expected only
// within a successful full element push; no partial source event is invented.
struct Group<'a> {
    site: SequenceSite,
    actual: &'a [TypedSamplePrimitiveObservation],
    frame: &'a TypedGraphFixtureFrame,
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
    frame: &TypedGraphFixtureFrame,
    actual: &TypedGraphFixtureObservation,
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
        compare_decoded(&module, &steps, &fixture.frame, &actual);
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
    compare_decoded(&module, &steps, &fixture.frame, &actual);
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
