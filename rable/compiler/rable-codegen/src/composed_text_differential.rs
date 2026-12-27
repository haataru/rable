//! Independent source/byte/decoded Text comparison and fixed-corpus tests.
//! No process execution or publication authority.
#[cfg(test)]
use super::{PreparedFixture, prepare_fixture};
use rable_logic::{
    ByteSequenceEvent as B, ComposedByteEvent as E, ComposedByteOwner, ComposedByteReturn,
    ComposedByteStep, PackedSequenceCopy, SequenceByteSnapshot, SequenceModuleSite, SequenceSite,
    TextConversionKind as K, TypedByteOwnerSnapshot,
};
#[cfg(test)]
use rable_logic::{
    ComposedByteCompletion, PreparedComposedTextMachineLayout, SequenceByteError,
    evaluate_composed_text_graph, prepare_composed_byte_graph, prepare_composed_text_graph,
    prepare_composed_text_machine_layout, verify_sequence_module,
};
use rable_mir::Ty;
use rable_mir::owned_sequence::{self as ir, CallDest, LocalKind, OwnerFlavor, Value};
#[cfg(test)]
use rable_semantics::owned_sequence_reference::{Incomplete, ModuleCompletion, run_module};
use rable_semantics::{
    ComposedTypedCopyBinding, ResourceFixtureAllocation as A, ResourceFixturePrimitive as P,
    ResourceFixtureSnapshot, ResourceGraphEvent, ResourceGraphValue, TextTypedEvent,
    TextTypedFixtureFrame, TextTypedFixturePlan, TextTypedFlavor, TextTypedObservation,
    TextTypedOwnerBinding, TextTypedPhase, TypedSampleCopyObservation,
    owned_sequence_reference::{
        Event, ModuleArgument, ModuleEvent, ModuleResult, ModuleSite, ModuleSnapshot, Snapshot,
        TextConversionKind, TypedValue,
    },
    resource_reference::ReserveResponse as R,
};
use std::collections::{BTreeMap, BTreeSet};
type Result<T> = std::result::Result<T, String>;
macro_rules! need {
    ($cond:expr) => {
        if !$cond {
            return Err(format!(
                "text typed mismatch line {}: {}",
                line!(),
                stringify!($cond)
            ));
        }
    };
}
macro_rules! same {
    ($a:expr,$b:expr) => {
        if (&$a) != (&$b) {
            return Err(format!(
                "text typed mismatch line {}: {} != {}",
                line!(),
                stringify!($a),
                stringify!($b)
            ));
        }
    };
}
fn narrow(n: usize) -> Result<u16> {
    u16::try_from(n).map_err(|_| "numeric source role outside bound".into())
}
fn identity(n: u64) -> Result<u64> {
    n.checked_add(1)
        .ok_or("normalized owner identity overflow".into())
}
// Exact independent encoding of the fixture's four scalar types, never the
// prepared graph's byte layout or the proof's event rows.
fn bytes(v: &Value) -> Result<Vec<u8>> {
    Ok(match v {
        Value::U8(v) => vec![*v],
        Value::U16(v) => v.to_le_bytes().to_vec(),
        Value::U64(v) => v.to_le_bytes().to_vec(),
        Value::Bool(v) => vec![u8::from(*v)],
        _ => return Err("unsupported text scalar".into()),
    })
}
fn copy(v: &TypedValue) -> Result<PackedSequenceCopy> {
    Ok(PackedSequenceCopy {
        shape: v.shape,
        bytes: bytes(&v.value)?,
    })
}
fn snapshot(m: &ir::SequenceModule, s: &Snapshot) -> Result<TypedByteOwnerSnapshot> {
    let width = match m.shapes.get(s.shape) {
        Some(Ty::U8) => 1,
        Some(Ty::U16) => 2,
        _ => return Err("unsupported text owner shape".into()),
    };
    Ok(TypedByteOwnerSnapshot {
        local: s.local,
        identity: s.id.generation(),
        shape: s.shape,
        flavor: s.flavor,
        byte_capacity: s
            .capacity
            .checked_mul(width)
            .ok_or("text capacity overflow")?,
        initialized: s
            .initialized
            .iter()
            .map(bytes)
            .collect::<Result<Vec<_>>>()?
            .into_iter()
            .flatten()
            .collect(),
    })
}
pub(super) fn live(m: &ir::SequenceModule, s: &[ModuleSnapshot]) -> Result<Vec<ComposedByteOwner>> {
    let mut a = s
        .iter()
        .map(|s| {
            Ok(ComposedByteOwner {
                function: s.function,
                activation: s.activation,
                owner: snapshot(m, &s.owner)?,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    a.sort_by_key(|s| (s.activation, s.function, s.owner.local));
    Ok(a)
}
fn args(m: &ir::SequenceModule, a: &[ModuleArgument]) -> Result<Vec<TypedByteOwnerSnapshot>> {
    a.iter()
        .map(|a| match a {
            ModuleArgument::Take(s) => snapshot(m, s),
            _ => Err("unsupported text argument".into()),
        })
        .collect()
}
pub(super) fn site(s: ModuleSite) -> SequenceModuleSite {
    SequenceModuleSite {
        function: s.function,
        activation: s.activation,
        site: SequenceSite {
            block: s.block,
            op: s.op,
        },
    }
}
pub(super) fn event(m: &ir::SequenceModule, e: &ModuleEvent) -> Result<E> {
    Ok(match e {
        ModuleEvent::Enter { caller, arguments } => E::Enter {
            caller: caller.map(site),
            arguments: args(m, arguments)?,
        },
        ModuleEvent::Call {
            callee,
            callee_activation,
            arguments,
            dest: CallDest::Owner(dest),
        } => E::Call {
            callee: *callee,
            callee_activation: *callee_activation,
            arguments: args(m, arguments)?,
            dest: *dest,
        },
        ModuleEvent::Return {
            caller,
            arguments,
            value,
            relation_holds,
        } => {
            need!(*relation_holds);
            E::Return {
                caller: caller.map(site),
                arguments: args(m, arguments)?,
                value: match value {
                    ModuleResult::Copy(v) => ComposedByteReturn::Copy(copy(v)?),
                    ModuleResult::Owner(o) => ComposedByteReturn::Owner(snapshot(m, o)?),
                    _ => return Err("unsupported text unit return".into()),
                },
            }
        }
        ModuleEvent::Resume {
            callee_activation,
            dest: CallDest::Owner(dest),
            value: ModuleResult::Owner(s),
        } => E::Resume {
            callee_activation: *callee_activation,
            dest: *dest,
            owner: snapshot(m, s)?,
        },
        ModuleEvent::Operation(e) => match e {
            Event::Copy { dest, value } => E::Operation(B::Copy {
                dest: *dest,
                value: copy(value)?,
            }),
            Event::Empty { owner } => E::Operation(B::Empty { owner: *owner }),
            Event::Reserve {
                owner,
                target,
                response,
                success,
            } => E::Operation(B::Reserve {
                owner: *owner,
                target: *target,
                response: *response,
                success: *success,
            }),
            Event::Push {
                owner,
                value,
                success,
            } => E::Operation(B::Push {
                owner: *owner,
                value: copy(value)?,
                success: *success,
            }),
            Event::At {
                owner,
                index,
                dest,
                value,
            } => E::Operation(B::At {
                owner: *owner,
                index: *index,
                dest: *dest,
                value: copy(value)?,
            }),
            Event::Len {
                owner,
                dest,
                length,
            } => E::Operation(B::Len {
                owner: *owner,
                dest: *dest,
                length: *length,
            }),
            Event::TextAt {
                owner,
                index,
                dest,
                value,
            } => E::TextAt {
                owner: *owner,
                index: *index,
                dest: *dest,
                value: copy(value)?,
            },
            Event::TextLen {
                owner,
                dest,
                length,
            } => E::TextLen {
                owner: *owner,
                dest: *dest,
                length: *length,
            },
            Event::TextAppend {
                dst,
                src,
                before,
                source,
                after,
                response,
                success,
            } => E::TextAppend {
                dst: *dst,
                src: *src,
                before: snapshot(m, before)?,
                source: snapshot(m, source)?,
                after: snapshot(m, after)?,
                response: *response,
                success: *success,
            },
            Event::TextConversion {
                source,
                before,
                dest,
                after,
                kind,
            } => E::TextConversion {
                source: *source,
                before: snapshot(m, before)?,
                dest: *dest,
                after: snapshot(m, after)?,
                kind: match kind {
                    TextConversionKind::IntoBytes => K::IntoBytes,
                    TextConversionKind::Utf8Ok => K::Utf8Ok,
                    TextConversionKind::Utf8Err => K::Utf8Err,
                },
            },
            Event::Move { source, dest, id } => E::Operation(B::Move {
                source: *source,
                dest: *dest,
                identity: id.generation(),
            }),
            Event::Drop { retired } => {
                let s = snapshot(m, retired)?;
                if s.flavor == OwnerFlavor::Utf8Text {
                    E::TextDrop { retired: s }
                } else {
                    E::Operation(B::Drop {
                        retired: SequenceByteSnapshot {
                            local: s.local,
                            identity: s.identity,
                            shape: s.shape,
                            byte_capacity: s.byte_capacity,
                            initialized: s.initialized,
                        },
                    })
                }
            }
            other => return Err(format!("unsupported text operation {other:?}")),
        },
        other => return Err(format!("unsupported text event {other:?}")),
    })
}
#[cfg(test)]
pub(super) fn lower(s: &str) -> ir::SequenceModule {
    ir::lower_module(&rable_syntax::parse(s).unwrap()).unwrap()
}

fn flavor(f: OwnerFlavor) -> TextTypedFlavor {
    match f {
        OwnerFlavor::Vector => TextTypedFlavor::Vector,
        OwnerFlavor::Utf8Text => TextTypedFlavor::Utf8Text,
    }
}
fn stride(module: &ir::SequenceModule, shape: usize) -> Result<usize> {
    match module.shapes.get(shape) {
        Some(Ty::Bool | Ty::U8) => Ok(1),
        Some(Ty::U16) => Ok(2),
        Some(Ty::U64) => Ok(8),
        _ => Err("fixture scalar only".into()),
    }
}
fn owner_bindings(
    module: &ir::SequenceModule,
    owners: &[ComposedByteOwner],
) -> Result<Vec<TextTypedOwnerBinding>> {
    owners
        .iter()
        .map(|o| {
            Ok(TextTypedOwnerBinding {
                activation: o.activation as u64,
                function: narrow(o.function)?,
                local: narrow(o.owner.local)?,
                shape: narrow(o.owner.shape)?,
                stride: narrow(stride(module, o.owner.shape)?)?,
                flavor: flavor(o.owner.flavor),
                id: identity(o.owner.identity)?,
            })
        })
        .collect()
}
fn memory(owners: &[ComposedByteOwner]) -> Result<Vec<ResourceFixtureSnapshot>> {
    let mut out = owners
        .iter()
        .map(|o| {
            Ok(ResourceFixtureSnapshot {
                id: identity(o.owner.identity)?,
                capacity: o.owner.byte_capacity,
                bytes: o.owner.initialized.clone(),
            })
        })
        .collect::<Result<Vec<_>>>()?;
    out.sort_by_key(|o| o.id);
    Ok(out)
}
struct Group<'a, 'b> {
    step: &'a ComposedByteStep,
    frame: &'a TextTypedFixtureFrame,
    owners: Vec<TextTypedOwnerBinding>,
    live: Vec<ResourceFixtureSnapshot>,
    ordinal: usize,
    decoded: &'b mut std::slice::Iter<'a, TextTypedEvent>,
    resource: &'b mut Vec<ResourceGraphEvent>,
}
impl Group<'_, '_> {
    fn owner(&self, local: usize) -> Result<TextTypedOwnerBinding> {
        self.owners
            .iter()
            .find(|o| {
                o.activation == self.step.site.activation as u64
                    && usize::from(o.function) == self.step.site.function
                    && usize::from(o.local) == local
            })
            .copied()
            .ok_or("expected exact active owner absent".into())
    }
    fn state(&self, id: u64) -> Result<&ResourceFixtureSnapshot> {
        self.live
            .iter()
            .find(|s| s.id == id)
            .ok_or("expected live map absent".into())
    }
    #[allow(
        clippy::too_many_arguments,
        reason = "Specify every expected primitive observation independently"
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
    ) -> Result<()> {
        let Some(TextTypedEvent::Primitive(actual)) = self.decoded.next() else {
            return Err("missing expected primitive".into());
        };
        let site = &actual.site;
        need!(self.frame.primitives.contains(site));
        same!(actual.activation, self.step.site.activation as u64);
        same!(usize::from(actual.function), self.step.site.function);
        same!(
            (usize::from(site.block), Some(usize::from(site.instruction))),
            (self.step.site.site.block, self.step.site.site.op)
        );
        same!(usize::from(site.ordinal), self.ordinal);
        same!(site.operation, operation);
        same!(usize::from(site.owner), local);
        same!(site.lane, lane);
        same!(actual.owner_id, id);
        same!(actual.argument, argument);
        same!(actual.result, result);
        same!(actual.owners_before, self.owners);
        same!(actual.before, self.live);
        after.sort_by_key(|s| s.id);
        same!(actual.after, after);
        self.resource.push(ResourceGraphEvent::Primitive {
            operation,
            owner: id,
            argument,
            result,
            before: self.live.clone(),
            after: after.clone(),
        });
        self.live = after;
        self.ordinal += 1;
        Ok(())
    }
    fn same(
        &mut self,
        op: P,
        local: usize,
        id: u64,
        lane: Option<u16>,
        arg: Option<u64>,
        result: i64,
    ) -> Result<()> {
        self.call(op, local, id, lane, arg, result, self.live.clone())
    }
    fn compare(mut self, event: &B) -> Result<Option<u64>> {
        let mut retired = None;
        match event {
            B::Empty { owner } => {
                need!(self.owner(*owner).is_err());
                let new = self
                    .step
                    .live
                    .iter()
                    .find(|o| {
                        o.activation == self.step.site.activation
                            && o.function == self.step.site.function
                            && o.owner.local == *owner
                    })
                    .ok_or("new active owner absent")?;
                same!(new.owner.byte_capacity, 0);
                need!(new.owner.initialized.is_empty());
                let id = identity(new.owner.identity)?;
                let mut after = self.live.clone();
                after.push(ResourceFixtureSnapshot {
                    id,
                    capacity: 0,
                    bytes: vec![],
                });
                self.call(P::New, *owner, id, None, Some(0), id as i64, after)?;
            }
            B::Reserve {
                owner,
                target,
                response,
                success,
            } => {
                let binding = self.owner(*owner)?;
                let id = binding.id;
                let cap = self.state(id)?.capacity;
                let target = target
                    .checked_mul(u64::from(binding.stride))
                    .ok_or("reserve width overflow")?;
                self.same(P::Cap, *owner, id, None, None, cap as i64)?;
                match response {
                    None => need!(*success && target <= cap),
                    Some(r) => {
                        need!(target > cap);
                        same!(*success, *r == R::Available);
                        let mut after = self.live.clone();
                        if *success {
                            after
                                .iter_mut()
                                .find(|s| s.id == id)
                                .ok_or("expected reserve map absent")?
                                .capacity = target;
                        }
                        self.call(
                            P::Grow,
                            *owner,
                            id,
                            None,
                            Some(target),
                            if *success { 0 } else { -7 },
                            after,
                        )?;
                    }
                }
            }
            B::Push {
                owner,
                value,
                success,
            } => {
                let o = self.owner(*owner)?;
                let id = o.id;
                same!(usize::from(o.shape), value.shape);
                same!(usize::from(o.stride), value.bytes.len());
                let cap = self.state(id)?.capacity;
                let len = self.state(id)?.bytes.len();
                self.same(P::Cap, *owner, id, None, None, cap as i64)?;
                self.same(P::Len, *owner, id, None, None, len as i64)?;
                same!(*success, len + value.bytes.len() <= cap as usize);
                if *success {
                    for (lane, byte) in value.bytes.iter().copied().enumerate() {
                        let mut after = self.live.clone();
                        after
                            .iter_mut()
                            .find(|s| s.id == id)
                            .ok_or("expected push map absent")?
                            .bytes
                            .push(byte);
                        self.call(
                            P::Push,
                            *owner,
                            id,
                            Some(narrow(lane)?),
                            Some(u64::from(byte)),
                            0,
                            after,
                        )?;
                    }
                }
            }
            B::At {
                owner,
                index,
                value,
                ..
            } => {
                let o = self.owner(*owner)?;
                let id = o.id;
                same!(usize::from(o.shape), value.shape);
                same!(usize::from(o.stride), value.bytes.len());
                let len = self.state(id)?.bytes.len();
                let start = usize::try_from(*index)
                    .ok()
                    .and_then(|i| i.checked_mul(value.bytes.len()))
                    .ok_or("expected read offset overflow")?;
                let end = start
                    .checked_add(value.bytes.len())
                    .ok_or("expected read extent overflow")?;
                same!(
                    self.state(id)?.bytes.get(start..end),
                    Some(value.bytes.as_slice())
                );
                self.same(P::Len, *owner, id, None, None, len as i64)?;
                for (lane, byte) in value.bytes.iter().copied().enumerate() {
                    self.same(
                        P::Read,
                        *owner,
                        id,
                        Some(narrow(lane)?),
                        Some((start + lane) as u64),
                        i64::from(byte),
                    )?;
                }
            }
            B::Len { owner, length, .. } => {
                let o = self.owner(*owner)?;
                let len = self.state(o.id)?.bytes.len();
                same!(
                    len as u64,
                    length
                        .checked_mul(u64::from(o.stride))
                        .ok_or("length extent overflow")?
                );
                self.same(P::Len, *owner, o.id, None, None, len as i64)?;
            }
            B::Drop { retired: old } => {
                let o = self.owner(old.local)?;
                let id = o.id;
                same!(id, identity(old.identity)?);
                same!(self.state(id)?.capacity, old.byte_capacity);
                same!(self.state(id)?.bytes, old.initialized);
                let after = self.live.iter().filter(|s| s.id != id).cloned().collect();
                self.call(P::Release, old.local, id, None, None, 0, after)?;
                retired = Some(id);
            }
            B::Copy { .. } | B::Project { .. } | B::Move { .. } => (),
            B::Return(_) => return Err("unexpected scalar local return".into()),
        }
        same!(self.live, memory(&self.step.live)?);
        Ok(retired)
    }
}
fn copy_write(
    module: &ir::SequenceModule,
    step: &ComposedByteStep,
    event: &B,
) -> Result<Option<(usize, PackedSequenceCopy)>> {
    let f = module
        .functions
        .get(step.site.function)
        .ok_or("text source function absent")?;
    let scalar = |dest: usize, value: Value| -> Result<(usize, PackedSequenceCopy)> {
        let Some(LocalKind::Value(shape)) = f.locals.get(dest).map(|d| d.kind) else {
            return Err("expected Copy role absent".into());
        };
        Ok((dest, copy(&TypedValue { shape, value })?))
    };
    Ok(match event {
        B::Copy { dest, value } | B::Project { dest, value, .. } | B::At { dest, value, .. } => {
            Some((*dest, value.clone()))
        }
        B::Reserve { success, .. } | B::Push { success, .. } => {
            let dest = match f
                .blocks
                .get(step.site.site.block)
                .and_then(|block| block.ops.get(step.site.site.op?))
                .ok_or("local op site absent")?
            {
                ir::Op::ReserveTo { success, .. } | ir::Op::Push { success, .. } => *success,
                _ => return Err("expected success local op absent".into()),
            };
            Some(scalar(dest, Value::Bool(*success))?)
        }
        B::Len { dest, length, .. } => Some(scalar(*dest, Value::U64(*length))?),
        _ => None,
    })
}
pub(super) fn compare_decoded(
    module: &ir::SequenceModule,
    source: &[ComposedByteStep],
    descriptor: &TextTypedFixturePlan,
    actual: &TextTypedObservation,
) -> Result<()> {
    compare_decoded_with_append(module, source, descriptor, actual, None)
}
pub(super) fn compare_decoded_with_append(
    module: &ir::SequenceModule,
    source: &[ComposedByteStep],
    descriptor: &TextTypedFixturePlan,
    actual: &TextTypedObservation,
    append: Option<&[rable_semantics::TextAppendObservation]>,
) -> Result<()> {
    let mut append = append.map(|a| a.iter());
    let mut decoded = actual.events.iter();
    let mut resource = vec![];
    let mut previous_live = Vec::new();
    let mut copies = BTreeMap::<(u64, u16, u16), PackedSequenceCopy>::new();
    let mut retired = vec![];
    let mut seen = BTreeSet::new();
    for step in source {
        let function = narrow(step.site.function)?;
        let activation = step.site.activation as u64;
        let frame = descriptor
            .frames
            .iter()
            .find(|f| f.function == function)
            .ok_or("expected decoded frame absent")?;
        let mut destination = None;
        let phase = match &step.event {
            E::Enter { arguments, .. } => {
                need!(!copies.keys().any(|(a, _, _)| *a == activation));
                resource.push(ResourceGraphEvent::Enter {
                    activation,
                    function,
                    arguments: arguments
                        .iter()
                        .map(|a| Ok(ResourceGraphValue::Owner(identity(a.identity)?)))
                        .collect::<Result<Vec<_>>>()?,
                    state: memory(&step.live)?,
                });
                TextTypedPhase::Enter
            }
            E::Operation(event) => {
                let group = Group {
                    step,
                    frame,
                    owners: owner_bindings(module, &previous_live)?,
                    live: memory(&previous_live)?,
                    ordinal: 0,
                    decoded: &mut decoded,
                    resource: &mut resource,
                };
                if let Some(id) = group.compare(event)? {
                    retired.push(id);
                }
                if let Some((local, value)) = copy_write(module, step, event)? {
                    let key = (activation, function, narrow(local)?);
                    copies.insert(key, value);
                    destination = Some(key);
                }
                TextTypedPhase::Local
            }
            E::Mutation(_) => {
                return Err("mutation event outside native text profile".into());
            }
            E::ScopedEnter { .. }
            | E::ScopedCall { .. }
            | E::ScopedReturn { .. }
            | E::ScopedResume { .. }
            | E::LoanStart { .. }
            | E::LoanEnd { .. } => {
                return Err("scoped event outside private native text profile".into());
            }
            E::Call { .. } => TextTypedPhase::Call,
            E::Return { .. } => TextTypedPhase::Return,
            E::Resume { .. } => TextTypedPhase::Resume,
            E::TextLen {
                owner,
                dest,
                length,
            } => {
                need!(
                    previous_live
                        .iter()
                        .any(|o| o.activation == step.site.activation
                            && o.function == step.site.function
                            && o.owner.local == *owner
                            && o.owner.flavor == OwnerFlavor::Utf8Text)
                );
                let event = B::Len {
                    owner: *owner,
                    dest: *dest,
                    length: *length,
                };
                let group = Group {
                    step,
                    frame,
                    owners: owner_bindings(module, &previous_live)?,
                    live: memory(&previous_live)?,
                    ordinal: 0,
                    decoded: &mut decoded,
                    resource: &mut resource,
                };
                need!(group.compare(&event)?.is_none());
                let (local, value) =
                    copy_write(module, step, &event)?.ok_or("text len Copy destination")?;
                let key = (activation, function, narrow(local)?);
                copies.insert(key, value);
                destination = Some(key);
                TextTypedPhase::Local
            }
            E::TextAppend {
                dst,
                src,
                before,
                source,
                after,
                response,
                success,
            } => {
                use rable_semantics::{
                    TextAppendAllocation as Allocation, TextAppendRoute as Route,
                };
                let a = append
                    .as_mut()
                    .and_then(Iterator::next)
                    .ok_or("append decoded observation absent")?;
                let mut group = Group {
                    step,
                    frame,
                    owners: owner_bindings(module, &previous_live)?,
                    live: memory(&previous_live)?,
                    ordinal: 0,
                    decoded: &mut decoded,
                    resource: &mut resource,
                };
                let db = group.owner(*dst)?;
                let sb = group.owner(*src)?;
                group.same(
                    P::Len,
                    *dst,
                    db.id,
                    None,
                    None,
                    before.initialized.len() as i64,
                )?;
                group.same(
                    P::Len,
                    *src,
                    sb.id,
                    None,
                    None,
                    source.initialized.len() as i64,
                )?;
                same!(
                    (a.site.function, a.site.block, Some(a.site.op)),
                    (
                        function,
                        narrow(step.site.site.block)?,
                        step.site.site.op.map(narrow).transpose()?
                    )
                );
                same!(
                    (a.destination.activation, a.source.activation),
                    (activation, activation)
                );
                same!((a.destination.id, a.source.id), (db.id, sb.id));
                same!(
                    (a.site.dst_local, a.site.src_local),
                    (narrow(*dst)?, narrow(*src)?)
                );
                same!(
                    (a.destination.shape, a.source.shape),
                    (narrow(before.shape)?, narrow(source.shape)?)
                );
                same!(a.before, memory(&previous_live)?);
                same!(a.after, memory(&step.live)?);
                same!(a.success, u8::from(*success));
                same!(
                    a.after
                        .iter()
                        .find(|h| h.id == db.id)
                        .map(|h| (&h.bytes, h.capacity)),
                    Some((&after.initialized, after.byte_capacity))
                );
                let needed = before.initialized.len() + source.initialized.len();
                match (&a.route, needed <= 64) {
                    (Route::BoundRefusal, false) => {
                        need!(response.is_none() && !*success);
                    }
                    (
                        Route::Runtime {
                            allocation, reply, ..
                        },
                        true,
                    ) => {
                        same!(
                            *allocation,
                            response.map(|r| match r {
                                R::Available => Allocation::Available,
                                R::Denied => Allocation::Denied,
                            })
                        );
                        same!(*reply, if *success { 0 } else { -7 });
                    }
                    _ => return Err("text append route differs from source bound".into()),
                }
                let f = &module.functions[step.site.function];
                let Some(ir::Op::TextAppend {
                    success: dst_bool, ..
                }) = step
                    .site
                    .site
                    .op
                    .and_then(|i| f.blocks[step.site.site.block].ops.get(i))
                else {
                    return Err("source append result role absent".into());
                };
                same!(a.site.success_local, narrow(*dst_bool)?);
                let Some(LocalKind::Value(shape)) = f.locals.get(*dst_bool).map(|l| l.kind) else {
                    return Err("append result Copy role absent".into());
                };
                let key = (activation, function, narrow(*dst_bool)?);
                copies.insert(
                    key,
                    copy(&TypedValue {
                        shape,
                        value: Value::Bool(*success),
                    })?,
                );
                destination = Some(key);
                TextTypedPhase::Local
            }
            E::TextAt {
                owner,
                index,
                dest,
                value,
            } => {
                need!(
                    previous_live
                        .iter()
                        .any(|o| o.activation == step.site.activation
                            && o.function == step.site.function
                            && o.owner.local == *owner
                            && o.owner.flavor == OwnerFlavor::Utf8Text)
                );
                let event = B::At {
                    owner: *owner,
                    index: *index,
                    dest: *dest,
                    value: value.clone(),
                };
                let group = Group {
                    step,
                    frame,
                    owners: owner_bindings(module, &previous_live)?,
                    live: memory(&previous_live)?,
                    ordinal: 0,
                    decoded: &mut decoded,
                    resource: &mut resource,
                };
                need!(group.compare(&event)?.is_none());
                let key = (activation, function, narrow(*dest)?);
                copies.insert(key, value.clone());
                destination = Some(key);
                TextTypedPhase::Local
            }
            E::TextDrop { retired: old } => {
                need!(old.flavor == OwnerFlavor::Utf8Text);
                let event = B::Drop {
                    retired: SequenceByteSnapshot {
                        local: old.local,
                        identity: old.identity,
                        shape: old.shape,
                        byte_capacity: old.byte_capacity,
                        initialized: old.initialized.clone(),
                    },
                };
                let group = Group {
                    step,
                    frame,
                    owners: owner_bindings(module, &previous_live)?,
                    live: memory(&previous_live)?,
                    ordinal: 0,
                    decoded: &mut decoded,
                    resource: &mut resource,
                };
                retired.push(group.compare(&event)?.ok_or("text release absent")?);
                TextTypedPhase::Local
            }
            E::TextConversion {
                source: local,
                before,
                dest,
                after,
                kind,
            } => {
                same!(
                    (
                        before.identity,
                        before.shape,
                        before.byte_capacity,
                        &before.initialized
                    ),
                    (
                        after.identity,
                        after.shape,
                        after.byte_capacity,
                        &after.initialized
                    )
                );
                same!((before.local, after.local), (*local, *dest));
                let source_owner = previous_live
                    .iter()
                    .find(|o| {
                        o.activation == step.site.activation
                            && o.function == step.site.function
                            && o.owner.local == *local
                    })
                    .ok_or("conversion source absent")?;
                same!(&source_owner.owner, before);
                let mut expected_live = previous_live.clone();
                let old = expected_live
                    .iter_mut()
                    .find(|o| {
                        o.activation == step.site.activation
                            && o.function == step.site.function
                            && o.owner.local == *local
                    })
                    .ok_or("conversion source absent")?;
                old.owner = after.clone();
                expected_live.sort_by_key(|o| (o.activation, o.function, o.owner.local));
                same!(expected_live, step.live);
                if *kind == K::IntoBytes {
                    same!(
                        (before.flavor, after.flavor),
                        (OwnerFlavor::Utf8Text, OwnerFlavor::Vector)
                    );
                    TextTypedPhase::IntoBytes
                } else {
                    let valid = std::str::from_utf8(&before.initialized).is_ok();
                    same!(valid, *kind == K::Utf8Ok);
                    same!(
                        (before.flavor, after.flavor),
                        (
                            OwnerFlavor::Vector,
                            if valid {
                                OwnerFlavor::Utf8Text
                            } else {
                                OwnerFlavor::Vector
                            }
                        )
                    );
                    let Some(TextTypedEvent::Boundary(validate)) = decoded.next() else {
                        return Err("missing validation boundary".into());
                    };
                    same!(
                        (validate.activation, validate.function),
                        (activation, function)
                    );
                    same!(
                        (
                            usize::from(validate.site.block),
                            validate.site.op,
                            validate.site.phase
                        ),
                        (step.site.site.block, None, TextTypedPhase::Utf8Validate)
                    );
                    need!(
                        frame.markers.contains(&validate.site)
                            && seen.insert((activation, validate.site.value))
                    );
                    same!(validate.owners, owner_bindings(module, &previous_live)?);
                    same!(validate.live, memory(&previous_live)?);
                    same!(validate.resource_event_count, resource.len());
                    let known_copies = copies
                        .iter()
                        .map(|(&(a, f, local), value)| {
                            Ok(ComposedTypedCopyBinding {
                                activation: a,
                                function: f,
                                copy: TypedSampleCopyObservation {
                                    local,
                                    shape: narrow(value.shape)?,
                                    bytes: value.bytes.clone(),
                                    freshly_written: vec![false; value.bytes.len()],
                                },
                            })
                        })
                        .collect::<Result<Vec<_>>>()?;
                    same!(validate.copies, known_copies);
                    let Some(TextTypedEvent::Utf8(actual)) = decoded.next() else {
                        return Err("missing actual UTF8 helper event".into());
                    };
                    same!((actual.activation, actual.function), (activation, function));
                    need!(frame.utf8_calls.contains(&actual.site));
                    same!(
                        (
                            usize::from(actual.site.block),
                            usize::from(actual.site.source)
                        ),
                        (step.site.site.block, *local)
                    );
                    same!(actual.owner_id, identity(before.identity)?);
                    same!(actual.result, u8::from(valid));
                    same!(
                        actual.owners_before,
                        owner_bindings(module, &previous_live)?
                    );
                    same!(actual.before, memory(&previous_live)?);
                    same!(actual.before, actual.after);
                    if valid {
                        TextTypedPhase::Utf8Ok
                    } else {
                        TextTypedPhase::Utf8Err
                    }
                }
            }
        };
        let Some(TextTypedEvent::Boundary(actual)) = decoded.next() else {
            return Err("missing exact source marker boundary".into());
        };
        same!(actual.activation, activation);
        same!(actual.function, function);
        need!(frame.markers.contains(&actual.site));
        same!(
            (
                usize::from(actual.site.block),
                actual.site.op.map(usize::from),
                actual.site.phase
            ),
            (step.site.site.block, step.site.site.op, phase)
        );
        need!(seen.insert((activation, actual.site.value)));
        same!(actual.owners, owner_bindings(module, &step.live)?);
        same!(actual.live, memory(&step.live)?);
        same!(actual.resource_event_count, resource.len());
        let expected_copies = copies
            .iter()
            .map(|(&(a, f, local), value)| {
                Ok(ComposedTypedCopyBinding {
                    activation: a,
                    function: f,
                    copy: TypedSampleCopyObservation {
                        local,
                        shape: narrow(value.shape)?,
                        bytes: value.bytes.clone(),
                        freshly_written: vec![
                            destination == Some((a, f, local));
                            value.bytes.len()
                        ],
                    },
                })
            })
            .collect::<Result<Vec<_>>>()?;
        same!(actual.copies, expected_copies);
        if let E::Return { value, .. } = &step.event {
            let result = match value {
                ComposedByteReturn::Unit => {
                    return Err("unit return outside private native text profile".into());
                }
                ComposedByteReturn::Owner(o) => ResourceGraphValue::Owner(identity(o.identity)?),
                ComposedByteReturn::Copy(v) => {
                    let [byte] = v.bytes.as_slice() else {
                        return Err("expected exact scalar u8 return".into());
                    };
                    ResourceGraphValue::Scalar(u64::from(*byte))
                }
            };
            resource.push(ResourceGraphEvent::Return {
                activation,
                function,
                result,
                state: memory(&step.live)?,
            });
            copies.retain(|(a, _, _), _| *a != activation);
        }
        previous_live = step.live.clone();
    }
    need!(decoded.next().is_none());
    need!(append.as_mut().is_none_or(|a| a.next().is_none()));
    need!(copies.is_empty() && previous_live.is_empty());
    same!(actual.resource_events, resource);
    same!(actual.retired, retired);
    Ok(())
}

pub(super) fn schedules(k: usize) -> impl Iterator<Item = Vec<A>> {
    (0..(1usize << k)).map(move |mask| {
        (0..k)
            .map(|i| {
                if mask & (1 << i) == 0 {
                    A::Denied
                } else {
                    A::Available
                }
            })
            .collect()
    })
}
pub(super) fn exhausted(e: &str) -> bool {
    const EXPECTED: &str = "resource fixture allocation schedule exhausted (inconclusive)";
    e == EXPECTED
        || e.strip_prefix(EXPECTED)
            .and_then(|e| e.strip_prefix(" at 0x"))
            .and_then(|e| e.strip_suffix(" (Syscall)"))
            .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit()))
}
#[cfg(test)]
fn compare_one(
    fixture: &PreparedFixture<'_, '_>,
    plan: &PreparedComposedTextMachineLayout<'_>,
    schedule: &[A],
) -> Option<(u8, usize, Vec<ComposedByteStep>)> {
    let module = plan.graph().verified_module().module();
    let logical = schedule
        .iter()
        .map(|a| match a {
            A::Available => R::Available,
            A::Denied => R::Denied,
        })
        .collect::<Vec<_>>();
    let source = run_module(module, &logical, ir::MAX_WORK as u64).unwrap();
    let expected = source
        .steps
        .iter()
        .map(|s| ComposedByteStep {
            site: site(s.site),
            event: event(module, &s.event).unwrap(),
            live: live(module, &s.live).unwrap(),
        })
        .collect::<Vec<_>>();
    let byte = evaluate_composed_text_graph(plan.graph(), &logical);
    assert_eq!(expected, byte.steps, "source vs byte history {schedule:?}");
    assert_eq!(byte.live, live(module, &source.live).unwrap());
    assert_eq!(byte.responses_consumed, source.reserves_consumed);
    assert_eq!(
        byte.unused_responses,
        schedule.len() - source.reserves_consumed
    );
    match source.completion {
        ModuleCompletion::Returned(Some(Value::U8(status))) => {
            assert_eq!(byte.completion, ComposedByteCompletion::Returned(status));
            assert!(byte.live.is_empty());
            let actual = fixture.observe(schedule).unwrap();
            assert_eq!(
                (actual.elf.exit, actual.elf.exit_arg),
                (status, u64::from(status))
            );
            assert_eq!(actual.allocations_consumed, source.reserves_consumed);
            assert_eq!(
                actual.unused_allocations,
                schedule.len() - source.reserves_consumed
            );
            compare_decoded(module, &expected, &fixture.descriptor, &actual).unwrap();
            Some((status, source.reserves_consumed, expected))
        }
        ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse) => {
            assert_eq!(source.reserves_consumed, schedule.len());
            assert!(matches!(
                byte.completion,
                ComposedByteCompletion::Stopped {
                    error: SequenceByteError::MissingResponse,
                    ..
                }
            ));
            let e = fixture.observe(schedule).unwrap_err();
            assert!(exhausted(&e), "unexpected decoded exhaustion failure: {e}");
            None
        }
        other => panic!("fixture source nonordinary: {other:?}"),
    }
}
pub(super) fn check_descriptor(
    plan: &dyn super::MachineView<'_>,
    d: &TextTypedFixturePlan,
) -> Result<()> {
    use rable_logic::{
        TextMachineConversion as Conversion, TextMachinePhase as Phase, TextMachineRole as Role,
    };
    use rable_semantics::{TextTypedAbi, TextTypedConversion, TextTypedConversionSite};
    same!(d.entry, plan.entry());
    same!(
        usize::from(d.max_growth_responses),
        plan.max_growth_responses()
    );
    same!(d.event_bound, plan.event_bound());
    same!(d.max_depth, plan.max_depth());
    same!(d.max_activations, plan.max_activations());
    let module = plan.graph().verified_module().module();
    same!(module.shapes.get(usize::from(d.byte_shape)), Some(&Ty::U8));
    // Validate the full nominal catalog directly from the source rather than
    // reusing the machine layout that produced the descriptor. This fixture
    // accepts scalar shapes only, including inactive shapes on error paths.
    same!(d.shapes.len(), module.shapes.len());
    for (i, ty) in module.shapes.iter().enumerate() {
        let declared = &d.shapes[i];
        same!(declared.shape, narrow(i)?);
        same!(usize::from(declared.width), stride(module, i)?);
        let lanes: &[u16] = if *ty == Ty::Bool { &[0] } else { &[] };
        same!(declared.bool_lanes.as_slice(), lanes);
    }
    let mut pending = vec![d.entry];
    let mut reachable = BTreeSet::new();
    while let Some(function) = pending.pop() {
        if !reachable.insert(function) {
            continue;
        }
        let frame = plan
            .frames()
            .get(usize::from(function))
            .ok_or("source frame absent")?;
        for c in frame.calls() {
            pending.push(c.callee);
        }
    }
    same!(
        d.frames.iter().map(|f| f.function).collect::<BTreeSet<_>>(),
        reachable
    );
    same!(d.frames.len(), reachable.len());
    for actual in &d.frames {
        let f = &plan.frames()[usize::from(actual.function)];
        same!(actual.slot_words as u32 * 8, f.explicit_frame_bytes());
        same!(actual.marker_slot as u32 * 8, f.marker_offset());
        for (local, s) in f.slots().iter().enumerate() {
            let local = narrow(local)?;
            let cell = narrow((s.offset() / 8) as usize)?;
            match s.role() {
                Role::Owner { owner, .. } => {
                    let role = actual
                        .owners
                        .iter()
                        .filter(|o| o.local == local)
                        .collect::<Vec<_>>();
                    let [o] = role.as_slice() else {
                        return Err("owner descriptor multiplicity".into());
                    };
                    same!(
                        (o.slot, o.shape, o.flavor, o.stride),
                        (
                            cell,
                            narrow(owner.shape)?,
                            flavor(owner.flavor),
                            narrow(stride(module, owner.shape)?)?
                        )
                    );
                }
                Role::Copy { shape, .. } => {
                    let role = actual
                        .copies
                        .iter()
                        .filter(|o| o.local == local)
                        .collect::<Vec<_>>();
                    let [o] = role.as_slice() else {
                        return Err("Copy descriptor multiplicity".into());
                    };
                    same!(
                        (o.slot, o.shape, o.width),
                        (cell, narrow(shape)?, narrow(s.width() as usize)?)
                    );
                }
            }
        }
        same!(actual.owners.len() + actual.copies.len(), f.slots().len());
        same!(
            actual.abi,
            match f.abi() {
                rable_logic::TextMachineAbi::EntryU8 => TextTypedAbi::EntryU8,
                rable_logic::TextMachineAbi::FreshOwner { owner } => TextTypedAbi::FreshOwner {
                    shape: narrow(owner.shape)?,
                    flavor: flavor(owner.flavor),
                    return_local: f.unique_return_owner_local().ok_or("return local absent")?
                },
                rable_logic::TextMachineAbi::TakeReturnOwner { owner, param } =>
                    TextTypedAbi::TakeReturnOwner {
                        shape: narrow(owner.shape)?,
                        flavor: flavor(owner.flavor),
                        param,
                        return_local: f.unique_return_owner_local().ok_or("return local absent")?
                    },
            }
        );
        let phase = |p| match p {
            Phase::Enter => TextTypedPhase::Enter,
            Phase::Local => TextTypedPhase::Local,
            Phase::Call => TextTypedPhase::Call,
            Phase::Return => TextTypedPhase::Return,
            Phase::Resume => TextTypedPhase::Resume,
            Phase::Utf8Validate => TextTypedPhase::Utf8Validate,
            Phase::Utf8Ok => TextTypedPhase::Utf8Ok,
            Phase::Utf8Err => TextTypedPhase::Utf8Err,
            Phase::IntoBytes => TextTypedPhase::IntoBytes,
        };
        same!(actual.markers.len(), f.markers().count());
        for m in f.markers() {
            need!(
                actual
                    .markers
                    .iter()
                    .any(|a| (a.block, a.op, a.phase, a.value)
                        == (m.site.block, m.site.op, phase(m.phase), m.value))
            );
        }
        same!(actual.calls.len(), f.calls().count());
        for c in f.calls() {
            need!(
                actual
                    .calls
                    .iter()
                    .any(|a| (a.block, Some(a.op), a.callee, a.take, a.dest)
                        == (c.site.block, c.site.op, c.callee, c.take, c.dest))
            );
        }
        let conversions = f
            .conversions()
            .map(|(site, c)| TextTypedConversionSite {
                block: site.block,
                op: site.op,
                conversion: match *c {
                    Conversion::IntoBytes { source, dest } => {
                        TextTypedConversion::IntoBytes { source, dest }
                    }
                    Conversion::TryFromUtf8 {
                        source,
                        ok_dest,
                        err_dest,
                        ok_block,
                        err_block,
                    } => TextTypedConversion::TryFromUtf8 {
                        source,
                        ok_dest,
                        err_dest,
                        ok_block,
                        err_block,
                    },
                },
            })
            .collect::<Vec<_>>();
        same!(actual.conversions, conversions);
        same!(
            actual.utf8_calls.len(),
            conversions
                .iter()
                .filter(|c| matches!(c.conversion, TextTypedConversion::TryFromUtf8 { .. }))
                .count()
        );
        for c in conversions {
            if let TextTypedConversion::TryFromUtf8 { source, .. } = c.conversion {
                need!(
                    actual
                        .utf8_calls
                        .iter()
                        .any(|a| (a.block, a.source) == (c.block, source))
                );
            }
        }
    }
    Ok(())
}
#[cfg(test)]
fn all(source: &str, expected_status: u8, expected_prefixes: &[(&[u8], bool)], expected_k: usize) {
    let module = lower(source);
    let proof = verify_sequence_module(&module).unwrap();
    assert!(prepare_composed_byte_graph(&proof).is_err());
    let graph = prepare_composed_text_graph(&proof).unwrap();
    let plan = prepare_composed_text_machine_layout(&graph).unwrap();
    let fixture = prepare_fixture(&plan).unwrap();
    check_descriptor(&plan, &fixture.descriptor).unwrap();
    let k = plan.max_growth_responses();
    assert_eq!(k, expected_k);
    let matched =
        super::compare::compare_all(&plan, &fixture.descriptor, |s| fixture.observe(s)).unwrap();
    assert_eq!(
        (matched.normal, matched.count, matched.growth),
        (expected_status, 1usize << k, k)
    );
    assert_eq!(
        matched.short_complete + matched.short_exhausted,
        (1usize << k) - 1
    );
    let mut complete = Vec::new();
    for schedule in schedules(k) {
        let result =
            compare_one(&fixture, &plan, &schedule).expect("all length K schedules complete");
        if schedule.iter().all(|a| *a == A::Available) {
            assert_eq!(result.0, expected_status);
            let observed = fixture.observe(&schedule).unwrap();
            let vals = observed
                .events
                .iter()
                .filter_map(|e| {
                    if let TextTypedEvent::Utf8(v) = e {
                        Some(v)
                    } else {
                        None
                    }
                })
                .collect::<Vec<_>>();
            assert_eq!(vals.len(), expected_prefixes.len());
            for (v, (bytes, valid)) in vals.iter().zip(expected_prefixes) {
                assert_eq!(v.result, u8::from(*valid));
                assert_eq!(
                    v.before
                        .iter()
                        .find(|h| h.id == v.owner_id)
                        .unwrap()
                        .bytes
                        .as_slice(),
                    *bytes
                );
                assert_eq!(v.before, v.after);
            }
            // Tamper each category on an independently produced completed history.
            let mut bad = observed.clone();
            bad.events
                .iter_mut()
                .find_map(|e| {
                    if let TextTypedEvent::Utf8(v) = e {
                        Some(v)
                    } else {
                        None
                    }
                })
                .unwrap()
                .result ^= 1;
            assert!(compare_decoded(&module, &result.2, &fixture.descriptor, &bad).is_err());
            let mut bad = observed.clone();
            bad.events
                .iter_mut()
                .find_map(|e| {
                    if let TextTypedEvent::Utf8(v) = e {
                        Some(v)
                    } else {
                        None
                    }
                })
                .unwrap()
                .owner_id += 1;
            assert!(compare_decoded(&module, &result.2, &fixture.descriptor, &bad).is_err());
            let mut bad = observed.clone();
            bad.events
                .iter_mut()
                .find_map(|e| {
                    if let TextTypedEvent::Utf8(v) = e {
                        Some(v)
                    } else {
                        None
                    }
                })
                .unwrap()
                .activation += 1;
            assert!(compare_decoded(&module, &result.2, &fixture.descriptor, &bad).is_err());
            let mut bad = observed.clone();
            bad.events
                .iter_mut()
                .find_map(|e| {
                    if let TextTypedEvent::Utf8(v) = e {
                        Some(v)
                    } else {
                        None
                    }
                })
                .unwrap()
                .after[0]
                .capacity += 1;
            assert!(compare_decoded(&module, &result.2, &fixture.descriptor, &bad).is_err());
            let mut bad = observed.clone();
            let boundary = bad
                .events
                .iter_mut()
                .find_map(|e| {
                    if let TextTypedEvent::Boundary(v) = e
                        && matches!(
                            v.site.phase,
                            TextTypedPhase::Utf8Ok | TextTypedPhase::Utf8Err
                        )
                    {
                        Some(v)
                    } else {
                        None
                    }
                })
                .unwrap();
            boundary.owners[0].flavor = match boundary.owners[0].flavor {
                TextTypedFlavor::Vector => TextTypedFlavor::Utf8Text,
                TextTypedFlavor::Utf8Text => TextTypedFlavor::Vector,
            };
            assert!(compare_decoded(&module, &result.2, &fixture.descriptor, &bad).is_err());
        }
        complete.push((schedule, result));
    }
    assert_eq!(complete.len(), 1usize << k);
    for len in 0..k {
        for schedule in schedules(len) {
            if let Some(short) = compare_one(&fixture, &plan, &schedule) {
                assert!(
                    complete
                        .iter()
                        .any(|(full, result)| full.starts_with(&schedule) && result == &short)
                );
            }
        }
    }
}
// Deliberate fixed literal corpus independent of either source verifier or native
// UTF-8 implementation. Spare allocation is never initialized or decoded.
#[cfg(test)]
fn single(bytes: &[u8], cap: u64) -> String {
    let pushes = bytes
        .iter()
        .enumerate()
        .map(|(i, b)| format!("let p{i}:bool=vec_try_push(&mut v,{b});"))
        .collect::<Vec<_>>()
        .join("\n");
    format!(
        r#"#[verified] fn main()->u8 effects [Alloc] ensures{{result==20 || result==42 || result==43}} {{
 let mut v:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut v,{cap});if ready {{}} else {{vec_drop(v);return 20;}}
 {pushes}
 match string_try_from_utf8(v){{
 Result::<String,Vec<u8>>::Ok(t)=>{{let n:u64=string_byte_len(&t);string_drop(t);return 42;}},
 Result::<String,Vec<u8>>::Err(raw)=>{{vec_drop(raw);return 43;}},
 }}
 }}"#
    )
}
#[test]
fn decoded_text_literal_boundary_matrix_all_schedules() {
    for (bytes, valid) in [
        (&[][..], true),
        (&[0, 127][..], true),
        (&[194, 128][..], true),
        (&[223, 191][..], true),
        (&[224, 160, 128][..], true),
        (&[239, 191, 191][..], true),
        (&[240, 144, 128, 128][..], true),
        (&[244, 143, 191, 191][..], true),
        (&[192, 128][..], false),
        (&[237, 160, 128][..], false),
        (&[244, 144, 128, 128][..], false),
        (&[128][..], false),
        (&[226, 130][..], false),
    ] {
        all(
            &single(bytes, 4),
            if valid { 42 } else { 43 },
            &[(bytes, valid)],
            1,
        );
    }
    let full = [0x61; 64];
    all(&single(&full, 64), 42, &[(&full, true)], 1);
}

#[test]
fn reusable_text_gate_rejects_descriptor_decoder_and_false_exhaustion_without_launch() {
    let module = lower(&single(&[0xc2, 0x80], 2));
    let proof = verify_sequence_module(&module).unwrap();
    let graph = prepare_composed_text_graph(&proof).unwrap();
    let plan = prepare_composed_text_machine_layout(&graph).unwrap();
    let fixture = prepare_fixture(&plan).unwrap();
    let mut bad = fixture.descriptor.clone();
    bad.shapes[0].width += 1;
    let mut called = false;
    assert!(
        super::compare::compare_all(&plan, &bad, |_| {
            called = true;
            Err("unexpected callback".into())
        })
        .is_err()
    );
    assert!(!called);
    assert!(
        super::compare::compare_all(&plan, &fixture.descriptor, |s| {
            let mut actual = fixture.observe(s)?;
            actual.elf.exit ^= 1;
            Ok(actual)
        })
        .is_err()
    );
    assert!(
        super::compare::compare_all(&plan, &fixture.descriptor, |s| {
            if s.is_empty() {
                Err("unknown error instead of exact missing response".into())
            } else {
                fixture.observe(s)
            }
        })
        .is_err()
    );
}
#[test]
fn reusable_text_scope_checks_dormant_shapes_and_owner_roles() {
    let m = lower(&single(&[0xc2, 0x80], 2));
    super::compare::check_scope(&m).unwrap();
    let mut bad = m.clone();
    bad.shapes.push(Ty::I16);
    assert!(super::compare::check_scope(&bad).is_err());
    let mut bad = m;
    let wide = bad.shapes.iter().position(|s| *s == Ty::U64).unwrap();
    let local = bad
        .functions
        .iter_mut()
        .flat_map(|f| f.locals.iter_mut())
        .find(|l| matches!(l.kind, LocalKind::Owner(_)))
        .unwrap();
    local.kind = LocalKind::Owner(ir::OwnerType::vector(wide));
    assert!(super::compare::check_scope(&bad).is_err());
}
#[test]
fn decoded_text_recover_retry_peer_and_helper_all_three_growth_histories() {
    const SOURCE: &str = r#"
#[verified] fn keep(text:String)->String effects [Alloc]
ensures{proof_same_owner(result,old(text))}
ensures{proof_cap(result)==proof_cap(old(text)) && proof_prefix(result)==proof_prefix(old(text))}
{let n:u64=string_byte_len(&text);return text;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==21 || result==22 || result==42 || result==43}
{
 let mut bytes:Vec<u8>=vec_empty::<u8>();
 let mut peer:Vec<u16>=vec_empty::<u16>();
 let ready:bool=vec_try_reserve(&mut bytes,4);
 if ready {} else {vec_drop(peer);vec_drop(bytes);return 20;}
 let p:bool=vec_try_reserve(&mut peer,1);
 if p {} else {vec_drop(peer);vec_drop(bytes);return 21;}
 let pushed:bool=vec_try_push(&mut peer,65535);
 if pushed {} else {vec_drop(peer);vec_drop(bytes);return 99;}
 let first:bool=vec_try_push(&mut bytes,226);
 let second:bool=vec_try_push(&mut bytes,130);
 match string_try_from_utf8(bytes) {
  Result::<String,Vec<u8>>::Ok(text)=>{string_drop(text);vec_drop(peer);return 99;},
  Result::<String,Vec<u8>>::Err(raw)=>{
   let mut recovered:Vec<u8>=raw;
   let grown:bool=vec_try_reserve(&mut recovered,5);
   if grown {} else {vec_drop(recovered);vec_drop(peer);return 22;}
   let third:bool=vec_try_push(&mut recovered,172);
   match string_try_from_utf8(recovered) {
    Result::<String,Vec<u8>>::Ok(text)=>{
     let moved:String=text;
     let output:String=keep(moved);
     let n:u64=string_byte_len(&output);
     let selected:u8=string_byte_at(&output,2);
     let restored:Vec<u8>=string_into_bytes(output);
     let saved:u8=vec_at(&restored,0);
     vec_drop(restored);vec_drop(peer);return 42;
    },
    Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);vec_drop(peer);return 43;},
   }
  },
 }
}
"#;
    all(
        SOURCE,
        42,
        &[(&[226, 130], false), (&[226, 130, 172], true)],
        3,
    );
}
