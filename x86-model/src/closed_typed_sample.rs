//! Separate closed Sample fixture observer. The existing resource watch
//! still checks each actual ABI call, map and complete caller frame. This
//! opt-in adds exact source-bound marker writes and typed frame snapshots.
//! No host execution, new operation, arbitrary address API or admission.
use super::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TypedSampleOwner {
    pub local: u16,
    pub slot: u16,
    pub shape: u16,
    pub stride: u16,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TypedSampleCopy {
    pub local: u16,
    pub slot: u16,
    pub shape: u16,
    pub width: u16,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TypedSampleCallSite {
    pub offset: u32,
    pub operation: ResourceFixturePrimitive,
    pub owner: u16,
    pub block: u16,
    pub instruction: u16,
    pub ordinal: u16,
    pub lane: Option<u16>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TypedSampleMarker {
    pub start: u32,
    pub end: u32,
    pub block: u16,
    pub instruction: Option<u16>,
    pub value: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedSampleFixtureFrame {
    pub frame_size: u32,
    pub slot_offset: u32,
    pub slot_words: u16,
    pub owners: Vec<TypedSampleOwner>,
    pub calls: Vec<TypedSampleCallSite>,
    pub copies: Vec<TypedSampleCopy>,
    pub marker_slot: u16,
    pub markers: Vec<TypedSampleMarker>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TypedSampleOwnerBinding {
    pub local: u16,
    pub shape: u16,
    pub stride: u16,
    pub id: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedSampleCopyObservation {
    pub local: u16,
    pub shape: u16,
    pub bytes: Vec<u8>,
    pub freshly_written: Vec<bool>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedSamplePrimitiveObservation {
    pub site: TypedSampleCallSite,
    pub owner_id: u64,
    pub argument: Option<u64>,
    pub result: i64,
    pub before: Vec<ResourceFixtureSnapshot>,
    pub after: Vec<ResourceFixtureSnapshot>,
    pub owners_before: Vec<TypedSampleOwnerBinding>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedSampleBoundary {
    pub site: TypedSampleMarker,
    pub owners: Vec<TypedSampleOwnerBinding>,
    pub live: Vec<ResourceFixtureSnapshot>,
    pub copies: Vec<TypedSampleCopyObservation>,
    /// Cumulative primitive count. The previous boundary gives group start.
    pub primitive_count: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedSampleFixtureObservation {
    pub elf: ElfObservation,
    pub events: Vec<TypedSamplePrimitiveObservation>,
    pub boundaries: Vec<TypedSampleBoundary>,
    pub allocations_consumed: usize,
    pub unused_allocations: usize,
    pub retired: Vec<u64>,
}

fn frame_roles(frame: &TypedSampleFixtureFrame, size: u64) -> Result<ResourceFixtureFrame, String> {
    // Deliberately only the three local owner cells of the fixed fixture:
    // two nominal Sample roles (12 bytes), one separate u16 role (2 bytes).
    if frame.owners.len() != 3
        || frame.owners.iter().filter(|o| o.stride == 12).count() != 2
        || frame.owners.iter().filter(|o| o.stride == 2).count() != 1
        || frame.slot_words == 0
        || frame.slot_words > 256
        || frame.marker_slot >= frame.slot_words
        || frame.copies.len() > 256
        || frame.markers.is_empty()
        || frame.markers.len() > MAX_EVENTS
        || frame.calls.len() > MAX_EVENTS
    {
        return err("unsupported closed typed Sample descriptor");
    }
    let sample_shape = frame.owners.iter().find(|o| o.stride == 12).unwrap().shape;
    let peer_shape = frame.owners.iter().find(|o| o.stride == 2).unwrap().shape;
    if sample_shape == peer_shape
        || frame.owners.iter().any(|o| {
            o.shape
                != if o.stride == 12 {
                    sample_shape
                } else {
                    peer_shape
                }
        })
    {
        return err("closed typed Sample owner shape differs");
    }
    let mut roles = vec![ResourceFixtureRole::U64; usize::from(frame.slot_words)];
    let mut locals = BTreeSet::new();
    let mut used = BTreeSet::from([frame.marker_slot]);
    let mut widths = BTreeMap::from([(sample_shape, 12), (peer_shape, 2)]);
    for owner in &frame.owners {
        if owner.local >= 256
            || owner.shape >= 64
            || owner.slot >= frame.slot_words
            || !locals.insert(owner.local)
            || !used.insert(owner.slot)
        {
            return err("invalid closed typed Sample owner slot");
        }
        roles[usize::from(owner.slot)] = ResourceFixtureRole::Owner;
    }
    for copy in &frame.copies {
        let words = copy.width.div_ceil(8);
        let end = copy
            .slot
            .checked_add(words)
            .ok_or("typed Sample slot overflow")?;
        if copy.local >= 256
            || copy.shape >= 64
            || copy.width == 0
            || copy.width > 64
            || (copy.width == 12 && copy.shape != sample_shape)
            || !locals.insert(copy.local)
            || end > frame.slot_words
            || (copy.slot..end).any(|s| !used.insert(s))
            || widths
                .insert(copy.shape, copy.width)
                .is_some_and(|w| w != copy.width)
        {
            return err("invalid closed typed Sample copy extent");
        }
    }
    if used.len() != usize::from(frame.slot_words) {
        return err("closed typed Sample role/marker area contains unbound slots");
    }

    let mut sites = BTreeSet::new();
    let mut values = BTreeSet::new();
    let mut ranges = Vec::new();
    for marker in &frame.markers {
        if marker.value == 0
            || marker.start >= marker.end
            || u64::from(marker.end) > size
            || !values.insert(marker.value)
            || !sites.insert((marker.block, marker.instruction))
        {
            return err("invalid closed typed Sample marker descriptor");
        }
        ranges.push((marker.start, marker.end));
    }
    let mut call_keys = BTreeSet::new();
    let mut calls = Vec::new();
    for call in &frame.calls {
        let owner = frame
            .owners
            .iter()
            .find(|o| o.local == call.owner)
            .ok_or("unknown typed Sample owner role")?;
        let lane = matches!(
            call.operation,
            ResourceFixturePrimitive::Push | ResourceFixturePrimitive::Read
        );
        if lane != call.lane.is_some()
            || call.lane.is_some_and(|lane| lane >= owner.stride)
            || !sites.contains(&(call.block, Some(call.instruction)))
            || !call_keys.insert((call.block, call.instruction, call.ordinal))
        {
            return err("invalid typed Sample call phase binding");
        }
        ranges.push((
            call.offset,
            call.offset
                .checked_add(5)
                .ok_or("typed Sample call overflow")?,
        ));
        calls.push(ResourceFixtureSite {
            offset: call.offset,
            target: ResourceFixtureTarget::Primitive(call.operation),
            owner: Some(owner.slot),
            block: call.block,
            instruction: call.instruction,
            arguments: vec![],
            owner_result: None,
        });
    }
    ranges.sort_unstable();
    if ranges.windows(2).any(|p| p[0].1 > p[1].0) {
        return err("typed Sample marker and call ranges overlap");
    }
    let resource = ResourceFixtureFrame {
        function: ResourceFixtureFunction::Main,
        frame_size: frame.frame_size,
        slot_offset: frame.slot_offset,
        slot_words: frame.slot_words,
        roles,
        calls,
        return_owner: None,
        parameter_slots: vec![],
    };
    resource.validate(size)?;
    Ok(resource)
}

struct Pending {
    site: TypedSampleCallSite,
    owners_before: Vec<TypedSampleOwnerBinding>,
}

pub(super) struct Trace {
    desc: TypedSampleFixtureFrame,
    pending: Option<Pending>,
    events: Vec<TypedSamplePrimitiveObservation>,
    boundaries: Vec<TypedSampleBoundary>,
    seen: BTreeSet<u64>,
}

impl Trace {
    fn new(desc: &TypedSampleFixtureFrame) -> Self {
        Self {
            desc: desc.clone(),
            pending: None,
            events: vec![],
            boundaries: vec![],
            seen: BTreeSet::new(),
        }
    }

    fn bindings(&self, watch: &Watch) -> Result<Vec<TypedSampleOwnerBinding>, String> {
        let frame = watch.stack.last().ok_or("missing typed Sample frame")?;
        let mut owners = vec![];
        for owner in &self.desc.owners {
            let raw = frame.cells[usize::from(owner.slot)]
                .word
                .ok_or("typed Sample owner slot lacks fresh value")?;
            if raw != 0 {
                owners.push(TypedSampleOwnerBinding {
                    local: owner.local,
                    shape: owner.shape,
                    stride: owner.stride,
                    id: watch.handle(raw)?.id,
                });
            }
        }
        owners.sort_unstable_by_key(|o| o.local);
        Ok(owners)
    }

    pub(super) fn enter_primitive(
        &mut self,
        watch: &Watch,
        i: &Instruction,
        role: u16,
        op: ResourceFixturePrimitive,
    ) -> Result<(), String> {
        if self.pending.is_some()
            || self.events.len() >= MAX_EVENTS
            || self
                .boundaries
                .last()
                .is_some_and(|b| b.site.instruction.is_none())
        {
            return err("typed Sample primitive outside fresh operation");
        }
        let offset = i
            .ip()
            .checked_sub(watch.main_entry())
            .ok_or("typed Sample call before main")?;
        let site = *self
            .desc
            .calls
            .iter()
            .find(|s| u64::from(s.offset) == offset)
            .ok_or("typed Sample exact call metadata missing")?;
        if site.operation != op
            || self
                .desc
                .owners
                .iter()
                .find(|o| o.local == site.owner)
                .map(|o| o.slot)
                != Some(role)
        {
            return err("typed Sample actual primitive differs from site role");
        }
        let group = self.boundaries.last().map_or(0, |b| b.primitive_count);
        if self.events[group..].last().is_some_and(|e| {
            (e.site.block, e.site.instruction) != (site.block, site.instruction)
                || e.site.ordinal >= site.ordinal
        }) {
            return err("typed Sample primitive phase crossed operation boundary");
        }
        self.pending = Some(Pending {
            site,
            owners_before: self.bindings(watch)?,
        });
        Ok(())
    }

    pub(super) fn finish_primitive(
        &mut self,
        op: ResourceFixturePrimitive,
        id: u64,
        argument: Option<u64>,
        result: i64,
        before: Vec<ResourceFixtureSnapshot>,
        mut after: Vec<ResourceFixtureSnapshot>,
    ) -> Result<(), String> {
        let pending = self
            .pending
            .take()
            .ok_or("missing typed Sample pending primitive")?;
        if pending.site.operation != op {
            return err("typed Sample primitive return identity mismatch");
        }
        if op != ResourceFixturePrimitive::New
            && !pending
                .owners_before
                .iter()
                .any(|o| o.local == pending.site.owner && o.id == id)
        {
            return err("typed Sample primitive used different logical owner");
        }
        // Every admitted byte write is part of a complete source element
        // operation. A full push was tested before issuing ANY byte call.
        if op == ResourceFixturePrimitive::Push && result != 0 {
            return err(
                "typed Sample partial or full byte push is not a normal element observation",
            );
        }
        after.sort_by_key(|s| s.id);
        self.events.push(TypedSamplePrimitiveObservation {
            site: pending.site,
            owner_id: id,
            argument,
            result,
            before,
            after,
            owners_before: pending.owners_before,
        });
        Ok(())
    }

    pub(super) fn observe_marker(
        &mut self,
        watch: &Watch,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
    ) -> Result<(), String> {
        let Some(frame) = watch.stack.last() else {
            return Ok(());
        };
        let tracker = cpu
            .resource_frames
            .last()
            .ok_or("missing typed Sample frame tracker")?;
        let recent = tracker
            .recent
            .as_ref()
            .ok_or("missing typed Sample freshness tracker")?;
        let marker_slot = usize::from(self.desc.marker_slot);
        if recent[marker_slot] == 0 {
            if self
                .boundaries
                .last()
                .is_some_and(|b| b.site.instruction.is_none())
                && recent.iter().any(|&m| m != 0)
            {
                return err("typed Sample storage changed after terminal marker");
            }
            return Ok(());
        }
        if recent[marker_slot] != 255
            || self.pending.is_some()
            || frame.prologue < 3
            || !frame.body
            || frame.closing != 0
            || self
                .boundaries
                .last()
                .is_some_and(|b| b.site.instruction.is_none())
        {
            return err("typed Sample marker written outside exact complete operation");
        }
        let offset = i
            .ip()
            .checked_sub(watch.main_entry())
            .ok_or("typed Sample marker before main")?;
        let site = *self
            .desc
            .markers
            .iter()
            .find(|m| (u64::from(m.start)..u64::from(m.end)).contains(&offset))
            .ok_or("typed Sample marker write outside source-bound machine range")?;
        let value = known_word(cpu, frame.slot + 8 * marker_slot as u64)?;
        if value != site.value || !self.seen.insert(value) {
            return err("typed Sample marker value/identity mismatch");
        }
        let group = self.boundaries.last().map_or(0, |b| b.primitive_count);
        let events = &self.events[group..];
        if events
            .iter()
            .any(|e| (e.site.block, Some(e.site.instruction)) != (site.block, site.instruction))
        {
            return err("typed Sample primitive group belongs to another operation");
        }
        // Byte observations must themselves be a single complete element
        // access in order, not a split or duplicate partial access.
        let lanes: Vec<_> = events.iter().filter(|e| e.site.lane.is_some()).collect();
        if let Some(first) = lanes.first() {
            let stride = self
                .desc
                .owners
                .iter()
                .find(|o| o.local == first.site.owner)
                .ok_or("missing typed Sample element owner")?
                .stride;
            if lanes.len() != usize::from(stride)
                || lanes.iter().enumerate().any(|(i, e)| {
                    e.site.operation != first.site.operation
                        || e.site.owner != first.site.owner
                        || e.owner_id != first.owner_id
                        || e.site.lane != Some(i as u16)
                })
            {
                return err("typed Sample element byte access is not exactly complete");
            }
        }
        // All owner updates (accept, retire, move) must really be present
        // at the marker; no transient call result is counted as a live slot.
        watch.boundary(cpu, frame, &BTreeSet::new())?;
        watch.verify_maps(cpu, None)?;
        let owners = self.bindings(watch)?;
        let live = watch.snapshot();
        if live.iter().any(|h| {
            owners.iter().find(|o| o.id == h.id).is_none_or(|o| {
                !h.capacity.is_multiple_of(u64::from(o.stride))
                    || !h.bytes.len().is_multiple_of(usize::from(o.stride))
            })
        }) {
            return err("typed Sample marker observed incomplete element");
        }

        // Snapshot only the known active bytes of the exact bound Copy
        // slots, never padding or arbitrary stack memory. The cumulative
        // mask establishes initialization; recent mask proves writes
        // since the previous operation (including values equal to zero).
        let mut copies = vec![];
        for copy in &self.desc.copies {
            let mut initialized = vec![];
            let mut freshly_written = vec![];
            let start = 8 * usize::from(copy.slot);
            for j in start..start + usize::from(copy.width) {
                initialized.push(tracker.fresh[j / 8] & (1 << (j % 8)) != 0);
                freshly_written.push(recent[j / 8] & (1 << (j % 8)) != 0);
            }
            if initialized.iter().all(|&b| !b) {
                continue;
            }
            if initialized.iter().any(|&b| !b)
                || (freshly_written.iter().any(|&b| b) && freshly_written.iter().any(|&b| !b))
            {
                return err("typed Sample marker observed partial Copy slot write");
            }
            let mut bytes = vec![];
            for j in start..start + usize::from(copy.width) {
                let address = frame
                    .slot
                    .checked_add(j as u64)
                    .ok_or("typed Sample Copy offset overflow")?;
                bytes.push(
                    *cpu.stack
                        .get(&address)
                        .ok_or("typed Sample Copy byte unavailable")?,
                );
            }
            copies.push(TypedSampleCopyObservation {
                local: copy.local,
                shape: copy.shape,
                bytes,
                freshly_written,
            });
        }
        copies.sort_unstable_by_key(|c| c.local);
        self.boundaries.push(TypedSampleBoundary {
            site,
            owners,
            live,
            copies,
            primitive_count: self.events.len(),
        });
        cpu.resource_frames
            .last_mut()
            .unwrap()
            .recent
            .as_mut()
            .unwrap()
            .fill(0);
        Ok(())
    }

    fn finish(&self) -> Result<(), String> {
        if self.pending.is_some()
            || self.boundaries.last().is_none_or(|b| {
                b.site.instruction.is_some()
                    || b.primitive_count != self.events.len()
                    || !b.owners.is_empty()
                    || !b.live.is_empty()
            })
        {
            return err("typed Sample observation lacks exact terminal marker");
        }
        Ok(())
    }
}

fn symbols(bytes: &[u8]) -> Result<[(u64, u64); 8], String> {
    const NAMES: [&[u8]; 8] = [
        b"rable_main\0",
        b"rable_buffer_new\0",
        b"rable_buffer_cap\0",
        b"rable_buffer_grow\0",
        b"rable_buffer_push\0",
        b"rable_buffer_len\0",
        b"rable_buffer_read\0",
        b"rable_buffer_release\0",
    ];
    fixed_resource_symbols(bytes, &NAMES, 0)
}

/// Model-only private diagnostic for the fixed prepared Sample graph.
/// The codegen test must independently compare its exact boundary events,
/// ordered primitive groups and full return to the typed/byte reference.
#[doc(hidden)]
pub fn model_closed_typed_sample_fixture_elf(
    bytes: &[u8],
    fuel: u64,
    frame: &TypedSampleFixtureFrame,
    allocations: &[ResourceFixtureAllocation],
) -> Result<TypedSampleFixtureObservation, String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel > 5_000_000 || allocations.len() > 3 {
        return err("typed Sample observation exceeds fixed budget");
    }
    let ranges = symbols(bytes)?;
    let resource = frame_roles(frame, ranges[0].1 - ranges[0].0)?;
    let mut watch = Watch {
        frames: [(
            fixed_id(ResourceFixtureFunction::Main),
            fixed_frame(&resource),
        )]
        .into(),
        functions: [(fixed_id(ResourceFixtureFunction::Main), ranges[0])].into(),
        primitives: PRIMITIVES
            .into_iter()
            .zip(ranges[1..].iter().copied())
            .collect(),
        stack: vec![],
        runtime: None,
        handles: BTreeMap::new(),
        seen: BTreeSet::new(),
        retired: vec![],
        events: vec![],
        next_activation: 0,
        next_id: 1,
        returned: None,
        typed: Some(Trace::new(frame)),
        root: fixed_id(ResourceFixtureFunction::Main),
        generic: false,
    };
    let (elf, _, _, _, _) = model_observed(
        bytes,
        fuel,
        Some(byte_memory::Memory::new_resource_fixture(allocations)?),
        None,
        None,
        None,
        None,
        Some(CallWatch::ClosedResource(&mut watch)),
    )?;
    if watch.returned != Some(elf.exit_arg)
        || !watch.stack.is_empty()
        || watch.runtime.is_some()
        || !watch.handles.is_empty()
    {
        return err("typed Sample observation did not finish exact cleanup");
    }
    let allocations_consumed = watch.allocation_events();
    if allocations_consumed > allocations.len() {
        return err("typed Sample allocation observation exceeds policy");
    }
    let typed = watch.typed.take().ok_or("missing typed Sample trace")?;
    typed.finish()?;
    Ok(TypedSampleFixtureObservation {
        elf,
        events: typed.events,
        boundaries: typed.boundaries,
        allocations_consumed,
        unused_allocations: allocations.len() - allocations_consumed,
        retired: watch.retired,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_typed_sample_descriptor_rejects_role_alias_and_marker_overlap() {
        let frame = TypedSampleFixtureFrame {
            frame_size: 80,
            slot_offset: 0,
            slot_words: 6,
            owners: vec![
                TypedSampleOwner {
                    local: 0,
                    slot: 0,
                    shape: 1,
                    stride: 12,
                },
                TypedSampleOwner {
                    local: 1,
                    slot: 1,
                    shape: 2,
                    stride: 2,
                },
                TypedSampleOwner {
                    local: 2,
                    slot: 2,
                    shape: 1,
                    stride: 12,
                },
            ],
            calls: vec![TypedSampleCallSite {
                offset: 4,
                operation: ResourceFixturePrimitive::New,
                owner: 0,
                block: 0,
                instruction: 0,
                ordinal: 0,
                lane: None,
            }],
            copies: vec![TypedSampleCopy {
                local: 3,
                slot: 3,
                shape: 1,
                width: 12,
            }],
            marker_slot: 5,
            markers: vec![TypedSampleMarker {
                start: 10,
                end: 15,
                block: 0,
                instruction: Some(0),
                value: 1,
            }],
        };
        assert!(frame_roles(&frame, 100).is_ok());
        let mut bad = frame.clone();
        bad.copies[0].slot = 2;
        assert!(frame_roles(&bad, 100).is_err());
        let mut bad = frame.clone();
        bad.owners[2].shape = 3;
        assert!(frame_roles(&bad, 100).is_err());
        let mut bad = frame.clone();
        bad.markers[0].start = 8;
        assert!(frame_roles(&bad, 100).is_err());
        let mut bad = frame;
        bad.calls[0].lane = Some(0);
        assert!(frame_roles(&bad, 100).is_err());
    }
}
