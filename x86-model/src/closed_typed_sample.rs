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

/// Dynamic compiler-bound shape catalog for the separate typed graph
/// diagnostic. IDs are the authenticated source ShapeIds, not inferred
/// from equal byte widths. Boolean lanes are relative active-byte offsets.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedGraphShape {
    pub shape: u16,
    pub width: u16,
    pub bool_lanes: Vec<u16>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedGraphFixtureFrame {
    pub frame_size: u32,
    pub slot_offset: u32,
    pub slot_words: u16,
    pub owners: Vec<TypedSampleOwner>,
    pub calls: Vec<TypedSampleCallSite>,
    pub copies: Vec<TypedSampleCopy>,
    pub marker_slot: u16,
    pub markers: Vec<TypedSampleMarker>,
    pub shapes: Vec<TypedGraphShape>,
    pub max_growth_responses: u16,
}

pub type TypedGraphFixtureObservation = TypedSampleFixtureObservation;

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
    frame_roles_common(
        frame,
        size,
        BTreeMap::from([(sample_shape, 12), (peer_shape, 2)]),
        Some(sample_shape),
    )
}

fn frame_roles_common(
    frame: &TypedSampleFixtureFrame,
    size: u64,
    mut widths: BTreeMap<u16, u16>,
    sample_shape: Option<u16>,
) -> Result<ResourceFixtureFrame, String> {
    if frame.slot_words == 0
        || frame.slot_words > 256
        || frame.marker_slot >= frame.slot_words
        || frame.owners.len() > 256
        || frame.copies.len() > 256
        || frame.markers.is_empty()
        || frame.markers.len() > MAX_EVENTS
        || frame.calls.len() > MAX_EVENTS
    {
        return err("unsupported typed graph descriptor extent");
    }
    let mut roles = vec![ResourceFixtureRole::U64; usize::from(frame.slot_words)];
    let mut locals = BTreeSet::new();
    let mut used = BTreeSet::from([frame.marker_slot]);
    for owner in &frame.owners {
        if owner.local >= 256
            || owner.shape >= 64
            || widths.get(&owner.shape) != Some(&owner.stride)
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
            || sample_shape.is_some_and(|shape| copy.width == 12 && copy.shape != shape)
            || (sample_shape.is_none() && widths.get(&copy.shape) != Some(&copy.width))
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

pub(super) struct GenericTypedState {
    shapes: BTreeMap<u16, TypedGraphShape>,
    active: BTreeMap<u64, u16>,
    seen: BTreeSet<u64>,
}

impl GenericTypedState {
    pub(super) fn new(shapes: &[TypedGraphShape]) -> Result<Self, String> {
        if shapes.is_empty() || shapes.len() > 64 {
            return err("typed graph shape catalog exceeds bound");
        }
        let mut catalog = BTreeMap::new();
        for (index, shape) in shapes.iter().enumerate() {
            if usize::from(shape.shape) != index
                || !(1..=64).contains(&shape.width)
                || shape.bool_lanes.len() > usize::from(shape.width)
                || shape.bool_lanes.iter().any(|&lane| lane >= shape.width)
                || shape.bool_lanes.windows(2).any(|p| p[0] >= p[1])
                || catalog.insert(shape.shape, shape.clone()).is_some()
            {
                return err("typed graph shape or Boolean lane catalog differs");
            }
        }
        Ok(Self {
            shapes: catalog,
            active: BTreeMap::new(),
            seen: BTreeSet::new(),
        })
    }

    pub(super) fn canonical(&self, shape: u16, bytes: &[u8]) -> Result<(), String> {
        let shape = self
            .shapes
            .get(&shape)
            .ok_or("unknown typed graph canonical shape")?;
        if bytes.len() != usize::from(shape.width)
            || shape
                .bool_lanes
                .iter()
                .any(|&lane| bytes[usize::from(lane)] > 1)
        {
            return err("typed graph incomplete or noncanonical Boolean element");
        }
        Ok(())
    }

    pub(super) fn born(&mut self, id: u64, shape: u16) -> Result<(), String> {
        if id == 0
            || !self.shapes.contains_key(&shape)
            || !self.seen.insert(id)
            || self.active.insert(id, shape).is_some()
        {
            return err("typed graph owner birth is not a fresh exact shape");
        }
        Ok(())
    }

    pub(super) fn binding(&self, id: u64, shape: u16) -> Result<(), String> {
        if self.active.get(&id) != Some(&shape) {
            return err("typed graph owner identity changed nominal shape");
        }
        Ok(())
    }

    pub(super) fn retired(&mut self, id: u64, shape: u16) -> Result<(), String> {
        self.binding(id, shape)?;
        self.active.remove(&id);
        Ok(())
    }
    pub(super) fn active_len(&self) -> usize {
        self.active.len()
    }
    pub(super) fn width(&self, id: u16) -> Option<u16> {
        self.shapes.get(&id).map(|s| s.width)
    }
}

fn graph_roles(
    frame: &TypedGraphFixtureFrame,
    size: u64,
) -> Result<
    (
        TypedSampleFixtureFrame,
        ResourceFixtureFrame,
        GenericTypedState,
    ),
    String,
> {
    if frame.max_growth_responses > 3
        || frame.marker_slot.checked_add(1) != Some(frame.slot_words)
        || frame.slot_words == 0
        || frame.slot_words > 256
        || frame.owners.len() > 256
        || frame.copies.len() > 256
        || frame.calls.len() > MAX_EVENTS
        || frame.markers.is_empty()
        || frame.markers.len() > MAX_EVENTS
    {
        return err("typed graph growth or final marker bound differs");
    }
    // Require the exact contiguous source-local ordering and reserved
    // extent. Same-width slot permutations are not admitted as metadata.
    let mut extents: Vec<_> = frame
        .owners
        .iter()
        .map(|o| (o.local, o.slot, 1u16))
        .chain(
            frame
                .copies
                .iter()
                .map(|o| (o.local, o.slot, o.width.div_ceil(8))),
        )
        .collect();
    extents.sort_unstable_by_key(|s| s.0);
    let mut next = 0u16;
    for (index, (local, slot, words)) in extents.into_iter().enumerate() {
        if usize::from(local) != index || slot != next || words == 0 {
            return err("typed graph exact local order/slot extent differs");
        }
        next = next
            .checked_add(words)
            .ok_or("typed graph slot extent overflow")?;
    }
    if next != frame.marker_slot {
        return err("typed graph role extent does not reach final marker");
    }
    let state = GenericTypedState::new(&frame.shapes)?;
    let widths = state.shapes.iter().map(|(&id, s)| (id, s.width)).collect();
    // Common marker/slot metadata carries no source or executable authority.
    let carrier = TypedSampleFixtureFrame {
        frame_size: frame.frame_size,
        slot_offset: frame.slot_offset,
        slot_words: frame.slot_words,
        owners: frame.owners.clone(),
        calls: frame.calls.clone(),
        copies: frame.copies.clone(),
        marker_slot: frame.marker_slot,
        markers: frame.markers.clone(),
    };
    let resource = frame_roles_common(&carrier, size, widths, None)?;
    Ok((carrier, resource, state))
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
    generic: Option<GenericTypedState>,
}

impl Trace {
    fn new(desc: &TypedSampleFixtureFrame) -> Self {
        Self {
            desc: desc.clone(),
            pending: None,
            events: vec![],
            boundaries: vec![],
            seen: BTreeSet::new(),
            generic: None,
        }
    }

    fn new_generic(desc: &TypedSampleFixtureFrame, generic: GenericTypedState) -> Self {
        let mut trace = Self::new(desc);
        trace.generic = Some(generic);
        trace
    }

    fn check_budget(&self, extra: usize) -> Result<(), String> {
        if self.generic.is_some()
            && self
                .events
                .len()
                .checked_add(self.boundaries.len())
                .and_then(|n| n.checked_add(2)) // exact Main Enter and Return
                .and_then(|n| n.checked_add(extra))
                .is_none_or(|n| n > MAX_EVENTS)
        {
            return err("typed graph complete observation budget exceeded");
        }
        Ok(())
    }

    fn bindings(&self, watch: &Watch) -> Result<Vec<TypedSampleOwnerBinding>, String> {
        let frame = watch.stack.last().ok_or("missing typed Sample frame")?;
        let mut owners = vec![];
        for owner in &self.desc.owners {
            let raw = frame.cells[usize::from(owner.slot)]
                .word
                .ok_or("typed Sample owner slot lacks fresh value")?;
            if raw != 0 {
                let id = watch.handle(raw)?.id;
                if let Some(generic) = &self.generic {
                    generic.binding(id, owner.shape)?;
                }
                owners.push(TypedSampleOwnerBinding {
                    local: owner.local,
                    shape: owner.shape,
                    stride: owner.stride,
                    id,
                });
            }
        }
        owners.sort_unstable_by_key(|o| o.local);
        if self
            .generic
            .as_ref()
            .is_some_and(|g| g.active.len() != owners.len())
        {
            return err("typed graph owner shape registry differs from observed roles");
        }
        Ok(owners)
    }

    pub(super) fn enter_primitive(
        &mut self,
        watch: &Watch,
        i: &Instruction,
        role: u16,
        op: ResourceFixturePrimitive,
    ) -> Result<(), String> {
        self.check_budget(1)?;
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
        if let Some(generic) = &mut self.generic {
            let shape = self
                .desc
                .owners
                .iter()
                .find(|o| o.local == pending.site.owner)
                .ok_or("missing typed graph primitive shape")?
                .shape;
            match op {
                ResourceFixturePrimitive::New => generic.born(id, shape)?,
                ResourceFixturePrimitive::Release => generic.retired(id, shape)?,
                _ => generic.binding(id, shape)?,
            }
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
        self.check_budget(1)?;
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
            if let Some(generic) = &self.generic {
                let role = self
                    .desc
                    .owners
                    .iter()
                    .find(|o| o.local == first.site.owner)
                    .ok_or("missing typed graph element owner")?;
                if first.site.operation == ResourceFixturePrimitive::Read {
                    let start = first
                        .argument
                        .ok_or("typed graph read lacks first byte offset")?;
                    if !start.is_multiple_of(u64::from(stride))
                        || lanes
                            .iter()
                            .enumerate()
                            .any(|(i, e)| start.checked_add(i as u64) != e.argument)
                    {
                        return err("typed graph read byte offsets are not one aligned element");
                    }
                    let data = lanes
                        .iter()
                        .map(|e| u8::try_from(e.result).map_err(|_| "typed graph byte read result"))
                        .collect::<Result<Vec<_>, _>>()?;
                    generic.canonical(role.shape, &data)?;
                } else {
                    let old = first
                        .before
                        .iter()
                        .find(|h| h.id == first.owner_id)
                        .ok_or("typed graph push has no prior live buffer")?;
                    let width = usize::from(stride);
                    if !old.bytes.len().is_multiple_of(width)
                        || old
                            .bytes
                            .len()
                            .checked_add(width)
                            .is_none_or(|n| n as u64 > old.capacity)
                    {
                        return err("typed graph element push began without complete room");
                    }
                    let data = lanes
                        .iter()
                        .map(|e| {
                            e.argument
                                .and_then(|a| u8::try_from(a).ok())
                                .ok_or("typed graph byte push argument")
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    generic.canonical(role.shape, &data)?;
                }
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
        if let Some(generic) = &self.generic {
            for h in &live {
                let role = owners
                    .iter()
                    .find(|o| o.id == h.id)
                    .ok_or("typed graph missing owner role")?;
                for bytes in h.bytes.chunks_exact(usize::from(role.stride)) {
                    generic.canonical(role.shape, bytes)?;
                }
            }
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
            if let Some(generic) = &self.generic {
                generic.canonical(copy.shape, &bytes)?;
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
        self.check_budget(0)?;
        if self.generic.as_ref().is_some_and(|g| !g.active.is_empty()) {
            return err("typed graph shape registry not fully retired");
        }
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
        composed: None,
        mutation: None,
        text: None,
        pair: None,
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

// Generic typed graphs may use any subset of the existing seven fixed
// primitives, including none. Only emitted source-bound call sites select
// these names; extra runtime symbols do not become callable by observation.
type TypedGraphSymbols = ((u64, u64), BTreeMap<ResourceFixturePrimitive, (u64, u64)>);

fn generic_symbols(
    bytes: &[u8],
    calls: &[TypedSampleCallSite],
) -> Result<TypedGraphSymbols, String> {
    use ResourceFixturePrimitive as P;
    let used: BTreeSet<_> = calls.iter().map(|s| s.operation).collect();
    let mut names: Vec<&[u8]> = vec![b"rable_main\0"];
    let mut ids = Vec::new();
    for (p, name) in [
        (P::New, b"rable_buffer_new\0".as_slice()),
        (P::Cap, b"rable_buffer_cap\0"),
        (P::Grow, b"rable_buffer_grow\0"),
        (P::Push, b"rable_buffer_push\0"),
        (P::Len, b"rable_buffer_len\0"),
        (P::Read, b"rable_buffer_read\0"),
        (P::Release, b"rable_buffer_release\0"),
    ] {
        if used.contains(&p) {
            ids.push(p);
            names.push(name);
        }
    }
    let ranges = bounded_resource_symbols(bytes, &names, 0)?;
    Ok((
        ranges[0],
        ids.into_iter().zip(ranges[1..].iter().copied()).collect(),
    ))
}

/// Separate generic typed graph model diagnostic. It does not publish an
/// artifact, invoke a host program, infer a type from bytes or replace
/// the fixed Sample's admission checks. The caller must bind the full
/// catalog, actual relative metadata and independently compared source
/// traces to one immutable proved compiler graph.
#[doc(hidden)]
pub fn model_closed_typed_graph_elf(
    bytes: &[u8],
    fuel: u64,
    frame: &TypedGraphFixtureFrame,
    allocations: &[ResourceFixtureAllocation],
) -> Result<TypedGraphFixtureObservation, String> {
    if bytes.len() > 16 * 1024 * 1024
        || fuel > 5_000_000
        || allocations.len() > 3
        || allocations.len() > usize::from(frame.max_growth_responses)
    {
        return err("typed graph observation exceeds fixed budget");
    }
    if frame.calls.len() > MAX_EVENTS {
        return err("typed graph call catalog exceeds bound");
    }
    let (main, primitives) = generic_symbols(bytes, &frame.calls)?;
    let (carrier, resource, shapes) = graph_roles(frame, main.1 - main.0)?;
    let root = fixed_id(ResourceFixtureFunction::Main);
    let mut watch = Watch {
        frames: [(root, fixed_frame(&resource))].into(),
        functions: [(root, main)].into(),
        primitives,
        stack: vec![],
        runtime: None,
        handles: BTreeMap::new(),
        seen: BTreeSet::new(),
        retired: vec![],
        events: vec![],
        next_activation: 0,
        next_id: 1,
        returned: None,
        typed: Some(Trace::new_generic(&carrier, shapes)),
        composed: None,
        mutation: None,
        text: None,
        pair: None,
        root,
        generic: true,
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
        return err("typed graph observation did not finish exact cleanup");
    }
    let allocations_consumed = watch.allocation_events();
    if allocations_consumed > allocations.len() {
        return err("typed graph allocation observation exceeds policy");
    }
    let typed = watch.typed.take().ok_or("missing typed graph trace")?;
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
    fn graph_frame() -> TypedGraphFixtureFrame {
        TypedGraphFixtureFrame {
            frame_size: 48,
            slot_offset: 0,
            slot_words: 5,
            owners: vec![
                TypedSampleOwner {
                    local: 0,
                    slot: 0,
                    shape: 0,
                    stride: 2,
                },
                TypedSampleOwner {
                    local: 1,
                    slot: 1,
                    shape: 1,
                    stride: 2,
                },
            ],
            copies: vec![
                TypedSampleCopy {
                    local: 2,
                    slot: 2,
                    shape: 0,
                    width: 2,
                },
                TypedSampleCopy {
                    local: 3,
                    slot: 3,
                    shape: 1,
                    width: 2,
                },
            ],
            marker_slot: 4,
            markers: vec![TypedSampleMarker {
                start: 10,
                end: 15,
                block: 0,
                instruction: Some(0),
                value: 1,
            }],
            calls: vec![],
            shapes: vec![
                TypedGraphShape {
                    shape: 0,
                    width: 2,
                    bool_lanes: vec![0],
                },
                TypedGraphShape {
                    shape: 1,
                    width: 2,
                    bool_lanes: vec![1],
                },
            ],
            max_growth_responses: 3,
        }
    }

    #[test]
    fn generic_typed_catalog_rejects_wrong_width_and_slot_permutations() {
        let f = graph_frame();
        assert!(graph_roles(&f, 100).is_ok());
        let mut bad = f.clone();
        bad.owners[1].stride = 1;
        assert!(graph_roles(&bad, 100).is_err());
        let mut bad = f.clone();
        bad.copies[1].shape = 3;
        assert!(graph_roles(&bad, 100).is_err());
        let mut bad = f.clone();
        bad.owners[0].slot = 1;
        bad.owners[1].slot = 0;
        assert!(graph_roles(&bad, 100).is_err());
        let mut bad = f.clone();
        bad.shapes[1].bool_lanes = vec![2];
        assert!(graph_roles(&bad, 100).is_err());
        let mut bad = f;
        bad.max_growth_responses = 4;
        assert!(graph_roles(&bad, 100).is_err());
    }

    #[test]
    fn generic_typed_same_width_nominal_identity_and_boolean_encoding() {
        let f = graph_frame();
        let (_, _, mut state) = graph_roles(&f, 100).unwrap();
        assert!(state.canonical(0, &[1, 255]).is_ok());
        assert!(state.canonical(1, &[1, 255]).is_err());
        assert!(state.canonical(1, &[255, 0]).is_ok());
        assert!(state.canonical(0, &[1]).is_err());
        state.born(1, 0).unwrap();
        assert!(state.binding(1, 1).is_err());
        state.binding(1, 0).unwrap();
        assert!(state.retired(1, 1).is_err());
        state.retired(1, 0).unwrap();
        assert!(state.born(1, 0).is_err());
    }

    #[test]
    fn generic_typed_budget_counts_both_markers_and_primitives() {
        let f = graph_frame();
        let (carrier, _, state) = graph_roles(&f, 100).unwrap();
        let trace = Trace::new_generic(&carrier, state);
        assert!(trace.check_budget(MAX_EVENTS - 2).is_ok());
        assert!(trace.check_budget(MAX_EVENTS - 1).is_err());
        let old = Trace::new(&carrier);
        assert!(old.check_budget(MAX_EVENTS).is_ok()); // preserve fixed mode
    }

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
