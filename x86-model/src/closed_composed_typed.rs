//! Compiler-bound multi-activation typed observation over the existing
//! closed resource machine model. Owner-only helper signatures, no host.
use super::{typed::GenericTypedState, *};
#[path = "scoped_typed_observer.rs"]
mod scoped;
pub use scoped::*;
#[path = "closed_scoped_pair.rs"]
pub(super) mod pair;
pub use pair::*;
#[path = "closed_composed_mutation.rs"]
mod mixed_mutation;
pub use mixed_mutation::*;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ComposedTypedPhase {
    Enter,
    Local,
    Call,
    Return,
    Resume,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ComposedTypedMarkerSite {
    pub start: u32,
    pub end: u32,
    pub block: u16,
    pub op: Option<u16>,
    pub phase: ComposedTypedPhase,
    pub value: u16,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ComposedTypedCallSite {
    pub offset: u32,
    pub block: u16,
    pub op: u16,
    pub callee: u16,
    pub take: Option<u16>,
    pub dest: u16,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ComposedTypedAbi {
    EntryU8,
    FreshOwner {
        shape: u16,
        return_local: u16,
    },
    TakeReturnOwner {
        shape: u16,
        param: u16,
        return_local: u16,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComposedTypedFixtureFrame {
    pub function: u16,
    pub frame_size: u32,
    pub slot_offset: u32,
    pub slot_words: u16,
    pub owners: Vec<TypedSampleOwner>,
    pub copies: Vec<TypedSampleCopy>,
    pub marker_slot: u16,
    pub markers: Vec<ComposedTypedMarkerSite>,
    pub primitives: Vec<TypedSampleCallSite>,
    pub calls: Vec<ComposedTypedCallSite>,
    pub abi: ComposedTypedAbi,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComposedTypedFixturePlan {
    pub entry: u16,
    pub frames: Vec<ComposedTypedFixtureFrame>,
    pub shapes: Vec<TypedGraphShape>,
    pub max_growth_responses: u16,
    pub event_bound: usize,
    pub max_depth: usize,
    pub max_activations: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ComposedTypedOwnerBinding {
    pub activation: u64,
    pub function: u16,
    pub local: u16,
    pub shape: u16,
    pub stride: u16,
    pub id: u64,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComposedTypedCopyBinding {
    pub activation: u64,
    pub function: u16,
    pub copy: TypedSampleCopyObservation,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComposedTypedBoundary {
    pub activation: u64,
    pub function: u16,
    pub site: ComposedTypedMarkerSite,
    pub owners: Vec<ComposedTypedOwnerBinding>,
    pub live: Vec<ResourceFixtureSnapshot>,
    pub copies: Vec<ComposedTypedCopyBinding>,
    pub resource_event_count: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComposedTypedPrimitiveObservation {
    pub activation: u64,
    pub function: u16,
    pub site: TypedSampleCallSite,
    pub owner_id: u64,
    pub argument: Option<u64>,
    pub result: i64,
    pub before: Vec<ResourceFixtureSnapshot>,
    pub after: Vec<ResourceFixtureSnapshot>,
    pub owners_before: Vec<ComposedTypedOwnerBinding>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ComposedTypedEvent {
    Boundary(ComposedTypedBoundary),
    Primitive(ComposedTypedPrimitiveObservation),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComposedTypedObservation {
    pub elf: ElfObservation,
    pub events: Vec<ComposedTypedEvent>,
    pub resource_events: Vec<ResourceGraphEvent>,
    pub allocations_consumed: usize,
    pub unused_allocations: usize,
    pub retired: Vec<u64>,
}

type ResultRole = (
    ResourceGraphResult,
    Option<u16>,
    Option<ResourceGraphReturnOrigin>,
    Vec<u16>,
);
impl ComposedTypedFixtureFrame {
    fn owner(&self, local: u16) -> Result<TypedSampleOwner, String> {
        self.owners
            .iter()
            .find(|o| o.local == local)
            .copied()
            .ok_or("composed typed owner local absent".into())
    }
    fn result(&self) -> Result<ResultRole, String> {
        use ComposedTypedAbi as B;
        match self.abi {
            B::EntryU8 => Ok((
                ResourceGraphResult::Scalar(ResourceFixtureRole::U8),
                None,
                None,
                vec![],
            )),
            B::FreshOwner {
                shape,
                return_local,
            } => {
                let o = self.owner(return_local)?;
                if o.shape != shape {
                    return err("composed typed fresh return shape differs");
                }
                Ok((
                    ResourceGraphResult::Owner,
                    Some(o.slot),
                    Some(ResourceGraphReturnOrigin::Fresh),
                    vec![],
                ))
            }
            B::TakeReturnOwner {
                shape,
                param,
                return_local,
            } => {
                let f = self.owner(param)?;
                let o = self.owner(return_local)?;
                if f.shape != shape || o.shape != shape {
                    return err("composed typed formal/return shape differs");
                }
                Ok((
                    ResourceGraphResult::Owner,
                    Some(o.slot),
                    Some(ResourceGraphReturnOrigin::TransferParam(f.slot)),
                    vec![f.slot],
                ))
            }
        }
    }
    fn resource_frame(
        &self,
        shapes: &GenericTypedState,
        frames: &BTreeMap<u16, Self>,
        scoped: bool,
    ) -> Result<ResourceGraphFrame, String> {
        if self.slot_words == 0
            || self.slot_words > 256
            || self.marker_slot.checked_add(1) != Some(self.slot_words)
            || self.markers.is_empty()
            || self.markers.len() > MAX_EVENTS
            || self.primitives.len() > MAX_EVENTS
            || self.calls.len() > MAX_EVENTS
        {
            return err("composed typed frame extent outside bounds");
        }
        let mut roles = vec![ResourceFixtureRole::U64; usize::from(self.slot_words)];
        let mut extents = Vec::new();
        for o in &self.owners {
            if shapes.width(o.shape) != Some(o.stride) || o.slot >= self.marker_slot {
                return err("composed typed owner shape or slot differs");
            }
            roles[usize::from(o.slot)] = ResourceFixtureRole::Owner;
            extents.push((o.local, o.slot, 1u16));
        }
        for c in &self.copies {
            if shapes.width(c.shape) != Some(c.width) {
                return err("composed typed Copy shape or width differs");
            }
            extents.push((c.local, c.slot, c.width.div_ceil(8)));
        }
        extents.sort_unstable_by_key(|s| s.0);
        let mut next = 0u16;
        for (index, (local, slot, words)) in extents.into_iter().enumerate() {
            if usize::from(local) != index || slot != next || words == 0 {
                return err("composed typed exact local geometry differs");
            }
            next = next
                .checked_add(words)
                .ok_or("composed typed slot overflow")?;
        }
        if next != self.marker_slot {
            return err("composed typed local extent lacks final marker");
        }
        let mut sites = BTreeSet::new();
        let mut ranges = Vec::new();
        let mut enter = 0;
        let mut returns = 0;
        for m in &self.markers {
            let terminal = matches!(
                m.phase,
                ComposedTypedPhase::Enter | ComposedTypedPhase::Return
            );
            if m.op.is_none() != terminal
                || m.value == 0
                || m.start >= m.end
                || !sites.insert((m.block, m.op, m.phase))
            {
                return err("composed typed phase marker identity differs");
            }
            enter += usize::from(m.phase == ComposedTypedPhase::Enter);
            returns += usize::from(m.phase == ComposedTypedPhase::Return);
            ranges.push((m.start, m.end));
        }
        if enter != 1 || returns == 0 {
            return err("composed typed lacks entry/return marker");
        }
        let mut calls = Vec::new();
        let mut primitive_sites = BTreeSet::new();
        for p in &self.primitives {
            let o = self.owner(p.owner)?;
            let lane = matches!(
                p.operation,
                ResourceFixturePrimitive::Push | ResourceFixturePrimitive::Read
            );
            if lane != p.lane.is_some()
                || p.lane.is_some_and(|lane| lane >= o.stride)
                || !sites.contains(&(p.block, Some(p.instruction), ComposedTypedPhase::Local))
                || !primitive_sites.insert((p.block, p.instruction, p.ordinal))
            {
                return err("composed typed primitive source/site differs");
            }
            ranges.push((
                p.offset,
                p.offset
                    .checked_add(5)
                    .ok_or("composed typed call extent")?,
            ));
            calls.push(ResourceGraphSite {
                offset: p.offset,
                target: ResourceGraphTarget::Primitive(p.operation),
                owner: Some(o.slot),
                block: p.block,
                instruction: p.instruction,
                arguments: vec![],
                owner_result: None,
            });
        }
        let mut call_sites = BTreeSet::new();
        for c in &self.calls {
            if !call_sites.insert((c.block, c.op))
                || !sites.contains(&(c.block, Some(c.op), ComposedTypedPhase::Call))
                || !sites.contains(&(c.block, Some(c.op), ComposedTypedPhase::Resume))
            {
                return err("composed typed call/resume phase binding differs");
            }
            let dest = self.owner(c.dest)?;
            let callee = frames
                .get(&c.callee)
                .ok_or("composed typed helper absent")?;
            let args = match (callee.abi, c.take) {
                (ComposedTypedAbi::FreshOwner { shape, .. }, None) if shape == dest.shape => vec![],
                (ComposedTypedAbi::TakeReturnOwner { shape, .. }, Some(local))
                    if shape == dest.shape && (scoped == (local == c.dest)) =>
                {
                    let src = self.owner(local)?;
                    if src.shape != shape {
                        return err("composed typed call changed nominal owner shape");
                    }
                    vec![ResourceFixtureArgument::Take(src.slot)]
                }
                _ => return err("composed typed owner-only helper ABI differs"),
            };
            ranges.push((
                c.offset,
                c.offset
                    .checked_add(5)
                    .ok_or("composed typed helper extent")?,
            ));
            calls.push(ResourceGraphSite {
                offset: c.offset,
                target: ResourceGraphTarget::Function(c.callee),
                owner: None,
                block: c.block,
                instruction: c.op,
                arguments: args,
                owner_result: Some(dest.slot),
            });
        }
        if self.markers.iter().any(|m| {
            matches!(
                m.phase,
                ComposedTypedPhase::Call | ComposedTypedPhase::Resume
            ) && m.op.is_none_or(|op| !call_sites.contains(&(m.block, op)))
        }) {
            return err("composed typed extra call/resume marker");
        }
        ranges.sort_unstable();
        if ranges.windows(2).any(|p| p[0].1 > p[1].0) {
            return err("composed typed marker/call overlap");
        }
        let (result, return_owner, return_origin, parameter_slots) = self.result()?;
        Ok(ResourceGraphFrame {
            function: self.function,
            frame_size: self.frame_size,
            slot_offset: self.slot_offset,
            slot_words: self.slot_words,
            roles,
            calls,
            parameter_slots,
            result,
            return_owner,
            return_origin,
        })
    }
}
#[derive(Clone, Copy)]
struct PendingCall {
    site: ComposedTypedCallSite,
    taken: Option<u64>,
    child: Option<u64>,
    returned: Option<u64>,
}
#[derive(Default)]
struct Activation {
    entered: bool,
    seen: BTreeSet<u16>,
    call: Option<PendingCall>,
    terminal: Option<Option<u64>>,
    group: Vec<ComposedTypedPrimitiveObservation>,
}
struct PrimitivePending {
    activation: u64,
    function: u16,
    site: TypedSampleCallSite,
    owners_before: Vec<ComposedTypedOwnerBinding>,
}
pub(super) struct Trace {
    scope: Option<scoped::Scope>,
    frames: BTreeMap<u16, ComposedTypedFixtureFrame>,
    state: GenericTypedState,
    activations: BTreeMap<u64, Activation>,
    primitive: Option<PrimitivePending>,
    events: Vec<ComposedTypedEvent>,
    root: u16,
    event_bound: usize,
    max_depth: usize,
    max_activations: usize,
    mixed: Option<mixed_mutation::State>,
}
fn recent<'a>(cpu: &'a Cpu<'_>, activation: u64) -> Result<&'a [u8], String> {
    cpu.resource_frames
        .iter()
        .find(|r| r.activation == activation)
        .and_then(|r| r.recent.as_deref())
        .ok_or("composed typed freshness tracker absent".into())
}
fn reset_recent(cpu: &mut Cpu<'_>, activation: u64) -> Result<(), String> {
    cpu.resource_frames
        .iter_mut()
        .find(|r| r.activation == activation)
        .and_then(|r| r.recent.as_mut())
        .ok_or("composed typed freshness reset tracker absent")?
        .fill(0);
    Ok(())
}
fn exact_writes(recent: &[u8], slots: &[u16]) -> bool {
    slots.iter().all(|&s| usize::from(s) < recent.len())
        && recent.iter().enumerate().all(|(i, &bits)| {
            bits == if slots.iter().any(|&s| usize::from(s) == i) {
                255
            } else {
                0
            }
        })
}

fn frozen_role_writes(mask: &[u8]) -> Result<(), String> {
    if mask.iter().any(|&bits| bits != 0) {
        return err("composed typed suspended caller role changed");
    }
    Ok(())
}

trait FrameRoles {
    fn owners(&self) -> &[TypedSampleOwner];
    fn copies(&self) -> &[TypedSampleCopy];
    fn owner(&self, local: u16) -> Result<TypedSampleOwner, String> {
        self.owners()
            .iter()
            .find(|o| o.local == local)
            .copied()
            .ok_or("typed owner role absent".into())
    }
}
impl FrameRoles for ComposedTypedFixtureFrame {
    fn owners(&self) -> &[TypedSampleOwner] {
        &self.owners
    }
    fn copies(&self) -> &[TypedSampleCopy] {
        &self.copies
    }
}
fn observed_owners<F: FrameRoles>(
    frames: &BTreeMap<u16, F>,
    state: &GenericTypedState,
    watch: &Watch,
) -> Result<Vec<ComposedTypedOwnerBinding>, String> {
    let mut result = Vec::new();
    let mut ids = BTreeSet::new();
    for f in &watch.stack {
        let desc = frames
            .get(&f.function)
            .ok_or("composed typed active frame absent")?;
        for o in desc.owners() {
            let raw = f.cells[usize::from(o.slot)]
                .word
                .ok_or("composed typed owner slot uninitialized")?;
            if raw != 0 {
                let id = watch.handle(raw)?.id;
                state.binding(id, o.shape)?;
                if !ids.insert(id) {
                    return err("composed typed duplicate actual owner role");
                }
                result.push(ComposedTypedOwnerBinding {
                    activation: f.activation,
                    function: f.function,
                    local: o.local,
                    shape: o.shape,
                    stride: o.stride,
                    id,
                });
            }
        }
    }
    if ids.len() != state.active_len() {
        return err("composed typed global owner registry differs");
    }
    result.sort_unstable_by_key(|o| (o.activation, o.local));
    Ok(result)
}
fn observed_copies<F: FrameRoles>(
    frames: &BTreeMap<u16, F>,
    state: &GenericTypedState,
    watch: &Watch,
    cpu: &Cpu<'_>,
) -> Result<Vec<ComposedTypedCopyBinding>, String> {
    let mut result = Vec::new();
    for f in &watch.stack {
        let desc = &frames[&f.function];
        let tracker = cpu
            .resource_frames
            .iter()
            .find(|t| t.activation == f.activation)
            .ok_or("composed typed Copy tracker absent")?;
        let recent = tracker
            .recent
            .as_ref()
            .ok_or("composed typed Copy freshness absent")?;
        for c in desc.copies() {
            let start = 8 * usize::from(c.slot);
            let mut initialized = Vec::new();
            let mut freshly_written = Vec::new();
            for j in start..start + usize::from(c.width) {
                initialized.push(tracker.fresh[j / 8] & (1 << (j % 8)) != 0);
                freshly_written.push(recent[j / 8] & (1 << (j % 8)) != 0);
            }
            if initialized.iter().all(|&b| !b) {
                continue;
            }
            if initialized.iter().any(|&b| !b)
                || (freshly_written.iter().any(|&b| b) && freshly_written.iter().any(|&b| !b))
            {
                return err("composed typed partial Copy write at source boundary");
            }
            let mut bytes = Vec::new();
            for j in start..start + usize::from(c.width) {
                let addr = f
                    .slot
                    .checked_add(j as u64)
                    .ok_or("composed typed Copy offset overflow")?;
                bytes.push(
                    *cpu.stack
                        .get(&addr)
                        .ok_or("composed typed Copy byte unavailable")?,
                );
            }
            state.canonical(c.shape, &bytes)?;
            result.push(ComposedTypedCopyBinding {
                activation: f.activation,
                function: f.function,
                copy: TypedSampleCopyObservation {
                    local: c.local,
                    shape: c.shape,
                    bytes,
                    freshly_written,
                },
            });
        }
    }
    result.sort_unstable_by_key(|c| (c.activation, c.copy.local));
    Ok(result)
}
fn observed_live(
    state: &GenericTypedState,
    watch: &Watch,
    owners: &[ComposedTypedOwnerBinding],
) -> Result<Vec<ResourceFixtureSnapshot>, String> {
    let live = watch.snapshot();
    if live.len() != owners.len() {
        return err("composed typed global snapshot differs from owners");
    }
    for h in &live {
        let o = owners
            .iter()
            .find(|o| o.id == h.id)
            .ok_or("composed typed snapshot lacks exact owner")?;
        if !h.capacity.is_multiple_of(u64::from(o.stride))
            || !h.bytes.len().is_multiple_of(usize::from(o.stride))
        {
            return err("composed typed incomplete element at source boundary");
        }
        for data in h.bytes.chunks_exact(usize::from(o.stride)) {
            state.canonical(o.shape, data)?;
        }
    }
    Ok(live)
}
fn complete_typed_group(
    state: &GenericTypedState,
    desc: &impl FrameRoles,
    group: &[ComposedTypedPrimitiveObservation],
    marker: ComposedTypedMarkerSite,
) -> Result<(), String> {
    if group
        .iter()
        .any(|e| (e.site.block, Some(e.site.instruction)) != (marker.block, marker.op))
    {
        return err("composed typed primitive group belongs to another operation");
    }
    let lanes: Vec<_> = group.iter().filter(|e| e.site.lane.is_some()).collect();
    if let Some(first) = lanes.first() {
        let o = desc.owner(first.site.owner)?;
        let stride = usize::from(o.stride);
        if lanes.len() != stride
            || lanes.iter().enumerate().any(|(i, e)| {
                e.site.operation != first.site.operation
                    || e.site.owner != first.site.owner
                    || e.owner_id != first.owner_id
                    || e.site.lane != Some(i as u16)
            })
        {
            return err("composed typed byte access not one complete element");
        }
        let bytes = if first.site.operation == ResourceFixturePrimitive::Read {
            let start = first.argument.ok_or("composed typed read offset absent")?;
            if !start.is_multiple_of(u64::from(o.stride))
                || lanes
                    .iter()
                    .enumerate()
                    .any(|(i, e)| start.checked_add(i as u64) != e.argument)
            {
                return err("composed typed read offsets differ");
            }
            lanes
                .iter()
                .map(|e| u8::try_from(e.result).map_err(|_| "composed typed read byte"))
                .collect::<Result<Vec<_>, _>>()?
        } else {
            let old = first
                .before
                .iter()
                .find(|h| h.id == first.owner_id)
                .ok_or("composed typed push lacks prior owner")?;
            if !old.bytes.len().is_multiple_of(stride)
                || old
                    .bytes
                    .len()
                    .checked_add(stride)
                    .is_none_or(|n| n as u64 > old.capacity)
            {
                return err("composed typed push lacks complete element room");
            }
            lanes
                .iter()
                .map(|e| {
                    e.argument
                        .and_then(|a| u8::try_from(a).ok())
                        .ok_or("composed typed push byte")
                })
                .collect::<Result<Vec<_>, _>>()?
        };
        state.canonical(o.shape, &bytes)?;
    }
    Ok(())
}

impl Trace {
    fn budget(&self, watch: &Watch) -> Result<(), String> {
        if self
            .events
            .len()
            .checked_add(watch.events.len())
            .and_then(|n| n.checked_add(self.scope.as_ref().map_or(0, |s| s.events.len())))
            .and_then(|n| n.checked_add(self.mixed.as_ref().map_or(0, |m| m.event_count())))
            .is_none_or(|n| n > self.event_bound)
        {
            return err("composed typed actual trace bound exceeded");
        }
        Ok(())
    }
    pub(super) fn check_suspended(&self, watch: &Watch, cpu: &Cpu<'_>) -> Result<(), String> {
        if let Some(scope) = &self.scope {
            scope.check_holder(self, watch, cpu)?;
        }
        // The actual call hook clears the parent mask only after the
        // exact Take store. No write to a suspended role area is allowed.
        for f in watch.stack.iter().rev().skip(1) {
            frozen_role_writes(recent(cpu, f.activation)?)?;
        }
        Ok(())
    }
    fn owners(&self, watch: &Watch) -> Result<Vec<ComposedTypedOwnerBinding>, String> {
        observed_owners(&self.frames, &self.state, watch)
    }
    fn copies(
        &self,
        watch: &Watch,
        cpu: &Cpu<'_>,
    ) -> Result<Vec<ComposedTypedCopyBinding>, String> {
        observed_copies(&self.frames, &self.state, watch, cpu)
    }
    fn checked_live(
        &self,
        watch: &Watch,
        owners: &[ComposedTypedOwnerBinding],
    ) -> Result<Vec<ResourceFixtureSnapshot>, String> {
        observed_live(&self.state, watch, owners)
    }
    pub(super) fn enter_frame(&mut self, watch: &Watch) -> Result<(), String> {
        let f = watch
            .stack
            .last()
            .ok_or("composed typed new frame absent")?;
        if watch.stack.len() > self.max_depth
            || watch.next_activation as usize > self.max_activations
            || self.activations.contains_key(&f.activation)
        {
            return err("composed typed actual activation bound exceeded");
        }
        if watch.stack.len() == 1 {
            if f.function != self.root || f.activation != 0 || !f.args.is_empty() {
                return err("composed typed root activation differs");
            }
        } else {
            let parent = &watch.stack[watch.stack.len() - 2];
            let p = self
                .activations
                .get_mut(&parent.activation)
                .and_then(|a| a.call.as_mut())
                .ok_or("composed typed helper lacks Call marker")?;
            if p.site.callee != f.function || p.child.is_some() {
                return err("composed typed actual callee identity differs");
            }
            let actual = match f.args.as_slice() {
                [] => None,
                [raw] => Some(watch.handle(*raw)?.id),
                _ => return err("composed typed actual helper arity differs"),
            };
            if actual != p.taken {
                return err("composed typed actual helper owner differs");
            }
            p.child = Some(f.activation);
        }
        self.activations.insert(f.activation, Activation::default());
        self.budget(watch)
    }
    pub(super) fn enter_helper(
        &mut self,
        watch: &Watch,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
        target: u16,
        site: &ResourceGraphSite,
        args: &[u64],
    ) -> Result<(), String> {
        let f = watch
            .stack
            .last()
            .ok_or("composed typed caller frame absent")?;
        let desc = &self.frames[&f.function];
        let pending = self
            .activations
            .get(&f.activation)
            .and_then(|a| a.call)
            .ok_or("composed typed actual call lacks phase marker")?;
        let offset = i
            .ip()
            .checked_sub(watch.functions[&f.function].0)
            .ok_or("composed typed call extent")?;
        if u64::from(pending.site.offset) != offset
            || pending.site.callee != target
            || site.block != pending.site.block
            || site.instruction != pending.site.op
            || pending.child.is_some()
        {
            return err("composed typed actual direct call site differs");
        }
        let actual = match args {
            [] => None,
            [raw] => Some(watch.handle(*raw)?.id),
            _ => return err("composed typed helper arguments outside profile"),
        };
        if actual != pending.taken {
            return err("composed typed actual Take identity differs");
        }
        let slots = if let Some(local) = pending.site.take {
            vec![desc.owner(local)?.slot]
        } else {
            vec![]
        };
        if !exact_writes(recent(cpu, f.activation)?, &slots) {
            return err("composed typed call changed other roles");
        }
        // Existing Watch checked the actual cleared slot and argument.
        reset_recent(cpu, f.activation)
    }
    pub(super) fn return_frame(
        &mut self,
        watch: &Watch,
        f: &Active,
        tracker: &RoleWrites,
        raw: u64,
    ) -> Result<(), String> {
        let desc = &self.frames[&f.function];
        let state = self
            .activations
            .remove(&f.activation)
            .ok_or("composed typed returning activation absent")?;
        let terminal = state
            .terminal
            .ok_or("composed typed actual return lacks terminal marker")?;
        if !state.entered
            || state.call.is_some()
            || !state.group.is_empty()
            || self.primitive.is_some()
        {
            return err("composed typed frame returned with pending operation");
        }
        let (id, slots) = match desc.abi {
            ComposedTypedAbi::EntryU8 => (None, vec![]),
            ComposedTypedAbi::FreshOwner {
                shape,
                return_local,
            }
            | ComposedTypedAbi::TakeReturnOwner {
                shape,
                return_local,
                ..
            } => {
                let id = watch.handle(raw)?.id;
                self.state.binding(id, shape)?;
                (Some(id), vec![desc.owner(return_local)?.slot])
            }
        };
        if id != terminal
            || !exact_writes(
                tracker
                    .recent
                    .as_deref()
                    .ok_or("composed typed terminal tracker absent")?,
                &slots,
            )
        {
            return err("composed typed actual owner return/terminal clear differs");
        }
        if let Some(parent) = watch.stack.last() {
            let p = self
                .activations
                .get_mut(&parent.activation)
                .and_then(|a| a.call.as_mut())
                .ok_or("composed typed returned owner lacks caller phase")?;
            if p.child != Some(f.activation) || p.returned.is_some() || id.is_none() {
                return err("composed typed actual returned activation differs");
            }
            p.returned = id;
        } else if f.function != self.root || id.is_some() {
            return err("composed typed root return differs");
        }
        self.budget(watch)
    }
    pub(super) fn enter_primitive(
        &mut self,
        watch: &Watch,
        i: &Instruction,
        role: u16,
        op: ResourceFixturePrimitive,
    ) -> Result<(), String> {
        if self.enter_mutation_base(watch, i, role, op)? {
            return Ok(());
        }
        let f = watch
            .stack
            .last()
            .ok_or("composed typed primitive frame absent")?;
        let desc = &self.frames[&f.function];
        let state = self
            .activations
            .get(&f.activation)
            .ok_or("composed typed primitive activation absent")?;
        if self
            .scope
            .as_ref()
            .is_some_and(|s| !s.ready_for_op(f.activation))
            || self.primitive.is_some()
            || !state.entered
            || state.call.is_some()
            || state.terminal.is_some()
        {
            return err("composed typed primitive outside local operation");
        }
        let offset = i
            .ip()
            .checked_sub(watch.functions[&f.function].0)
            .ok_or("composed typed primitive extent")?;
        let site = *desc
            .primitives
            .iter()
            .find(|s| u64::from(s.offset) == offset)
            .ok_or("composed typed primitive site absent")?;
        if site.operation != op
            || desc.owner(site.owner)?.slot != role
            || state.group.last().is_some_and(|e| {
                (e.site.block, e.site.instruction) != (site.block, site.instruction)
                    || e.site.ordinal >= site.ordinal
            })
        {
            return err("composed typed actual primitive site, role or group order differs");
        }
        self.primitive = Some(PrimitivePending {
            activation: f.activation,
            function: f.function,
            site,
            owners_before: self.owners(watch)?,
        });
        Ok(())
    }
    pub(super) fn finish_primitive(
        &mut self,
        watch: &Watch,
        op: ResourceFixturePrimitive,
        id: u64,
        argument: Option<u64>,
        result: i64,
        before: Vec<ResourceFixtureSnapshot>,
    ) -> Result<(), String> {
        if self.mixed.as_ref().is_some_and(|m| m.pending_base()) {
            return self.finish_mutation_base(watch, op, id, argument, result, before);
        }
        let p = self
            .primitive
            .take()
            .ok_or("composed typed missing primitive pending")?;
        let role = self.frames[&p.function].owner(p.site.owner)?;
        if p.site.operation != op
            || (op != ResourceFixturePrimitive::New
                && !p.owners_before.iter().any(|o| {
                    o.activation == p.activation
                        && o.function == p.function
                        && o.local == role.local
                        && o.id == id
                }))
            || (op == ResourceFixturePrimitive::Push && result != 0)
        {
            return err("composed typed primitive result or owner differs");
        }
        match op {
            ResourceFixturePrimitive::New => self.state.born(id, role.shape)?,
            ResourceFixturePrimitive::Release => self.state.retired(id, role.shape)?,
            _ => self.state.binding(id, role.shape)?,
        }
        let observed = ComposedTypedPrimitiveObservation {
            activation: p.activation,
            function: p.function,
            site: p.site,
            owner_id: id,
            argument,
            result,
            before,
            after: watch.snapshot(),
            owners_before: p.owners_before,
        };
        self.activations
            .get_mut(&p.activation)
            .ok_or("composed typed primitive returned to missing frame")?
            .group
            .push(observed.clone());
        self.events.push(ComposedTypedEvent::Primitive(observed));
        self.budget(watch)
    }
    fn complete_group(
        &self,
        desc: &ComposedTypedFixtureFrame,
        group: &[ComposedTypedPrimitiveObservation],
        marker: ComposedTypedMarkerSite,
    ) -> Result<(), String> {
        complete_typed_group(&self.state, desc, group, marker)
    }
    pub(super) fn observe_marker(
        &mut self,
        watch: &Watch,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
    ) -> Result<(), String> {
        self.check_suspended(watch, cpu)?;
        if self.observe_mutation_marker(watch, cpu, i)? {
            return Ok(());
        }
        let Some(f) = watch.stack.last() else {
            return Ok(());
        };
        let desc = &self.frames[&f.function];
        let mask = recent(cpu, f.activation)?;
        let &bits = mask
            .get(usize::from(desc.marker_slot))
            .ok_or("composed typed marker slot outside actual frame")?;
        if bits == 0 {
            return Ok(());
        }
        if self.mixed.as_ref().is_some_and(|m| m.has_group()) {
            return err("composed mutation primitives crossed an ordinary marker");
        }
        if bits != 255 || self.primitive.is_some() || f.prologue < 3 || !f.body || f.closing != 0 {
            return err("composed typed marker not complete active frame write");
        }
        let offset = i
            .ip()
            .checked_sub(watch.functions[&f.function].0)
            .ok_or("composed typed marker offset")?;
        if let Some(edge) = self.scope.as_ref().and_then(|s| s.edge(f.function, offset)) {
            let mut s = self.scope.take().ok_or("scoped observer absent")?;
            s.boundary(self, watch, cpu, edge)?;
            self.scope = Some(s);
            return self.budget(watch);
        }
        let marker = *desc
            .markers
            .iter()
            .find(|m| (u64::from(m.start)..u64::from(m.end)).contains(&offset))
            .ok_or("composed typed marker outside exact source range")?;
        if known_word(cpu, f.slot + 8 * u64::from(desc.marker_slot))? != u64::from(marker.value) {
            return err("composed typed actual marker value differs");
        }
        let after_loan_edge = match &mut self.scope {
            Some(s) => s.ordinary(f.activation, f.function, marker)?,
            None => false,
        };
        if after_loan_edge && !exact_writes(mask, &[desc.marker_slot]) {
            return err("scoped data changed between paired markers");
        }
        let state = self
            .activations
            .get(&f.activation)
            .ok_or("composed typed marker activation absent")?;
        if state.terminal.is_some() || state.seen.contains(&marker.value) {
            return err("composed typed duplicate or postterminal activation marker");
        }
        if state.entered == (marker.phase == ComposedTypedPhase::Enter) {
            return err("composed typed entry phase order differs");
        }
        if marker.phase == ComposedTypedPhase::Local {
            self.complete_group(desc, &state.group, marker)?;
        } else if !state.group.is_empty() {
            return err("composed typed control marker contains primitive group");
        }
        watch.boundary(cpu, f, &BTreeSet::new())?;
        watch.verify_maps(cpu, None)?;
        let owners = self.owners(watch)?;
        let live = self.checked_live(watch, &owners)?;
        let copies = self.copies(watch, cpu)?;
        let current: Vec<_> = owners
            .iter()
            .filter(|o| o.activation == f.activation)
            .collect();
        let mut new_call = None;
        let mut terminal = None;
        match marker.phase {
            ComposedTypedPhase::Enter => {
                if state.call.is_some() || copies.iter().any(|c| c.activation == f.activation) {
                    return err(
                        "composed typed entry contains unexpected initialized Copy or call",
                    );
                }
                match desc.abi {
                    ComposedTypedAbi::TakeReturnOwner { shape, param, .. } => {
                        let actual = f
                            .args
                            .first()
                            .map(|&raw| watch.handle(raw).map(|h| h.id))
                            .transpose()?;
                        if current.len() != 1
                            || current[0].local != param
                            || current[0].shape != shape
                            || actual != Some(current[0].id)
                        {
                            return err("composed typed actual formal owner differs");
                        }
                    }
                    _ if !current.is_empty() => {
                        return err("composed typed empty entry contains an owner");
                    }
                    _ => (),
                }
            }
            ComposedTypedPhase::Local => {
                if state.call.is_some() {
                    return err("composed typed local marker during unresolved call");
                }
            }
            ComposedTypedPhase::Call => {
                if state.call.is_some() || !exact_writes(mask, &[desc.marker_slot]) {
                    return err("composed typed Call marker not exact pretransfer state");
                }
                let c = *desc
                    .calls
                    .iter()
                    .find(|c| c.block == marker.block && Some(c.op) == marker.op)
                    .ok_or("composed typed Call site absent")?;
                if self.scope.is_none() && current.iter().any(|o| o.local == c.dest) {
                    return err("composed typed call destination occupied");
                }
                let taken = match c.take {
                    Some(local) => Some(
                        current
                            .iter()
                            .find(|o| o.local == local)
                            .ok_or("composed typed Take not live at Call")?
                            .id,
                    ),
                    None => None,
                };
                new_call = Some(PendingCall {
                    site: c,
                    taken,
                    child: None,
                    returned: None,
                });
            }
            ComposedTypedPhase::Resume => {
                let call = state.call.ok_or("composed typed Resume lacks Call")?;
                let id = call
                    .returned
                    .ok_or("composed typed Resume before actual helper return")?;
                let dest = desc.owner(call.site.dest)?;
                if call.site.block != marker.block
                    || Some(call.site.op) != marker.op
                    || !current.iter().any(|o| o.local == dest.local && o.id == id)
                    || (!after_loan_edge && !exact_writes(mask, &[desc.marker_slot, dest.slot]))
                {
                    return err("composed typed returned owner not accepted at exact Resume");
                }
            }
            ComposedTypedPhase::Return => {
                if state.call.is_some() || !exact_writes(mask, &[desc.marker_slot]) {
                    return err("composed typed Return marker with unresolved call or extra write");
                }
                terminal = Some(match desc.abi {
                    ComposedTypedAbi::EntryU8 if current.is_empty() => None,
                    ComposedTypedAbi::FreshOwner { return_local, .. }
                    | ComposedTypedAbi::TakeReturnOwner { return_local, .. }
                        if current.len() == 1 && current[0].local == return_local =>
                    {
                        Some(current[0].id)
                    }
                    _ => return err("composed typed terminal marker owner roles differ"),
                });
            }
        }
        let state = self
            .activations
            .get_mut(&f.activation)
            .ok_or("composed typed marker activation disappeared")?;
        state.seen.insert(marker.value);
        state.entered = true;
        state.group.clear();
        if let Some(c) = new_call {
            state.call = Some(c);
        }
        if marker.phase == ComposedTypedPhase::Resume {
            state.call = None;
        }
        if let Some(value) = terminal {
            state.terminal = Some(value);
        }
        self.events
            .push(ComposedTypedEvent::Boundary(ComposedTypedBoundary {
                activation: f.activation,
                function: f.function,
                site: marker,
                owners,
                live,
                copies,
                resource_event_count: watch.events.len(),
            }));
        reset_recent(cpu, f.activation)?;
        self.budget(watch)
    }
    fn finish(&self, watch: &Watch) -> Result<(), String> {
        self.budget(watch)?;
        if self.mixed.as_ref().is_some_and(|m| !m.finished()) {
            return err("composed mutation unfinished group");
        }
        if !self.activations.is_empty()||self.primitive.is_some()||self.state.active_len()!=0
            ||self.events.last().is_none_or(|e|!matches!(e,ComposedTypedEvent::Boundary(b) if b.function==self.root&&b.activation==0&&b.site.phase==ComposedTypedPhase::Return&&b.live.is_empty())){
            return err("composed typed trace lacks complete root return/cleanup");
        }
        Ok(())
    }
}

/// Internal model-only observation. Callers must bind exact prepared source
/// descriptors to compiler-generated geometry and compare independent traces.
/// No host execution, supplied machine addresses, loans or new effects.
#[doc(hidden)]
pub fn model_closed_composed_typed_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &ComposedTypedFixturePlan,
    allocations: &[ResourceFixtureAllocation],
) -> Result<ComposedTypedObservation, String> {
    run(bytes, fuel, plan, allocations, None).map(|(observation, _)| observation)
}
fn run(
    bytes: &[u8],
    fuel: u64,
    plan: &ComposedTypedFixturePlan,
    allocations: &[ResourceFixtureAllocation],
    scope: Option<scoped::Scope>,
) -> Result<(ComposedTypedObservation, Option<scoped::Scope>), String> {
    run_inner(bytes, fuel, plan, allocations, scope, None)
        .map(|(observation, scope, _)| (observation, scope))
}
fn model_composed_internal(
    bytes: &[u8],
    fuel: u64,
    plan: &ComposedTypedFixturePlan,
    mixed: Option<&[ComposedMutationFixtureFrame]>,
    allocations: &[ResourceFixtureAllocation],
) -> Result<(ComposedTypedObservation, Vec<ComposedMutationBoundary>), String> {
    run_inner(bytes, fuel, plan, allocations, None, mixed)
        .map(|(ordinary, _, mutations)| (ordinary, mutations))
}
type ObservationModes = (
    ComposedTypedObservation,
    Option<scoped::Scope>,
    Vec<ComposedMutationBoundary>,
);
fn run_inner(
    bytes: &[u8],
    fuel: u64,
    plan: &ComposedTypedFixturePlan,
    allocations: &[ResourceFixtureAllocation],
    scope: Option<scoped::Scope>,
    mixed: Option<&[ComposedMutationFixtureFrame]>,
) -> Result<ObservationModes, String> {
    if scope.is_some() && mixed.is_some() {
        return err("scoped and mutation observers must not be mixed");
    }
    if bytes.len() > 16 * 1024 * 1024
        || fuel > 5_000_000
        || plan.frames.is_empty()
        || plan.frames.len() > 64
        || plan.max_growth_responses > 3
        || allocations.len() > usize::from(plan.max_growth_responses)
        || plan.event_bound == 0
        || plan.event_bound > MAX_EVENTS
        || plan.max_depth == 0
        || plan.max_depth > MAX_DEPTH
        || plan.max_activations == 0
        || plan.max_activations > MAX_EVENTS
    {
        return err("composed typed plan outside bounded profile");
    }
    let state = GenericTypedState::new(&plan.shapes)?;
    let mut frames = BTreeMap::new();
    let mut values = BTreeSet::new();
    let mut stored = 0usize;
    for frame in &plan.frames {
        if frame.owners.len() > 256
            || frame.copies.len() > 256
            || frame.markers.len() > MAX_EVENTS
            || frame.calls.len() > MAX_EVENTS
            || frame.primitives.len() > MAX_EVENTS
        {
            return err("composed typed static frame metadata exceeds bound");
        }
        if frames.insert(frame.function, frame.clone()).is_some()
            || frame.function >= 64
            || (frame.function == plan.entry) != (frame.abi == ComposedTypedAbi::EntryU8)
        {
            return err("composed typed frame numeric identity differs");
        }
        for marker in &frame.markers {
            if !values.insert(marker.value) {
                return err("composed typed static marker value not globally unique");
            }
        }
        stored = stored
            .checked_add(frame.markers.len())
            .and_then(|n| n.checked_add(frame.primitives.len()))
            .and_then(|n| n.checked_add(frame.calls.len()))
            .ok_or("composed typed static metadata overflow")?;
    }
    if stored > MAX_EVENTS {
        return err("composed typed static metadata bound exceeded");
    }
    let mut resource = frames
        .values()
        .map(|f| f.resource_frame(&state, &frames, scope.is_some()))
        .collect::<Result<Vec<_>, _>>()?;
    let mut mixed_state = mixed
        .map(|m| {
            mixed_mutation::State::prepare(m, &frames, &state, &mut resource, &mut values, stored)
        })
        .transpose()?;
    let (resource_frames, functions, primitives) = graph::catalog(bytes, plan.entry, &resource)?;
    if let Some(m) = &mut mixed_state {
        m.bind_symbols(bytes, &functions, &primitives)?;
    }
    for f in frames.values() {
        let (lo, hi) = functions[&f.function];
        if f.markers.iter().any(|m| u64::from(m.end) > hi - lo) {
            return err("composed typed marker outside linked function");
        }
    }
    if let Some(s) = &scope {
        s.bound(&functions)?;
    }
    let trace = Trace {
        scope,
        frames,
        state,
        activations: BTreeMap::new(),
        primitive: None,
        events: vec![],
        root: plan.entry,
        event_bound: plan.event_bound,
        max_depth: plan.max_depth,
        max_activations: plan.max_activations,
        mixed: mixed_state,
    };
    let mut watch = Watch {
        frames: resource_frames,
        functions,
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
        typed: None,
        composed: Some(trace),
        mutation: None,
        text: None,
        pair: None,
        root: plan.entry,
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
        return err("composed typed actual resource graph did not finish");
    }
    let mut trace = watch.composed.take().ok_or("composed typed trace absent")?;
    trace.finish(&watch)?;
    let consumed = watch.allocation_events();
    let unused = allocations
        .len()
        .checked_sub(consumed)
        .ok_or("composed typed allocation observation exceeds policy")?;
    let mutations = trace
        .mixed
        .take()
        .map_or_else(Vec::new, |m| m.into_boundaries());
    Ok((
        ComposedTypedObservation {
            elf,
            events: trace.events,
            resource_events: watch.events,
            allocations_consumed: consumed,
            unused_allocations: unused,
            retired: watch.retired,
        },
        trace.scope,
        mutations,
    ))
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn composed_typed_exact_role_writes_distinguish_suspended_and_transfer() {
        assert!(exact_writes(&[0, 255, 0, 255], &[1, 3]));
        assert!(!exact_writes(&[0, 1, 0, 255], &[1, 3]));
        assert!(!exact_writes(&[0, 255, 1, 255], &[1, 3]));
        assert!(exact_writes(&[0; 4], &[]));
    }
}
