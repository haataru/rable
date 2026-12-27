//! Separate bounded decoded two-loan packet diagnostic. Actual CALL carries
//! distinct handles in RDI/RSI and RET restores the exact handles in RAX/RDX,
//! in formal order. No emitter, host launch or public build.
use super::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PairMachineHolder {
    pub local: u16,
    pub shape: u16,
    pub access: ScopedMachineAccess,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PairMachineAbi {
    EntryU8,
    UnitPair([PairMachineHolder; 2]),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PairMachineCallSite {
    pub offset: u32,
    pub block: u16,
    pub op: u16,
    pub callee: u16,
    pub lenders: [u16; 2],
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PairMachineEdge {
    pub start: u32,
    pub end: u32,
    pub value: u16,
    pub block: u16,
    pub op: Option<u16>,
    pub begin: bool,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PairMachineFrame {
    pub function: u16,
    pub frame_size: u32,
    pub slot_offset: u32,
    pub slot_words: u16,
    pub marker_slot: u16,
    pub owners: Vec<TypedSampleOwner>,
    pub copies: Vec<TypedSampleCopy>,
    pub markers: Vec<ComposedTypedMarkerSite>,
    pub edges: Vec<PairMachineEdge>,
    pub primitives: Vec<TypedSampleCallSite>,
    pub calls: Vec<PairMachineCallSite>,
    pub abi: PairMachineAbi,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PairMachinePlan {
    pub entry: u16,
    pub frames: Vec<PairMachineFrame>,
    pub shapes: Vec<TypedGraphShape>,
    pub max_growth_responses: u16,
    pub event_bound: usize,
    pub max_depth: usize,
    pub max_activations: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PairMachineBinding {
    pub caller: u64,
    pub callee: u64,
    pub caller_function: u16,
    pub call: PairMachineCallSite,
    pub holders: [PairMachineHolder; 2],
    pub identities: [u64; 2],
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PairMachineBoundary {
    pub edge: PairMachineEdge,
    pub function: u16,
    pub binding: PairMachineBinding,
    pub snapshots: [ResourceFixtureSnapshot; 2],
    pub ordinary_events_before: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PairMachineReturn {
    pub activation: u64,
    pub function: u16,
    /// Independently observed order of the actual two hidden return registers.
    pub identities: [u64; 2],
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PairMachineObservation {
    pub machine: ComposedTypedObservation,
    pub packets: Vec<PairMachineBoundary>,
    pub hidden_returns: Vec<PairMachineReturn>,
}
impl FrameRoles for PairMachineFrame {
    fn owners(&self) -> &[TypedSampleOwner] {
        &self.owners
    }
    fn copies(&self) -> &[TypedSampleCopy] {
        &self.copies
    }
}
fn distinct(a: [u64; 2]) -> bool {
    a[0] != 0 && a[1] != 0 && a[0] != a[1]
}
fn ordered_tokens(actual: [u64; 2], expected: &[u64]) -> bool {
    distinct(actual) && expected == actual
}
fn allowed(access: ScopedMachineAccess, op: ResourceFixturePrimitive) -> bool {
    use ResourceFixturePrimitive::*;
    matches!(op, Cap | Len | Read)
        || access == ScopedMachineAccess::Exclusive && matches!(op, Grow | Push)
}
impl PairMachineFrame {
    fn holder(&self, local: u16) -> Option<PairMachineHolder> {
        match self.abi {
            PairMachineAbi::UnitPair(h) => h.into_iter().find(|h| h.local == local),
            _ => None,
        }
    }
    fn resource_frame(
        &self,
        shapes: &GenericTypedState,
        frames: &BTreeMap<u16, Self>,
    ) -> Result<ResourceGraphFrame, String> {
        if self.slot_words == 0
            || self.slot_words > 256
            || self.marker_slot.checked_add(1) != Some(self.slot_words)
            || self.owners.len() > 256
            || self.copies.len() > 256
            || self.markers.is_empty()
            || self.markers.len() > MAX_EVENTS
            || self.edges.len() > MAX_EVENTS
            || self.primitives.len() > MAX_EVENTS
            || self.calls.len() > MAX_EVENTS
        {
            return err("pair frame extent outside bound");
        }
        let mut roles = vec![ResourceFixtureRole::U64; usize::from(self.slot_words)];
        let mut extents = Vec::new();
        for o in &self.owners {
            if shapes.width(o.shape) != Some(o.stride) || o.slot >= self.marker_slot {
                return err("pair owner width or slot differs");
            }
            roles[usize::from(o.slot)] = ResourceFixtureRole::Owner;
            extents.push((o.local, o.slot, 1u16));
        }
        for c in &self.copies {
            if shapes.width(c.shape) != Some(c.width) {
                return err("pair Copy width differs");
            }
            extents.push((c.local, c.slot, c.width.div_ceil(8)));
        }
        extents.sort_unstable_by_key(|s| s.0);
        let mut next = 0u16;
        for (i, (local, slot, words)) in extents.into_iter().enumerate() {
            if i != usize::from(local) || slot != next || words == 0 {
                return err("pair exact role geometry differs");
            }
            next = next.checked_add(words).ok_or("pair slot overflow")?;
        }
        if next != self.marker_slot {
            return err("pair marker slot geometry differs");
        }
        let (result, params) = match self.abi {
            PairMachineAbi::EntryU8 => {
                (ResourceGraphResult::Scalar(ResourceFixtureRole::U8), vec![])
            }
            PairMachineAbi::UnitPair(h) => {
                let a = self.owner(h[0].local)?;
                let b = self.owner(h[1].local)?;
                if a.local == b.local || a.shape != h[0].shape || b.shape != h[1].shape {
                    return err("pair exact distinct holder roles differ");
                }
                // Source ABI Unit is internal here. The private pair
                // observer checks the separate hidden RAX/RDX at RET.
                (ResourceGraphResult::Unit, vec![a.slot, b.slot])
            }
        };
        let mut sites = BTreeSet::new();
        let mut ranges = Vec::new();
        let mut enters = 0;
        let mut returns = 0;
        let mut wanted = BTreeSet::new();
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
                return err("pair ordinary marker differs");
            }
            enters += usize::from(m.phase == ComposedTypedPhase::Enter);
            returns += usize::from(m.phase == ComposedTypedPhase::Return);
            if m.phase == ComposedTypedPhase::Enter
                && matches!(self.abi, PairMachineAbi::UnitPair(_))
            {
                wanted.insert((m.block, None, true));
            }
            ranges.push((m.start, m.end));
        }
        if enters != 1 || returns == 0 {
            return err("pair missing entry/return");
        }
        let mut calls = Vec::new();
        let mut ps = BTreeSet::new();
        for p in &self.primitives {
            let o = self.owner(p.owner)?;
            let lane = matches!(
                p.operation,
                ResourceFixturePrimitive::Push | ResourceFixturePrimitive::Read
            );
            if lane != p.lane.is_some()
                || p.lane.is_some_and(|l| l >= o.stride)
                || self
                    .holder(p.owner)
                    .is_some_and(|h| !allowed(h.access, p.operation))
                || !sites.contains(&(p.block, Some(p.instruction), ComposedTypedPhase::Local))
                || !ps.insert((p.block, p.instruction, p.ordinal))
            {
                return err("pair primitive source/permission differs");
            }
            ranges.push((
                p.offset,
                p.offset.checked_add(5).ok_or("pair primitive extent")?,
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
        let mut cs = BTreeSet::new();
        for c in &self.calls {
            if !cs.insert((c.block, c.op))
                || !sites.contains(&(c.block, Some(c.op), ComposedTypedPhase::Call))
                || !sites.contains(&(c.block, Some(c.op), ComposedTypedPhase::Resume))
                || c.lenders[0] == c.lenders[1]
            {
                return err("pair call site differs");
            }
            let callee = frames.get(&c.callee).ok_or("pair callee absent")?;
            let PairMachineAbi::UnitPair(holders) = callee.abi else {
                return err("pair callee has wrong ABI");
            };
            let mut args = Vec::new();
            for (local, holder) in c.lenders.into_iter().zip(holders) {
                let o = self.owner(local)?;
                if self.holder(local).is_some() || o.shape != holder.shape {
                    return err("pair forwarded holder or changed shape");
                }
                args.push(ResourceFixtureArgument::Take(o.slot));
            }
            wanted.insert((c.block, Some(c.op), false));
            ranges.push((
                c.offset,
                c.offset.checked_add(5).ok_or("pair direct call extent")?,
            ));
            calls.push(ResourceGraphSite {
                offset: c.offset,
                target: ResourceGraphTarget::Function(c.callee),
                owner: None,
                block: c.block,
                instruction: c.op,
                arguments: args,
                owner_result: None,
            });
        }
        if self.markers.iter().any(|m| {
            matches!(
                m.phase,
                ComposedTypedPhase::Call | ComposedTypedPhase::Resume
            ) && m.op.is_none_or(|op| !cs.contains(&(m.block, op)))
        }) {
            return err("pair extra call marker");
        }
        for e in &self.edges {
            if e.start >= e.end || e.value == 0 || !wanted.remove(&(e.block, e.op, e.begin)) {
                return err("pair packet edge differs");
            }
            ranges.push((e.start, e.end));
        }
        if !wanted.is_empty() {
            return err("pair missing packet edge");
        }
        ranges.sort_unstable();
        if ranges.windows(2).any(|p| p[0].1 > p[1].0) {
            return err("pair compiled marker/call overlap");
        }
        Ok(ResourceGraphFrame {
            function: self.function,
            frame_size: self.frame_size,
            slot_offset: self.slot_offset,
            slot_words: self.slot_words,
            roles,
            calls,
            parameter_slots: params,
            result,
            return_owner: None,
            return_origin: None,
        })
    }
}
#[derive(Clone)]
struct Pending {
    site: PairMachineCallSite,
    ids: [u64; 2],
    before: Vec<ResourceFixtureSnapshot>,
    child: Option<u64>,
    returned: bool,
    ended: bool,
}
#[derive(Default)]
struct PairedActivation {
    entered: bool,
    started: bool,
    seen: BTreeSet<u16>,
    incoming: Option<PairMachineBinding>,
    call: Option<Pending>,
    // Some(None) denotes root return; Some(Some(ids)) denotes exact pair.
    terminal: Option<Option<[u64; 2]>>,
    group: Vec<ComposedTypedPrimitiveObservation>,
}
struct PendingPrimitive {
    activation: u64,
    function: u16,
    site: TypedSampleCallSite,
    owners_before: Vec<ComposedTypedOwnerBinding>,
}
pub(in super::super) struct PairTrace {
    frames: BTreeMap<u16, PairMachineFrame>,
    state: GenericTypedState,
    activations: BTreeMap<u64, PairedActivation>,
    primitive: Option<PendingPrimitive>,
    events: Vec<ComposedTypedEvent>,
    packets: Vec<PairMachineBoundary>,
    hidden_returns: Vec<PairMachineReturn>,
    root: u16,
    event_bound: usize,
    max_depth: usize,
    max_activations: usize,
}
fn actual_pair(cpu: &Cpu<'_>) -> Result<[u64; 2], String> {
    let tokens = [cpu.reg(R::RAX)?, cpu.reg(R::RDX)?];
    if !distinct(tokens) {
        return err("pair hidden registers are zero or duplicate");
    }
    Ok(tokens)
}
fn packet_snapshots(
    live: &[ResourceFixtureSnapshot],
    ids: [u64; 2],
) -> Result<[ResourceFixtureSnapshot; 2], String> {
    let snapshot = |id| {
        live.iter()
            .find(|r| r.id == id)
            .cloned()
            .ok_or("pair live identity missing".to_owned())
    };
    Ok([snapshot(ids[0])?, snapshot(ids[1])?])
}
fn content_ok(
    before: &[ResourceFixtureSnapshot],
    after: &[ResourceFixtureSnapshot],
    binding: &PairMachineBinding,
) -> bool {
    before.len() == after.len()
        && before.iter().zip(after).all(|(a, b)| {
            if a == b {
                return true;
            }
            let Some(i) = binding.identities.iter().position(|&id| id == a.id) else {
                return false;
            };
            a.id == b.id
                && binding.holders[i].access == ScopedMachineAccess::Exclusive
                && b.capacity >= a.capacity
                && b.bytes.starts_with(&a.bytes)
        })
}

impl PairTrace {
    fn budget(&self, watch: &Watch) -> Result<(), String> {
        if self
            .events
            .len()
            .checked_add(watch.events.len())
            .and_then(|n| n.checked_add(self.packets.len()))
            .and_then(|n| n.checked_add(self.hidden_returns.len()))
            .is_none_or(|n| n > self.event_bound)
        {
            return err("pair trace exceeds bound");
        }
        Ok(())
    }
    pub(in super::super) fn check_suspended(
        &self,
        watch: &Watch,
        cpu: &Cpu<'_>,
    ) -> Result<(), String> {
        for f in watch.stack.iter().rev().skip(1) {
            frozen_role_writes(recent(cpu, f.activation)?)?;
        }
        if let Some(f) = watch.stack.last() {
            let a = self
                .activations
                .get(&f.activation)
                .ok_or("pair activation absent")?;
            if a.started
                && a.terminal.is_none()
                && let PairMachineAbi::UnitPair(holders) = self.frames[&f.function].abi
            {
                for h in holders {
                    let slot = self.frames[&f.function].owner(h.local)?.slot;
                    if recent(cpu, f.activation)?[usize::from(slot)] != 0 {
                        return err("pair live holder cell was written");
                    }
                }
            }
        }
        Ok(())
    }
    pub(in super::super) fn enter_frame(&mut self, watch: &Watch) -> Result<(), String> {
        let f = watch.stack.last().ok_or("pair entering frame absent")?;
        if watch.stack.len() > self.max_depth
            || watch.next_activation as usize > self.max_activations
            || self.activations.contains_key(&f.activation)
        {
            return err("pair activation bound exceeded");
        }
        let mut state = PairedActivation::default();
        if watch.stack.len() == 1 {
            if f.function != self.root || f.activation != 0 || !f.args.is_empty() {
                return err("pair root activation differs");
            }
        } else {
            let parent = &watch.stack[watch.stack.len() - 2];
            let p = self
                .activations
                .get_mut(&parent.activation)
                .and_then(|a| a.call.as_mut())
                .ok_or("pair callee without Call marker")?;
            let [raw_a, raw_b] = f.args.as_slice() else {
                return err("pair callee arity differs");
            };
            let ids = [watch.handle(*raw_a)?.id, watch.handle(*raw_b)?.id];
            let PairMachineAbi::UnitPair(holders) = self.frames[&f.function].abi else {
                return err("pair callee ABI differs");
            };
            if p.site.callee != f.function || p.child.is_some() || ids != p.ids || !distinct(ids) {
                return err("actual pair child tokens differ");
            }
            p.child = Some(f.activation);
            state.incoming = Some(PairMachineBinding {
                caller: parent.activation,
                callee: f.activation,
                caller_function: parent.function,
                call: p.site,
                holders,
                identities: ids,
            });
        }
        self.activations.insert(f.activation, state);
        self.budget(watch)
    }
    pub(in super::super) fn enter_helper(
        &mut self,
        watch: &Watch,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
        target: u16,
        site: &ResourceGraphSite,
        args: &[u64],
    ) -> Result<(), String> {
        let f = watch.stack.last().ok_or("pair caller absent")?;
        let p = self
            .activations
            .get(&f.activation)
            .and_then(|a| a.call.as_ref())
            .ok_or("actual pair call lacks phase")?;
        let desc = &self.frames[&f.function];
        let offset = i
            .ip()
            .checked_sub(watch.functions[&f.function].0)
            .ok_or("pair direct call offset")?;
        let [a, b] = args else {
            return err("pair CALL arity differs");
        };
        let ids = [watch.handle(*a)?.id, watch.handle(*b)?.id];
        let slots = [
            desc.owner(p.site.lenders[0])?.slot,
            desc.owner(p.site.lenders[1])?.slot,
        ];
        if ids != p.ids
            || !distinct(ids)
            || p.child.is_some()
            || target != p.site.callee
            || offset != u64::from(p.site.offset)
            || site.block != p.site.block
            || site.instruction != p.site.op
            || !exact_writes(recent(cpu, f.activation)?, &slots)
        {
            return err("pair CALL did not clear exact two original lenders");
        }
        reset_recent(cpu, f.activation)
    }
    pub(in super::super) fn closing_tokens(
        &self,
        watch: &Watch,
        cpu: &Cpu<'_>,
        f: &Active,
    ) -> Result<Option<BTreeSet<u64>>, String> {
        let desc = &self.frames[&f.function];
        let PairMachineAbi::UnitPair(holders) = desc.abi else {
            return Ok(None);
        };
        let st = self
            .activations
            .get(&f.activation)
            .ok_or("pair closing activation absent")?;
        let terminal = st
            .terminal
            .flatten()
            .ok_or("pair closing without terminal marker")?;
        let raw = actual_pair(cpu)?;
        if !ordered_tokens(raw, &f.args)
            || [watch.handle(raw[0])?.id, watch.handle(raw[1])?.id] != terminal
        {
            return err("pair closing exchanged or replaced actual hidden token");
        }
        let a = cleared_transfer(
            &f.cells[usize::from(desc.owner(holders[0].local)?.slot)],
            raw[0],
        )?;
        let b = cleared_transfer(
            &f.cells[usize::from(desc.owner(holders[1].local)?.slot)],
            raw[1],
        )?;
        if a == b {
            return err("pair closing duplicate in-flight tokens");
        }
        Ok(Some(BTreeSet::from([a, b])))
    }
    pub(in super::super) fn return_frame(
        &mut self,
        watch: &Watch,
        cpu: &Cpu<'_>,
        f: &Active,
        tracker: &RoleWrites,
    ) -> Result<(), String> {
        let desc = &self.frames[&f.function];
        let st = self
            .activations
            .remove(&f.activation)
            .ok_or("pair returning activation absent")?;
        let terminal = st
            .terminal
            .ok_or("pair actual RET without terminal marker")?;
        if !st.entered || st.call.is_some() || !st.group.is_empty() || self.primitive.is_some() {
            return err("pair actual RET with pending operation");
        }
        let slots = match (desc.abi, terminal) {
            (PairMachineAbi::EntryU8, None)
                if watch.stack.is_empty() && f.function == self.root =>
            {
                vec![]
            }
            (PairMachineAbi::UnitPair(h), Some(ids)) => {
                let raw = actual_pair(cpu)?;
                if !ordered_tokens(raw, &f.args)
                    || [watch.handle(raw[0])?.id, watch.handle(raw[1])?.id] != ids
                {
                    return err("pair actual RET hidden token order differs");
                }
                let parent = watch
                    .stack
                    .last()
                    .ok_or("pair returning child lacks caller")?;
                let p = self
                    .activations
                    .get_mut(&parent.activation)
                    .and_then(|a| a.call.as_mut())
                    .ok_or("pair return lacks caller pending")?;
                if p.child != Some(f.activation) || p.returned || p.ids != ids {
                    return err("pair returned activation or identities differ");
                }
                p.returned = true;
                self.hidden_returns.push(PairMachineReturn {
                    activation: f.activation,
                    function: f.function,
                    identities: ids,
                });
                vec![desc.owner(h[0].local)?.slot, desc.owner(h[1].local)?.slot]
            }
            _ => return err("pair actual RET role differs"),
        };
        if !exact_writes(
            tracker
                .recent
                .as_deref()
                .ok_or("pair terminal writes absent")?,
            &slots,
        ) {
            return err("pair RET changed roles outside exact holder clears");
        }
        self.budget(watch)
    }
    pub(in super::super) fn enter_primitive(
        &mut self,
        watch: &Watch,
        i: &Instruction,
        role: u16,
        op: ResourceFixturePrimitive,
    ) -> Result<(), String> {
        let f = watch.stack.last().ok_or("pair primitive frame absent")?;
        let st = self
            .activations
            .get(&f.activation)
            .ok_or("pair primitive activation absent")?;
        let desc = &self.frames[&f.function];
        if self.primitive.is_some() || !st.entered || st.call.is_some() || st.terminal.is_some() {
            return err("pair primitive outside ordinary local phase");
        }
        let offset = i
            .ip()
            .checked_sub(watch.functions[&f.function].0)
            .ok_or("pair primitive offset")?;
        let site = *desc
            .primitives
            .iter()
            .find(|p| u64::from(p.offset) == offset)
            .ok_or("pair primitive call site absent")?;
        if site.operation != op
            || desc.owner(site.owner)?.slot != role
            || desc
                .holder(site.owner)
                .is_some_and(|h| !allowed(h.access, op))
            || st.group.last().is_some_and(|e| {
                (e.site.block, e.site.instruction) != (site.block, site.instruction)
                    || e.site.ordinal >= site.ordinal
            })
        {
            return err("pair primitive role, permission or order differs");
        }
        self.primitive = Some(PendingPrimitive {
            activation: f.activation,
            function: f.function,
            site,
            owners_before: observed_owners(&self.frames, &self.state, watch)?,
        });
        Ok(())
    }
    pub(in super::super) fn finish_primitive(
        &mut self,
        watch: &Watch,
        op: ResourceFixturePrimitive,
        id: u64,
        argument: Option<u64>,
        result: i64,
        before: Vec<ResourceFixtureSnapshot>,
    ) -> Result<(), String> {
        let p = self
            .primitive
            .take()
            .ok_or("pair missing pending primitive")?;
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
            return err("pair primitive result or owner differs");
        }
        match op {
            ResourceFixturePrimitive::New => self.state.born(id, role.shape)?,
            ResourceFixturePrimitive::Release => self.state.retired(id, role.shape)?,
            _ => self.state.binding(id, role.shape)?,
        }
        let event = ComposedTypedPrimitiveObservation {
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
            .ok_or("pair primitive activation missing")?
            .group
            .push(event.clone());
        self.events.push(ComposedTypedEvent::Primitive(event));
        self.budget(watch)
    }

    fn packet_edge(
        &mut self,
        watch: &Watch,
        cpu: &mut Cpu<'_>,
        edge: PairMachineEdge,
    ) -> Result<(), String> {
        let f = watch.stack.last().ok_or("pair edge frame absent")?;
        let desc = &self.frames[&f.function];
        let st = self
            .activations
            .get(&f.activation)
            .ok_or("pair edge activation absent")?;
        if st.terminal.is_some()
            || !st.group.is_empty()
            || known_word(cpu, f.slot + 8 * u64::from(desc.marker_slot))? != u64::from(edge.value)
        {
            return err("pair actual edge store/order differs");
        }
        watch.boundary(cpu, f, &BTreeSet::new())?;
        watch.verify_maps(cpu, None)?;
        let owners = observed_owners(&self.frames, &self.state, watch)?;
        let live = observed_live(&self.state, watch, &owners)?;
        let binding = if edge.begin {
            let b = st
                .incoming
                .clone()
                .ok_or("pair start lacks incoming packet")?;
            let parent = watch
                .stack
                .iter()
                .rev()
                .nth(1)
                .ok_or("pair start lacks parent")?;
            let p = self
                .activations
                .get(&parent.activation)
                .and_then(|a| a.call.as_ref())
                .ok_or("pair start lacks caller")?;
            let current = owners
                .iter()
                .filter(|o| o.activation == f.activation)
                .collect::<Vec<_>>();
            if st.entered
                || st.started
                || b.caller != parent.activation
                || b.callee != f.activation
                || p.child != Some(f.activation)
                || p.returned
                || current.len() != 2
                || p.before != live
            {
                return err("pair start is not atomic exact packet");
            }
            for (i, h) in b.holders.iter().enumerate() {
                if !current
                    .iter()
                    .any(|o| o.local == h.local && o.shape == h.shape && o.id == b.identities[i])
                    || owners
                        .iter()
                        .any(|o| o.activation == b.caller && o.local == b.call.lenders[i])
                    || recent(cpu, f.activation)?[usize::from(desc.owner(h.local)?.slot)] != 255
                {
                    return err("pair holder relocation differs");
                }
            }
            self.activations
                .get_mut(&f.activation)
                .ok_or("pair activation missing")?
                .started = true;
            b
        } else {
            let p = st.call.as_ref().ok_or("pair end lacks pending call")?;
            let callee = p.child.ok_or("pair end before child CALL")?;
            let PairMachineAbi::UnitPair(holders) = self.frames[&p.site.callee].abi else {
                return err("pair end invalid child ABI");
            };
            let b = PairMachineBinding {
                caller: f.activation,
                callee,
                caller_function: f.function,
                call: p.site,
                holders,
                identities: p.ids,
            };
            if !p.returned
                || p.ended
                || (edge.block, edge.op) != (p.site.block, Some(p.site.op))
                || !content_ok(&p.before, &live, &b)
                || !exact_writes(
                    recent(cpu, f.activation)?,
                    &[
                        desc.marker_slot,
                        desc.owner(p.site.lenders[0])?.slot,
                        desc.owner(p.site.lenders[1])?.slot,
                    ],
                )
            {
                return err("pair end lacks exact atomic lender restoration");
            }
            for (i, local) in p.site.lenders.iter().enumerate() {
                if !owners.iter().any(|o| {
                    o.activation == f.activation
                        && o.local == *local
                        && o.id == b.identities[i]
                        && o.shape == holders[i].shape
                }) {
                    return err("pair end returned wrong lender identity");
                }
            }
            self.activations
                .get_mut(&f.activation)
                .and_then(|a| a.call.as_mut())
                .ok_or("pair end caller missing")?
                .ended = true;
            b
        };
        let snapshots = packet_snapshots(&live, binding.identities)?;
        self.packets.push(PairMachineBoundary {
            edge,
            function: f.function,
            binding,
            snapshots,
            ordinary_events_before: self.events.len(),
        });
        reset_recent(cpu, f.activation)?;
        self.budget(watch)
    }
    pub(in super::super) fn observe_marker(
        &mut self,
        watch: &Watch,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
    ) -> Result<(), String> {
        self.check_suspended(watch, cpu)?;
        let Some(f) = watch.stack.last() else {
            return Ok(());
        };
        let desc = &self.frames[&f.function];
        let mask = recent(cpu, f.activation)?;
        let bits = *mask
            .get(usize::from(desc.marker_slot))
            .ok_or("pair marker slot missing")?;
        if bits == 0 {
            return Ok(());
        }
        if bits != 255 || self.primitive.is_some() || f.prologue < 3 || !f.body || f.closing != 0 {
            return err("pair marker not complete active frame write");
        }
        let offset = i
            .ip()
            .checked_sub(watch.functions[&f.function].0)
            .ok_or("pair marker offset")?;
        if let Some(edge) = desc
            .edges
            .iter()
            .find(|e| (u64::from(e.start)..u64::from(e.end)).contains(&offset))
            .copied()
        {
            return self.packet_edge(watch, cpu, edge);
        }
        let marker = *desc
            .markers
            .iter()
            .find(|m| (u64::from(m.start)..u64::from(m.end)).contains(&offset))
            .ok_or("pair marker outside captured range")?;
        if known_word(cpu, f.slot + 8 * u64::from(desc.marker_slot))? != u64::from(marker.value) {
            return err("pair marker value differs");
        }
        let st = self
            .activations
            .get(&f.activation)
            .ok_or("pair marker activation absent")?;
        if st.terminal.is_some()
            || st.seen.contains(&marker.value)
            || st.entered == (marker.phase == ComposedTypedPhase::Enter)
        {
            return err("pair marker order differs");
        }
        if marker.phase == ComposedTypedPhase::Local {
            complete_typed_group(&self.state, desc, &st.group, marker)?;
        } else if !st.group.is_empty() {
            return err("pair control marker mixed with primitive group");
        }
        watch.boundary(cpu, f, &BTreeSet::new())?;
        watch.verify_maps(cpu, None)?;
        let owners = observed_owners(&self.frames, &self.state, watch)?;
        let live = observed_live(&self.state, watch, &owners)?;
        let copies = observed_copies(&self.frames, &self.state, watch, cpu)?;
        let current = owners
            .iter()
            .filter(|o| o.activation == f.activation)
            .collect::<Vec<_>>();
        let mut pending = None;
        let mut terminal = None;
        match marker.phase {
            ComposedTypedPhase::Enter => {
                if st.call.is_some() || copies.iter().any(|c| c.activation == f.activation) {
                    return err("pair entry has unexpected Copy or call");
                }
                match desc.abi {
                    PairMachineAbi::EntryU8 if !current.is_empty() || st.started => {
                        return err("pair root entry not empty");
                    }
                    PairMachineAbi::UnitPair(_)
                        if !st.started
                            || current.len() != 2
                            || !exact_writes(mask, &[desc.marker_slot]) =>
                    {
                        return err("pair entry lacks both holders/atomic marker");
                    }
                    _ => (),
                }
            }
            ComposedTypedPhase::Local => {
                if st.call.is_some() {
                    return err("pair local before complete restoration");
                }
            }
            ComposedTypedPhase::Call => {
                if st.call.is_some() || !exact_writes(mask, &[desc.marker_slot]) {
                    return err("pair Call marker altered roles");
                }
                let call = *desc
                    .calls
                    .iter()
                    .find(|c| c.block == marker.block && Some(c.op) == marker.op)
                    .ok_or("pair Call not in descriptor")?;
                let id = |local| {
                    current
                        .iter()
                        .find(|o| o.local == local)
                        .map(|o| o.id)
                        .ok_or("pair lender not live")
                };
                let ids = [id(call.lenders[0])?, id(call.lenders[1])?];
                if !distinct(ids) {
                    return err("pair call lenders alias");
                }
                pending = Some(Pending {
                    site: call,
                    ids,
                    before: live.clone(),
                    child: None,
                    returned: false,
                    ended: false,
                });
            }
            ComposedTypedPhase::Resume => {
                let p = st.call.as_ref().ok_or("pair Resume lacks call")?;
                if !p.ended
                    || !p.returned
                    || (marker.block, marker.op) != (p.site.block, Some(p.site.op))
                    || !exact_writes(mask, &[desc.marker_slot])
                {
                    return err("pair Resume before exact LoanEnd");
                }
            }
            ComposedTypedPhase::Return => {
                if st.call.is_some() || !exact_writes(mask, &[desc.marker_slot]) {
                    return err("pair Return with changed roles");
                }
                terminal = Some(match desc.abi {
                    PairMachineAbi::EntryU8 if current.is_empty() => None,
                    PairMachineAbi::UnitPair(h) if current.len() == 2 => {
                        let incoming = st
                            .incoming
                            .as_ref()
                            .ok_or("pair return lacks incoming identity")?;
                        for (i, holder) in h.iter().enumerate() {
                            if !current
                                .iter()
                                .any(|o| o.local == holder.local && o.id == incoming.identities[i])
                            {
                                return err("pair terminal holder identity differs");
                            }
                        }
                        Some(incoming.identities)
                    }
                    _ => return err("pair terminal role extent differs"),
                });
            }
        }
        let st = self
            .activations
            .get_mut(&f.activation)
            .ok_or("pair activation missing")?;
        st.seen.insert(marker.value);
        st.entered = true;
        st.group.clear();
        if let Some(p) = pending {
            st.call = Some(p);
        }
        if marker.phase == ComposedTypedPhase::Resume {
            st.call = None;
        }
        if let Some(t) = terminal {
            st.terminal = Some(t);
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
        if !self.activations.is_empty()||self.primitive.is_some()||self.state.active_len()!=0||self.events.last().is_none_or(|e|!matches!(e,ComposedTypedEvent::Boundary(b) if b.function==self.root&&b.activation==0&&b.site.phase==ComposedTypedPhase::Return&&b.live.is_empty())){return err("pair trace lacks exact root cleanup");}
        Ok(())
    }
}
type PairCatalog = (
    GenericTypedState,
    BTreeMap<u16, PairMachineFrame>,
    Vec<ResourceGraphFrame>,
);
fn catalog_pair(plan: &PairMachinePlan) -> Result<PairCatalog, String> {
    let state = GenericTypedState::new(&plan.shapes)?;
    if plan.frames.len() < 2
        || plan.frames.len() > 64
        || plan.max_growth_responses > 3
        || plan.event_bound == 0
        || plan.event_bound > MAX_EVENTS
        || plan.max_depth == 0
        || plan.max_depth > MAX_DEPTH
        || plan.max_activations == 0
        || plan.max_activations > MAX_EVENTS
    {
        return err("pair plan outside bounded profile");
    }
    let mut frames = BTreeMap::new();
    let mut values = BTreeSet::new();
    let mut count = 0usize;
    for frame in &plan.frames {
        if frame.owners.len() > 256
            || frame.copies.len() > 256
            || frame.markers.len() > MAX_EVENTS
            || frame.edges.len() > MAX_EVENTS
            || frame.primitives.len() > MAX_EVENTS
            || frame.calls.len() > MAX_EVENTS
        {
            return err("pair frame metadata outside bounds");
        }
        if frames.insert(frame.function, frame.clone()).is_some()
            || frame.function >= 64
            || (frame.function == plan.entry) != (frame.abi == PairMachineAbi::EntryU8)
        {
            return err("pair frame identity differs");
        }
        count = count
            .checked_add(frame.markers.len())
            .and_then(|n| n.checked_add(frame.edges.len()))
            .and_then(|n| n.checked_add(frame.primitives.len()))
            .and_then(|n| n.checked_add(frame.calls.len()))
            .ok_or("pair static metadata overflow")?;
        if count > MAX_EVENTS {
            return err("pair static metadata exceeds bound");
        }
        for value in frame
            .markers
            .iter()
            .map(|m| m.value)
            .chain(frame.edges.iter().map(|m| m.value))
        {
            if !values.insert(value) {
                return err("pair marker not globally unique");
            }
        }
    }
    let resource = frames
        .values()
        .map(|f| f.resource_frame(&state, &frames))
        .collect::<Result<Vec<_>, _>>()?;
    Ok((state, frames, resource))
}
#[doc(hidden)]
pub fn model_closed_scoped_pair_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &PairMachinePlan,
    allocations: &[ResourceFixtureAllocation],
) -> Result<PairMachineObservation, String> {
    if bytes.len() > 16 * 1024 * 1024
        || fuel > 5_000_000
        || allocations.len() > usize::from(plan.max_growth_responses)
    {
        return err("pair model outside bounded profile");
    }
    let (state, frames, resource) = catalog_pair(plan)?;
    let (resource_frames, functions, primitives) = graph::catalog(bytes, plan.entry, &resource)?;
    for f in frames.values() {
        let (lo, hi) = functions[&f.function];
        if f.markers.iter().any(|m| u64::from(m.end) > hi - lo)
            || f.edges.iter().any(|e| u64::from(e.end) > hi - lo)
        {
            return err("pair marker exceeds linked function extent");
        }
    }
    let trace = PairTrace {
        frames,
        state,
        activations: BTreeMap::new(),
        primitive: None,
        events: vec![],
        packets: vec![],
        hidden_returns: vec![],
        root: plan.entry,
        event_bound: plan.event_bound,
        max_depth: plan.max_depth,
        max_activations: plan.max_activations,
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
        composed: None,
        mutation: None,
        text: None,
        pair: Some(trace),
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
        return err("pair model lacks complete root cleanup");
    }
    let trace = watch.pair.take().ok_or("pair observer missing")?;
    trace.finish(&watch)?;
    let consumed = watch.allocation_events();
    let unused = allocations
        .len()
        .checked_sub(consumed)
        .ok_or("pair allocation response count differs")?;
    Ok(PairMachineObservation {
        machine: ComposedTypedObservation {
            elf,
            events: trace.events,
            resource_events: watch.events,
            allocations_consumed: consumed,
            unused_allocations: unused,
            retired: watch.retired,
        },
        packets: trace.packets,
        hidden_returns: trace.hidden_returns,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn catalog() -> PairMachinePlan {
        use ComposedTypedPhase::*;
        let m = |start: u32, value, op, phase| ComposedTypedMarkerSite {
            start,
            end: start + 3,
            block: 0,
            op,
            phase,
            value,
        };
        let owners = vec![
            TypedSampleOwner {
                local: 0,
                slot: 0,
                shape: 0,
                stride: 1,
            },
            TypedSampleOwner {
                local: 1,
                slot: 1,
                shape: 1,
                stride: 1,
            },
        ];
        let root = PairMachineFrame {
            function: 0,
            frame_size: 32,
            slot_offset: 0,
            slot_words: 3,
            marker_slot: 2,
            owners,
            copies: vec![],
            markers: vec![
                m(1, 1, None, Enter),
                m(5, 2, Some(0), Call),
                m(20, 4, Some(0), Resume),
                m(24, 5, None, Return),
            ],
            edges: vec![PairMachineEdge {
                start: 16,
                end: 19,
                value: 3,
                block: 0,
                op: Some(0),
                begin: false,
            }],
            primitives: vec![],
            calls: vec![PairMachineCallSite {
                offset: 10,
                block: 0,
                op: 0,
                callee: 1,
                lenders: [0, 1],
            }],
            abi: PairMachineAbi::EntryU8,
        };
        let holders = [
            PairMachineHolder {
                local: 0,
                shape: 0,
                access: ScopedMachineAccess::Shared,
            },
            PairMachineHolder {
                local: 1,
                shape: 1,
                access: ScopedMachineAccess::Exclusive,
            },
        ];
        let child = PairMachineFrame {
            function: 1,
            markers: vec![m(5, 7, None, Enter), m(9, 8, None, Return)],
            edges: vec![PairMachineEdge {
                start: 1,
                end: 4,
                value: 6,
                block: 0,
                op: None,
                begin: true,
            }],
            calls: vec![],
            abi: PairMachineAbi::UnitPair(holders),
            ..root.clone()
        };
        PairMachinePlan {
            entry: 0,
            frames: vec![root, child],
            shapes: vec![
                TypedGraphShape {
                    shape: 0,
                    width: 1,
                    bool_lanes: vec![],
                },
                TypedGraphShape {
                    shape: 1,
                    width: 1,
                    bool_lanes: vec![],
                },
            ],
            max_growth_responses: 0,
            event_bound: 32,
            max_depth: 2,
            max_activations: 2,
        }
    }
    #[test]
    fn exact_pair_catalog_rejects_aliases_swapped_nominal_roles_forwarding_and_missing_edges() {
        let p = catalog();
        let (_, _, r) = catalog_pair(&p).unwrap();
        assert_eq!(r[1].parameter_slots, [0, 1]);
        assert_eq!(
            r[0].calls[0].arguments,
            [
                ResourceFixtureArgument::Take(0),
                ResourceFixtureArgument::Take(1)
            ]
        );
        assert_eq!(r[1].result, ResourceGraphResult::Unit);
        for lenders in [[0, 0], [1, 0]] {
            let mut bad = p.clone();
            bad.frames[0].calls[0].lenders = lenders;
            assert!(catalog_pair(&bad).is_err());
        }
        let mut bad = p.clone();
        bad.frames[1].edges.clear();
        assert!(catalog_pair(&bad).is_err());
        let mut bad = p.clone();
        bad.frames[1].edges[0].value = 3;
        assert!(catalog_pair(&bad).is_err());
        let mut bad = p.clone();
        bad.frames[1].edges[0].end = 6;
        assert!(catalog_pair(&bad).is_err());
        let mut bad = p.clone();
        bad.frames[1].calls = p.frames[0].calls.clone();
        bad.frames[1].markers.extend(
            p.frames[0]
                .markers
                .iter()
                .filter(|m| m.op.is_some())
                .copied(),
        );
        assert!(catalog_pair(&bad).is_err());
        for operation in [
            ResourceFixturePrimitive::Push,
            ResourceFixturePrimitive::Grow,
            ResourceFixturePrimitive::Release,
            ResourceFixturePrimitive::New,
        ] {
            let mut bad = p.clone();
            bad.frames[1].markers.push(ComposedTypedMarkerSite {
                start: 20,
                end: 23,
                block: 0,
                op: Some(0),
                phase: ComposedTypedPhase::Local,
                value: 9,
            });
            bad.frames[1].primitives.push(TypedSampleCallSite {
                offset: 14,
                operation,
                owner: 0,
                block: 0,
                instruction: 0,
                ordinal: 0,
                lane: (operation == ResourceFixturePrimitive::Push).then_some(0),
            });
            assert!(catalog_pair(&bad).is_err());
        }
    }
    #[test]
    fn pair_tokens_and_contents_preserve_both_holders_and_every_peer() {
        assert!(!distinct([3, 3]));
        assert!(!distinct([3, 0]));
        assert!(distinct([3, 4]));
        assert!(ordered_tokens([3, 4], &[3, 4]));
        assert!(!ordered_tokens([4, 3], &[3, 4]));
        assert!(!ordered_tokens([3, 3], &[3, 3]));
        let p = catalog();
        let PairMachineAbi::UnitPair(holders) = p.frames[1].abi else {
            panic!("missing pair")
        };
        let binding = PairMachineBinding {
            caller: 0,
            callee: 1,
            caller_function: 0,
            call: p.frames[0].calls[0],
            holders,
            identities: [1, 2],
        };
        let before = vec![
            ResourceFixtureSnapshot {
                id: 1,
                capacity: 4,
                bytes: vec![2],
            },
            ResourceFixtureSnapshot {
                id: 2,
                capacity: 4,
                bytes: vec![7],
            },
            ResourceFixtureSnapshot {
                id: 3,
                capacity: 2,
                bytes: vec![9],
            },
        ];
        let mut after = before.clone();
        after[1].capacity = 8;
        after[1].bytes.push(8);
        assert!(content_ok(&before, &after, &binding));
        after[0].bytes.push(3);
        assert!(!content_ok(&before, &after, &binding));
        after[0] = before[0].clone();
        after[2].bytes[0] = 4;
        assert!(!content_ok(&before, &after, &binding));
        after[2] = before[2].clone();
        after[1].bytes[0] = 3;
        assert!(!content_ok(&before, &after, &binding));
        assert!(exact_writes(&[255, 255, 0, 255], &[0, 1, 3]));
        assert!(!exact_writes(&[255, 0, 0, 255], &[0, 1, 3]));
        assert!(!exact_writes(&[255, 255, 1, 255], &[0, 1, 3]));
    }
}
