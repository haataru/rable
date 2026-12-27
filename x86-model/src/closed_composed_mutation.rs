//! Separate composed mutation sidecar. Actual ordinary owner frame and
//! transfer observation remains the closed composed typed trace. Mutation
//! exits additionally bind complete old reads, exact storage-only calls,
//! outcome markers, Copy payload and unchanged suspended owner state.
use super::super::mutation::{
    finish_storage_mutation, validate_exit_group, validate_extra_preflight,
};
use super::*;
use TypedMutationCallGuard as G;
use TypedMutationMarkerOutcome as O;
use TypedMutationPrimitive as P;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComposedMutationFixtureFrame {
    pub function: u16,
    pub exits: Vec<TypedMutationExitSite>,
    pub markers: Vec<TypedMutationMarkerSite>,
    pub calls: Vec<TypedMutationCallSite>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComposedMutationFixturePlan {
    pub composed: ComposedTypedFixturePlan,
    pub mutations: Vec<ComposedMutationFixtureFrame>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComposedMutationBoundary {
    pub activation: u64,
    pub function: u16,
    pub site: TypedMutationMarkerSite,
    pub primitives: Vec<TypedMutationPrimitiveObservation>,
    pub owners: Vec<ComposedTypedOwnerBinding>,
    pub live: Vec<ResourceFixtureSnapshot>,
    pub copies: Vec<ComposedTypedCopyBinding>,
    pub ordinary_events_before: usize,
    pub resource_events_before: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComposedMutationObservation {
    pub ordinary: ComposedTypedObservation,
    pub mutations: Vec<ComposedMutationBoundary>,
}
struct Pending {
    activation: u64,
    function: u16,
    site: TypedMutationCallSite,
    owners: Vec<ComposedTypedOwnerBinding>,
}
struct Extra {
    pending: Pending,
    token: u64,
    argument: u64,
    second: u64,
    before: Vec<ResourceFixtureSnapshot>,
    target: (u64, u64),
    entry_sp: u64,
    return_ip: u64,
    recent: Vec<u8>,
}
pub(super) struct State {
    frames: BTreeMap<u16, ComposedMutationFixtureFrame>,
    symbols: BTreeMap<P, (u64, u64)>,
    pending: Option<Pending>,
    extra: Option<Extra>,
    group: Vec<TypedMutationPrimitiveObservation>,
    group_owner: Option<(u64, u16, TypedMutationSite, Vec<ComposedTypedOwnerBinding>)>,
    seen: BTreeSet<(u64, TypedMutationSite)>,
    boundaries: Vec<ComposedMutationBoundary>,
    events: usize,
}
fn active_bindings(
    owners: &[ComposedTypedOwnerBinding],
    activation: u64,
) -> Vec<TypedSampleOwnerBinding> {
    owners
        .iter()
        .filter(|o| o.activation == activation)
        .map(|o| TypedSampleOwnerBinding {
            local: o.local,
            shape: o.shape,
            stride: o.stride,
            id: o.id,
        })
        .collect()
}
fn template(e: TypedMutationExitSite) -> Vec<(P, Option<u16>, G)> {
    let mut group = vec![(P::Cap, None, G::Always), (P::Len, None, G::Always)];
    if e.operation.some_possible() {
        group.extend((0..e.stride).map(|l| (P::Read, Some(l), G::Some)));
        match e.operation {
            TypedMutationExitOperation::Pop => group.push((P::TruncateTail, None, G::Some)),
            TypedMutationExitOperation::Replace { .. } => {
                group.extend((0..e.stride).map(|l| (P::Write, Some(l), G::Some)))
            }
        }
        group.extend([(P::Len, None, G::Some), (P::Cap, None, G::Some)]);
    }
    group
}
impl State {
    pub(super) fn prepare(
        metadata: &[ComposedMutationFixtureFrame],
        frames: &BTreeMap<u16, ComposedTypedFixtureFrame>,
        state: &GenericTypedState,
        resource: &mut [ResourceGraphFrame],
        values: &mut BTreeSet<u16>,
        mut stored: usize,
    ) -> Result<Self, String> {
        let mut result = BTreeMap::new();
        let mut kinds = BTreeSet::new();
        for m in metadata {
            let frame = frames.get(&m.function).ok_or("mutation frame absent")?;
            let resource = resource
                .iter_mut()
                .find(|f| f.function == m.function)
                .ok_or("mutation resource frame absent")?;
            if m.exits.is_empty() || result.insert(m.function, m.clone()).is_some() {
                return err("duplicate or empty composed mutation frame");
            }
            stored = stored
                .checked_add(m.markers.len())
                .and_then(|n| n.checked_add(m.calls.len()))
                .ok_or("mutation metadata overflow")?;
            if stored > MAX_EVENTS || m.exits.len() > MAX_EVENTS {
                return err("composed mutation stored bound");
            }
            let mut ranges = frame
                .markers
                .iter()
                .map(|x| (x.start, x.end))
                .collect::<Vec<_>>();
            for offset in frame
                .primitives
                .iter()
                .map(|p| p.offset)
                .chain(frame.calls.iter().map(|p| p.offset))
            {
                ranges.push((
                    offset,
                    offset.checked_add(5).ok_or("ordinary offset overflow")?,
                ));
            }
            let mut sites = BTreeSet::new();
            for e in &m.exits {
                if !sites.insert(e.site()) {
                    return err("duplicate composed mutation exit");
                }
                kinds.insert(e.operation.kind());
                let owner = frame.owner(e.owner)?;
                let dest = frame
                    .copies
                    .iter()
                    .find(|c| c.local == e.dest)
                    .ok_or("mutation Copy destination absent")?;
                if owner.shape != e.shape
                    || owner.stride != e.stride
                    || dest.shape != e.shape
                    || dest.width != e.stride
                    || e.stride == 0
                    || state.width(e.shape) != Some(e.stride)
                    || e.some_block == e.none_block
                {
                    return err("composed mutation nominal extent differs");
                }
                if let TypedMutationExitOperation::Replace { index, range } = e.operation {
                    let expected = index
                        .checked_mul(u64::from(e.stride))
                        .and_then(|a| a.checked_add(u64::from(e.stride)).map(|b| (a, b)))
                        .filter(|(_, b)| *b <= 64);
                    if expected != range {
                        return err("composed mutation replacement range differs");
                    }
                }
                let marks = m
                    .markers
                    .iter()
                    .filter(|x| x.site == e.site())
                    .collect::<Vec<_>>();
                let some = marks.iter().filter(|x| x.outcome == O::Some).count();
                let none = marks.iter().filter(|x| x.outcome == O::None).count();
                if some != usize::from(e.operation.some_possible())
                    || none != 1
                    || marks.len() != some + none
                {
                    return err("composed mutation outcome markers differ");
                }
                let calls = m
                    .calls
                    .iter()
                    .filter(|c| c.site == e.site())
                    .collect::<Vec<_>>();
                let expected = template(*e);
                if calls.len() != expected.len() {
                    return err("composed mutation call count differs");
                }
                for (i, (c, (p, lane, guard))) in calls.iter().zip(expected).enumerate() {
                    if c.owner != e.owner
                        || usize::from(c.ordinal) != i
                        || (c.primitive, c.lane, c.guard) != (p, lane, guard)
                    {
                        return err("composed mutation exact primitive template differs");
                    }
                    if let Some(base) = p.original() {
                        resource.calls.push(ResourceGraphSite {
                            offset: c.offset,
                            target: ResourceGraphTarget::Primitive(base),
                            owner: Some(owner.slot),
                            block: e.block,
                            instruction: u16::MAX,
                            arguments: vec![],
                            owner_result: None,
                        });
                    }
                }
            }
            for c in &m.calls {
                if !sites.contains(&c.site) {
                    return err("mutation primitive lacks exact exit");
                }
                ranges.push((
                    c.offset,
                    c.offset
                        .checked_add(5)
                        .ok_or("mutation call offset overflow")?,
                ));
            }
            for marker in &m.markers {
                if !sites.contains(&marker.site)
                    || marker.start >= marker.end
                    || marker.value == 0
                    || !values.insert(marker.value)
                {
                    return err("mutation marker invalid or duplicate");
                }
                ranges.push((marker.start, marker.end));
            }
            ranges.sort_unstable();
            if ranges.windows(2).any(|p| p[0].1 > p[1].0) {
                return err("composed mutation overlaps captured site");
            }
        }
        if kinds != BTreeSet::from([TypedMutationExitKind::Pop, TypedMutationExitKind::Replace]) {
            return err("mixed mutation requires both captured exit kinds");
        }
        Ok(Self {
            frames: result,
            symbols: BTreeMap::new(),
            pending: None,
            extra: None,
            group: vec![],
            group_owner: None,
            seen: BTreeSet::new(),
            boundaries: vec![],
            events: 0,
        })
    }
    pub(super) fn bind_symbols(
        &mut self,
        bytes: &[u8],
        functions: &BTreeMap<u16, (u64, u64)>,
        primitives: &BTreeMap<ResourceFixturePrimitive, (u64, u64)>,
    ) -> Result<(), String> {
        let kinds = self
            .frames
            .values()
            .flat_map(|m| m.calls.iter().map(|c| c.primitive))
            .filter(|p| p.original().is_none())
            .collect::<BTreeSet<_>>();
        let names = kinds.iter().map(|p| p.name()).collect::<Vec<_>>();
        let ranges = bounded_resource_symbols(bytes, &names, 0)?;
        for (p, r) in kinds.into_iter().zip(ranges) {
            if functions
                .values()
                .chain(primitives.values())
                .any(|x| x.0 < r.1 && r.0 < x.1)
            {
                return err("composed mutation extra symbol overlaps known function");
            }
            self.symbols.insert(p, r);
        }
        for (&id, m) in &self.frames {
            let (lo, hi) = functions[&id];
            if m.calls.iter().any(|c| u64::from(c.offset) + 5 > hi - lo)
                || m.markers.iter().any(|c| u64::from(c.end) > hi - lo)
            {
                return err("mutation site outside linked function");
            }
        }
        Ok(())
    }
    fn site(&self, watch: &Watch, i: &Instruction) -> Option<TypedMutationCallSite> {
        let f = watch.stack.last()?;
        let offset = i.ip().checked_sub(watch.functions.get(&f.function)?.0)?;
        self.frames
            .get(&f.function)?
            .calls
            .iter()
            .find(|c| u64::from(c.offset) == offset)
            .copied()
    }
    fn exit(
        &self,
        function: u16,
        site: TypedMutationSite,
    ) -> Result<TypedMutationExitSite, String> {
        self.frames
            .get(&function)
            .and_then(|m| m.exits.iter().find(|e| e.site() == site))
            .copied()
            .ok_or("mutation exit absent".into())
    }
    pub(super) fn pending_base(&self) -> bool {
        self.pending.is_some()
    }
    pub(super) fn has_group(&self) -> bool {
        self.group_owner.is_some() || self.pending.is_some() || self.extra.is_some()
    }
    pub(super) fn finished(&self) -> bool {
        !self.has_group() && self.group.is_empty()
    }
    pub(super) fn event_count(&self) -> usize {
        self.events
    }
    pub(super) fn into_boundaries(self) -> Vec<ComposedMutationBoundary> {
        self.boundaries
    }
    fn begin(&mut self, p: Pending) -> Result<Pending, String> {
        if self.pending.is_some()
            || self.extra.is_some()
            || self.seen.contains(&(p.activation, p.site.site))
        {
            return err("mutation pending or duplicate site");
        }
        if let Some((a, f, s, owners)) = &self.group_owner {
            if (*a, *f, *s) != (p.activation, p.function, p.site.site)
                || *owners != p.owners
                || self
                    .group
                    .last()
                    .is_none_or(|x| x.site.ordinal >= p.site.ordinal)
            {
                return err("composed mutation primitive crossed group/owner");
            }
        } else {
            if !self.group.is_empty() || p.site.ordinal != 0 {
                return err("composed mutation group start differs");
            }
            self.group_owner = Some((p.activation, p.function, p.site.site, p.owners.clone()));
        }
        Ok(p)
    }
    #[allow(clippy::too_many_arguments)] // explicit actual observed ABI words and snapshots
    fn push(
        &mut self,
        p: Pending,
        id: u64,
        a: Option<u64>,
        b: Option<u64>,
        result: i64,
        before: Vec<ResourceFixtureSnapshot>,
        after: Vec<ResourceFixtureSnapshot>,
    ) -> Result<(), String> {
        self.events = self
            .events
            .checked_add(1)
            .ok_or("mutation event overflow")?;
        if self.events > MAX_EVENTS {
            return err("mutation event budget");
        }
        self.group.push(TypedMutationPrimitiveObservation {
            site: p.site,
            owner_id: id,
            argument: a,
            second_argument: b,
            result,
            before,
            after,
            owners_before: active_bindings(&p.owners, p.activation),
        });
        Ok(())
    }
}

impl Trace {
    fn mutation_pending(
        &self,
        watch: &Watch,
        site: TypedMutationCallSite,
    ) -> Result<Pending, String> {
        let f = watch.stack.last().ok_or("mutation active frame absent")?;
        let activation = self
            .activations
            .get(&f.activation)
            .ok_or("mutation before activation")?;
        if self.primitive.is_some()
            || !activation.entered
            || activation.call.is_some()
            || activation.terminal.is_some()
            || !activation.group.is_empty()
        {
            return err("mutation outside composed ordinary active phase");
        }
        Ok(Pending {
            activation: f.activation,
            function: f.function,
            site,
            owners: self.owners(watch)?,
        })
    }
    pub(super) fn enter_mutation_base(
        &mut self,
        watch: &Watch,
        i: &Instruction,
        role: u16,
        op: ResourceFixturePrimitive,
    ) -> Result<bool, String> {
        let Some(site) = self.mixed.as_ref().and_then(|m| m.site(watch, i)) else {
            if self.mixed.as_ref().is_some_and(|m| m.has_group()) {
                return err("ordinary primitive interrupted mutation group");
            }
            return Ok(false);
        };
        let p = self.mutation_pending(watch, site)?;
        if site.primitive.original() != Some(op)
            || self.frames[&p.function].owner(site.owner)?.slot != role
        {
            return err("mutation base role differs");
        }
        let m = self.mixed.as_mut().ok_or("mutation state absent")?;
        m.pending = Some(m.begin(p)?);
        Ok(true)
    }
    pub(super) fn finish_mutation_base(
        &mut self,
        watch: &Watch,
        op: ResourceFixturePrimitive,
        id: u64,
        a: Option<u64>,
        result: i64,
        before: Vec<ResourceFixtureSnapshot>,
    ) -> Result<(), String> {
        let m = self.mixed.as_mut().ok_or("mutation state absent")?;
        let p = m.pending.take().ok_or("mutation base pending absent")?;
        let role = self.frames[&p.function].owner(p.site.owner)?;
        if p.site.primitive.original() != Some(op)
            || !p.owners.iter().any(|o| {
                o.function == p.function
                    && o.activation == p.activation
                    && o.local == role.local
                    && o.id == id
            })
        {
            return err("mutation base identity differs");
        }
        self.state.binding(id, role.shape)?;
        m.push(p, id, a, None, result, before, watch.snapshot())?;
        self.budget(watch)
    }
    pub(in super::super) fn validate_mutation_entries(
        &self,
        image: &Image<'_>,
    ) -> Result<(), String> {
        if let Some(m) = &self.mixed {
            for &(start, end) in m.symbols.values() {
                if (start..end).contains(&image.entry) {
                    return err("composed mutation symbol aliases process entry");
                }
                image.instr(start)?;
            }
        }
        Ok(())
    }
    pub(in super::super) fn mutation_extra_pending(&self) -> bool {
        self.mixed.as_ref().is_some_and(|m| m.extra.is_some())
    }
    pub(in super::super) fn before_mutation_extra_call(
        &self,
        watch: &Watch,
        cpu: &Cpu<'_>,
        i: &Instruction,
        f: &Active,
    ) -> Result<bool, String> {
        let Some(m) = &self.mixed else {
            return Ok(false);
        };
        let Some(site) = m
            .site(watch, i)
            .filter(|c| c.primitive.original().is_none())
        else {
            return Ok(false);
        };
        let target = m
            .symbols
            .get(&site.primitive)
            .ok_or("mutation extra target absent")?;
        if m.pending.is_some()
            || m.extra.is_some()
            || i.mnemonic() != M::Call
            || i.op0_kind() != K::NearBranch64
            || i.next_ip() != i.ip() + 5
            || i.near_branch64() != target.0
        {
            return err("mutation extra direct site differs");
        }
        self.check_suspended(watch, cpu)?;
        watch.boundary(cpu, f, &BTreeSet::new())?;
        watch.verify_maps(cpu, None)?;
        Ok(true)
    }
    pub(in super::super) fn enter_mutation_extra_if_target(
        &mut self,
        watch: &Watch,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
    ) -> Result<(), String> {
        let Some(m) = &self.mixed else {
            return Ok(());
        };
        let Some((&p, &target)) = m.symbols.iter().find(|(_, r)| r.0 == cpu.ip) else {
            return Ok(());
        };
        let f = watch.stack.last().ok_or("mutation target without frame")?;
        let site = m.site(watch, i).ok_or("mutation extra site absent")?;
        if site.primitive != p
            || i.mnemonic() != M::Call
            || i.op0_kind() != K::NearBranch64
            || i.near_branch64() != target.0
            || i.next_ip() != i.ip() + 5
            || watch.runtime.is_some()
            || cpu.reg(R::RSP)?.checked_add(8) != Some(f.base)
            || cpu.reg(R::RBP)? != f.rbp
        {
            return err("mutation extra actual geometry differs");
        }
        let pending = self.mutation_pending(watch, site)?;
        let role = self.frames[&pending.function].owner(site.owner)?;
        let token = cpu.reg(R::RDI)?;
        let argument = cpu.reg(R::RSI)?;
        let second = cpu.reg(R::RDX)?;
        if token != Watch::slot(cpu, f, role.slot)? {
            return err("mutation extra actual token differs");
        }
        let handle = watch.handle(token)?;
        self.state.binding(handle.id, role.shape)?;
        let m = self.mixed.as_mut().ok_or("mutation state absent")?;
        let pending = m.begin(pending)?;
        validate_extra_preflight(
            m.exit(pending.function, site.site)?,
            p,
            site,
            argument,
            second,
            handle,
            &m.group,
        )?;
        watch.verify_maps(cpu, None)?;
        let fresh = recent(cpu, f.activation)?.to_vec();
        cpu.memory
            .as_mut()
            .ok_or("mutation memory absent")?
            .reset_resource_writes()?;
        m.extra = Some(Extra {
            pending,
            token,
            argument,
            second,
            before: watch.snapshot(),
            target,
            entry_sp: cpu.reg(R::RSP)?,
            return_ip: i.next_ip(),
            recent: fresh,
        });
        Ok(())
    }
    pub(in super::super) fn before_mutation_extra_instruction(
        &self,
        watch: &Watch,
        cpu: &Cpu<'_>,
        i: &Instruction,
    ) -> Result<(), String> {
        self.check_suspended(watch, cpu)?;
        let p = self
            .mixed
            .as_ref()
            .and_then(|m| m.extra.as_ref())
            .ok_or("mutation extra not pending")?;
        if !(p.target.0..p.target.1).contains(&cpu.ip)
            || matches!(i.mnemonic(), M::Syscall | M::Call)
            || recent(cpu, p.pending.activation)? != p.recent.as_slice()
        {
            return err("mutation escaped storage-only extra primitive");
        }
        Ok(())
    }
    pub(in super::super) fn after_mutation_extra_instruction(
        &mut self,
        watch: &mut Watch,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
    ) -> Result<(), String> {
        self.check_suspended(watch, cpu)?;
        let m = self.mixed.as_mut().ok_or("mutation state absent")?;
        let p = m.extra.as_ref().ok_or("mutation extra pending absent")?;
        if recent(cpu, p.pending.activation)? != p.recent.as_slice() {
            return err("mutation extra wrote caller roles");
        }
        if cpu.ip != p.return_ip {
            if !(p.target.0..p.target.1).contains(&cpu.ip) {
                return err("mutation extra escaped symbol");
            }
            return Ok(());
        }
        let p = m.extra.take().ok_or("mutation extra return absent")?;
        let f = watch.stack.last().ok_or("mutation active frame absent")?;
        if f.activation != p.pending.activation
            || i.mnemonic() != M::Ret
            || cpu.reg(R::RSP)? != p.entry_sp + 8
            || cpu.reg(R::RBP)? != f.rbp
            || cpu.reg(R::RAX)? != 0
        {
            return err("mutation extra return differs");
        }
        let id = finish_storage_mutation(
            watch,
            cpu,
            p.pending.site.primitive,
            p.token,
            p.argument,
            p.second,
        )?;
        m.push(
            p.pending,
            id,
            Some(p.argument),
            Some(p.second),
            0,
            p.before,
            watch.snapshot(),
        )?;
        self.budget(watch)
    }
    pub(super) fn observe_mutation_marker(
        &mut self,
        watch: &Watch,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
    ) -> Result<bool, String> {
        let Some(m) = &self.mixed else {
            return Ok(false);
        };
        let Some(f) = watch.stack.last() else {
            return Ok(false);
        };
        let Some(desc) = m.frames.get(&f.function) else {
            return Ok(false);
        };
        let ordinary = &self.frames[&f.function];
        let mask = recent(cpu, f.activation)?;
        let bits = *mask
            .get(usize::from(ordinary.marker_slot))
            .ok_or("mutation marker slot absent")?;
        if bits == 0 {
            return Ok(false);
        }
        let offset = i
            .ip()
            .checked_sub(watch.functions[&f.function].0)
            .ok_or("mutation marker offset")?;
        let Some(marker) = desc
            .markers
            .iter()
            .find(|m| (u64::from(m.start)..u64::from(m.end)).contains(&offset))
            .copied()
        else {
            return Ok(false);
        };
        if bits != 255
            || m.pending.is_some()
            || m.extra.is_some()
            || f.prologue < 3
            || !f.body
            || f.closing != 0
            || known_word(cpu, f.slot + 8 * u64::from(ordinary.marker_slot))?
                != u64::from(marker.value)
        {
            return err("mutation marker not full fresh write");
        }
        let a = self
            .activations
            .get(&f.activation)
            .ok_or("mutation activation absent")?;
        if !a.entered
            || a.call.is_some()
            || a.terminal.is_some()
            || !a.group.is_empty()
            || a.seen.contains(&marker.value)
        {
            return err("mutation marker in wrong composed phase");
        }
        let (activation, function, site, prior) = m
            .group_owner
            .as_ref()
            .ok_or("mutation marker missing group")?;
        if (*activation, *function, *site) != (f.activation, f.function, marker.site)
            || m.seen.contains(&(f.activation, marker.site))
        {
            return err("mutation marker wrong group/duplicate");
        }
        let e = m.exit(f.function, marker.site)?;
        let expected = template(e)
            .into_iter()
            .enumerate()
            .filter(|(_, (_, _, g))| *g == G::Always || marker.outcome == O::Some)
            .collect::<Vec<_>>();
        if expected.len() != m.group.len()
            || m.group
                .iter()
                .zip(expected)
                .any(|(actual, (ordinal, (primitive, lane, guard)))| {
                    usize::from(actual.site.ordinal) != ordinal
                        || (actual.site.primitive, actual.site.lane, actual.site.guard)
                            != (primitive, lane, guard)
                })
        {
            return err("mutation actual primitive order differs");
        }
        watch.boundary(cpu, f, &BTreeSet::new())?;
        watch.verify_maps(cpu, None)?;
        let owners = self.owners(watch)?;
        if owners != *prior {
            return err("mutation global owner roles changed");
        }
        let live = self.checked_live(watch, &owners)?;
        let copies = self.copies(watch, cpu)?;
        let active = active_bindings(&owners, f.activation);
        let active_copies = copies
            .iter()
            .filter(|c| c.activation == f.activation)
            .map(|c| c.copy.clone())
            .collect::<Vec<_>>();
        validate_exit_group(
            &self.state,
            &ordinary.owners,
            e,
            marker,
            &m.group,
            &live,
            &active,
            &active_copies,
            mask,
        )?;
        if copies
            .iter()
            .any(|c| c.activation != f.activation && c.copy.freshly_written.iter().any(|b| *b))
        {
            return err("mutation suspended copy changed");
        }
        let m = self.mixed.as_mut().ok_or("mutation state absent")?;
        m.events = m
            .events
            .checked_add(1)
            .ok_or("mutation marker budget overflow")?;
        m.seen.insert((f.activation, marker.site));
        m.boundaries.push(ComposedMutationBoundary {
            activation: f.activation,
            function: f.function,
            site: marker,
            primitives: std::mem::take(&mut m.group),
            owners,
            live,
            copies,
            ordinary_events_before: self.events.len(),
            resource_events_before: watch.events.len(),
        });
        m.group_owner = None;
        self.activations
            .get_mut(&f.activation)
            .ok_or("mutation activation disappeared")?
            .seen
            .insert(marker.value);
        reset_recent(cpu, f.activation)?;
        self.budget(watch)?;
        Ok(true)
    }
}

/// New model-only observer. Existing composed and one-frame modes cannot
/// select the sidecar. No executable publication or arbitrary symbols.
pub fn model_closed_composed_mutation_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &ComposedMutationFixturePlan,
    allocations: &[ResourceFixtureAllocation],
) -> Result<ComposedMutationObservation, String> {
    if plan.composed.frames.len() < 2 {
        return err("composed mutation requires multiple frames");
    }
    let (ordinary, mutations) = model_composed_internal(
        bytes,
        fuel,
        &plan.composed,
        Some(&plan.mutations),
        allocations,
    )?;
    Ok(ComposedMutationObservation {
        ordinary,
        mutations,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn frame(function: u16) -> ComposedTypedFixtureFrame {
        ComposedTypedFixtureFrame {
            function,
            frame_size: 64,
            slot_offset: 0,
            slot_words: 3,
            marker_slot: 2,
            owners: vec![TypedSampleOwner {
                local: 0,
                slot: 0,
                shape: 0,
                stride: 4,
            }],
            copies: vec![TypedSampleCopy {
                local: 1,
                slot: 1,
                shape: 0,
                width: 4,
            }],
            markers: vec![],
            primitives: vec![],
            calls: vec![],
            abi: if function == 0 {
                ComposedTypedAbi::EntryU8
            } else {
                ComposedTypedAbi::TakeReturnOwner {
                    shape: 0,
                    param: 0,
                    return_local: 0,
                }
            },
        }
    }
    fn mutation(function: u16, op: TypedMutationExitOperation) -> ComposedMutationFixtureFrame {
        let exit = TypedMutationExitSite {
            block: 1,
            owner: 0,
            dest: 1,
            shape: 0,
            stride: 4,
            some_block: 2,
            none_block: 3,
            operation: op,
        };
        let calls = template(exit)
            .into_iter()
            .enumerate()
            .map(|(i, (primitive, lane, guard))| TypedMutationCallSite {
                offset: 20 + 5 * i as u32,
                site: exit.site(),
                owner: 0,
                ordinal: i as u16,
                primitive,
                lane,
                guard,
            })
            .collect();
        let markers = vec![
            TypedMutationMarkerSite {
                start: 100,
                end: 104,
                site: exit.site(),
                outcome: O::Some,
                value: 10 + 2 * function,
            },
            TypedMutationMarkerSite {
                start: 104,
                end: 108,
                site: exit.site(),
                outcome: O::None,
                value: 11 + 2 * function,
            },
        ];
        ComposedMutationFixtureFrame {
            function,
            exits: vec![exit],
            markers,
            calls,
        }
    }
    fn validate(m: &[ComposedMutationFixtureFrame]) -> Result<(), String> {
        let frames = BTreeMap::from([(0, frame(0)), (1, frame(1))]);
        let state = GenericTypedState::new(&[TypedGraphShape {
            shape: 0,
            width: 4,
            bool_lanes: vec![],
        }])?;
        // resource_frame also requires ordinary Enter/Return markers;
        // the descriptor test supplies minimal isolated resource roles for
        // checking only the composed sidecar extension's structural contract.
        let mut resource = vec![
            ResourceGraphFrame {
                function: 0,
                frame_size: 64,
                slot_offset: 0,
                slot_words: 3,
                roles: vec![
                    ResourceFixtureRole::Owner,
                    ResourceFixtureRole::U64,
                    ResourceFixtureRole::U64,
                ],
                calls: vec![],
                parameter_slots: vec![],
                result: ResourceGraphResult::Scalar(ResourceFixtureRole::U8),
                return_owner: None,
                return_origin: None,
            },
            ResourceGraphFrame {
                function: 1,
                frame_size: 64,
                slot_offset: 0,
                slot_words: 3,
                roles: vec![
                    ResourceFixtureRole::Owner,
                    ResourceFixtureRole::U64,
                    ResourceFixtureRole::U64,
                ],
                calls: vec![],
                parameter_slots: vec![0],
                result: ResourceGraphResult::Owner,
                return_owner: Some(0),
                return_origin: Some(ResourceGraphReturnOrigin::TransferParam(0)),
            },
        ];
        State::prepare(m, &frames, &state, &mut resource, &mut BTreeSet::new(), 0)?;
        Ok(())
    }
    #[test]
    fn composed_mutation_actual_group_rejects_bad_old_payload_and_unchanged_peer() {
        let fixture = mutation(0, TypedMutationExitOperation::Pop);
        let e = fixture.exits[0];
        let site = fixture.markers[0];
        let state = GenericTypedState::new(&[
            TypedGraphShape {
                shape: 0,
                width: 4,
                bool_lanes: vec![],
            },
            TypedGraphShape {
                shape: 1,
                width: 4,
                bool_lanes: vec![],
            },
        ])
        .unwrap();
        let owners = vec![TypedSampleOwnerBinding {
            local: 0,
            shape: 0,
            stride: 4,
            id: 1,
        }];
        let prior = vec![
            ResourceFixtureSnapshot {
                id: 1,
                capacity: 4,
                bytes: vec![1, 2, 3, 4],
            },
            ResourceFixtureSnapshot {
                id: 2,
                capacity: 4,
                bytes: vec![9, 8, 7, 6],
            },
        ];
        let mut after = prior.clone();
        after[0].bytes.clear();
        let group = fixture
            .calls
            .iter()
            .enumerate()
            .map(|(i, &call)| {
                let (argument, second_argument, result) = match call.primitive {
                    P::Cap => (None, None, 4),
                    P::Len => (None, None, if i == 1 { 4 } else { 0 }),
                    P::Read => (
                        Some(u64::from(call.lane.unwrap())),
                        None,
                        i64::from(call.lane.unwrap()) + 1,
                    ),
                    P::TruncateTail => (Some(4), Some(4), 0),
                    _ => unreachable!(),
                };
                TypedMutationPrimitiveObservation {
                    site: call,
                    owner_id: 1,
                    argument,
                    second_argument,
                    result,
                    before: prior.clone(),
                    after: if i < 6 { prior.clone() } else { after.clone() },
                    owners_before: owners.clone(),
                }
            })
            .collect::<Vec<_>>();
        let copies = vec![TypedSampleCopyObservation {
            local: 1,
            shape: 0,
            bytes: vec![1, 2, 3, 4],
            freshly_written: vec![true; 4],
        }];
        let roles = frame(0).owners;
        let check = |g: &[TypedMutationPrimitiveObservation],
                     l: &[ResourceFixtureSnapshot],
                     c: &[TypedSampleCopyObservation]| {
            validate_exit_group(&state, &roles, e, site, g, l, &owners, c, &[0, 255, 255])
        };
        assert!(check(&group, &after, &copies).is_ok());
        let mut bad = copies.clone();
        bad[0].bytes[0] ^= 1;
        assert!(check(&group, &after, &bad).is_err());
        let mut bad = after.clone();
        bad[1].bytes[0] ^= 1;
        assert!(check(&group, &bad, &copies).is_err());
        let mut bad = group.clone();
        bad[6].second_argument = Some(3);
        assert!(check(&bad, &after, &copies).is_err());
    }
    #[test]
    fn composed_mutation_descriptor_binds_both_frames_sites_tags_and_lanes() {
        let accepted = [
            mutation(0, TypedMutationExitOperation::Pop),
            mutation(
                1,
                TypedMutationExitOperation::Replace {
                    index: 0,
                    range: Some((0, 4)),
                },
            ),
        ];
        assert!(validate(&accepted).is_ok());
        let mut bad = accepted.clone();
        bad[1].markers[0].value = bad[0].markers[0].value;
        assert!(validate(&bad).is_err());
        let mut bad = accepted.clone();
        bad[0].calls[2].lane = Some(1);
        assert!(validate(&bad).is_err());
        let mut bad = accepted.clone();
        bad[1].calls.swap(6, 7);
        assert!(validate(&bad).is_err());
        let mut bad = accepted.clone();
        bad[0].exits[0].shape = 1;
        assert!(validate(&bad).is_err());
        let mut bad = accepted.clone();
        bad[1].calls[0].offset = 100;
        assert!(validate(&bad).is_err());
    }
}
