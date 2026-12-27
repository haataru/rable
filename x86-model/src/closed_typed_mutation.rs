//! Independent model-only observer for the isolated typed Pop/Replace
//! fixture. The seven existing resource primitive modes are unchanged.
//! Extra fixed storage-only call sites admit no system calls, mappings,
//! pointers from callers or additional machine instructions.
use super::{typed::GenericTypedState, *};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TypedMutationProfile {
    Mixed,
    Pop,
    Replace,
}
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum TypedMutationExitKind {
    Pop,
    Replace,
}
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum TypedMutationSite {
    Instruction {
        block: u16,
        op: u16,
    },
    Return {
        block: u16,
    },
    Exit {
        block: u16,
        kind: TypedMutationExitKind,
    },
}
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum TypedMutationMarkerOutcome {
    Ordinary,
    Some,
    None,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TypedMutationMarkerSite {
    pub start: u32,
    pub end: u32,
    pub site: TypedMutationSite,
    pub outcome: TypedMutationMarkerOutcome,
    pub value: u16,
}
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum TypedMutationPrimitive {
    New,
    Cap,
    Grow,
    Push,
    Len,
    Read,
    Release,
    Write,
    TruncateTail,
}
impl TypedMutationPrimitive {
    pub(super) fn original(self) -> Option<ResourceFixturePrimitive> {
        use ResourceFixturePrimitive as P;
        Some(match self {
            Self::New => P::New,
            Self::Cap => P::Cap,
            Self::Grow => P::Grow,
            Self::Push => P::Push,
            Self::Len => P::Len,
            Self::Read => P::Read,
            Self::Release => P::Release,
            Self::Write | Self::TruncateTail => return None,
        })
    }
    pub(super) fn name(self) -> &'static [u8] {
        match self {
            Self::New => b"rable_buffer_new\0",
            Self::Cap => b"rable_buffer_cap\0",
            Self::Grow => b"rable_buffer_grow\0",
            Self::Push => b"rable_buffer_push\0",
            Self::Len => b"rable_buffer_len\0",
            Self::Read => b"rable_buffer_read\0",
            Self::Release => b"rable_buffer_release\0",
            Self::Write => b"rable_buffer_write\0",
            Self::TruncateTail => b"rable_buffer_truncate_tail\0",
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TypedMutationCallGuard {
    Always,
    GrowNeeded,
    PushFits,
    Some,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TypedMutationCallSite {
    pub offset: u32,
    pub site: TypedMutationSite,
    pub owner: u16,
    pub primitive: TypedMutationPrimitive,
    pub ordinal: u16,
    pub lane: Option<u16>,
    pub guard: TypedMutationCallGuard,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TypedMutationExitOperation {
    Pop,
    Replace {
        index: u64,
        range: Option<(u64, u64)>,
    },
}
impl TypedMutationExitOperation {
    pub(super) fn kind(self) -> TypedMutationExitKind {
        match self {
            Self::Pop => TypedMutationExitKind::Pop,
            Self::Replace { .. } => TypedMutationExitKind::Replace,
        }
    }
    pub(super) fn some_possible(self) -> bool {
        !matches!(self, Self::Replace { range: None, .. })
    }
    pub(super) fn range(self, len: u64, stride: u64) -> Result<Option<(u64, u64)>, String> {
        if stride == 0 || stride > 64 || len > 64 || !len.is_multiple_of(stride) {
            return err("mutation extent differs from whole elements");
        }
        Ok(match self {
            Self::Pop => len.checked_sub(stride).map(|start| (start, len)),
            Self::Replace { range, .. } => range.filter(|&(_, end)| end <= len),
        })
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TypedMutationExitSite {
    pub block: u16,
    pub owner: u16,
    pub dest: u16,
    pub shape: u16,
    pub stride: u16,
    pub some_block: u16,
    pub none_block: u16,
    pub operation: TypedMutationExitOperation,
}
impl TypedMutationExitSite {
    pub(super) fn site(self) -> TypedMutationSite {
        TypedMutationSite::Exit {
            block: self.block,
            kind: self.operation.kind(),
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedMutationFixtureFrame {
    pub profile: TypedMutationProfile,
    pub frame_size: u32,
    pub slot_offset: u32,
    pub slot_words: u16,
    pub owners: Vec<TypedSampleOwner>,
    pub copies: Vec<TypedSampleCopy>,
    pub marker_slot: u16,
    pub markers: Vec<TypedMutationMarkerSite>,
    pub calls: Vec<TypedMutationCallSite>,
    pub exits: Vec<TypedMutationExitSite>,
    pub shapes: Vec<TypedGraphShape>,
    pub max_growth_responses: u16,
    pub tag_bound: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedMutationPrimitiveObservation {
    pub site: TypedMutationCallSite,
    pub owner_id: u64,
    /// Explicit non-token ABI words: ordinary primitive argument or the
    /// first/second word of the exact fixed Write/TruncateTail ABI.
    pub argument: Option<u64>,
    pub second_argument: Option<u64>,
    pub result: i64,
    pub before: Vec<ResourceFixtureSnapshot>,
    pub after: Vec<ResourceFixtureSnapshot>,
    pub owners_before: Vec<TypedSampleOwnerBinding>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedMutationBoundary {
    pub site: TypedMutationMarkerSite,
    pub owners: Vec<TypedSampleOwnerBinding>,
    pub live: Vec<ResourceFixtureSnapshot>,
    pub copies: Vec<TypedSampleCopyObservation>,
    pub primitive_count: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedMutationObservation {
    pub elf: ElfObservation,
    pub events: Vec<TypedMutationPrimitiveObservation>,
    pub boundaries: Vec<TypedMutationBoundary>,
    pub allocations_consumed: usize,
    pub unused_allocations: usize,
    pub retired: Vec<u64>,
}

fn owner(desc: &TypedMutationFixtureFrame, local: u16) -> Result<TypedSampleOwner, String> {
    desc.owners
        .iter()
        .find(|o| o.local == local)
        .copied()
        .ok_or("mutation owner local absent".into())
}
fn copy(desc: &TypedMutationFixtureFrame, local: u16) -> Result<TypedSampleCopy, String> {
    desc.copies
        .iter()
        .find(|o| o.local == local)
        .copied()
        .ok_or("mutation copy local absent".into())
}
fn site_block(site: TypedMutationSite) -> u16 {
    match site {
        TypedMutationSite::Instruction { block, .. }
        | TypedMutationSite::Return { block }
        | TypedMutationSite::Exit { block, .. } => block,
    }
}
fn exit(
    desc: &TypedMutationFixtureFrame,
    site: TypedMutationSite,
) -> Result<TypedMutationExitSite, String> {
    desc.exits
        .iter()
        .find(|e| e.site() == site)
        .copied()
        .ok_or("mutation exit descriptor missing".into())
}
// Validate the full actual relative descriptor, keeping only the seven old
// primitive calls in the resource carrier. Extra calls remain separate.
fn roles(
    desc: &TypedMutationFixtureFrame,
    size: u64,
) -> Result<(ResourceFixtureFrame, GenericTypedState), String> {
    use TypedMutationCallGuard as G;
    use TypedMutationMarkerOutcome as O;
    use TypedMutationPrimitive as P;
    if desc.slot_words == 0
        || desc.slot_words > 256
        || desc.marker_slot.checked_add(1) != Some(desc.slot_words)
        || desc.max_growth_responses > 3
        || desc.exits.is_empty()
        || desc.tag_bound > MAX_EVENTS - 2
        || desc
            .calls
            .len()
            .checked_add(desc.markers.len())
            .is_none_or(|n| n > desc.tag_bound)
    {
        return err("mutation fixture descriptor bounds differ");
    }
    let state = GenericTypedState::new(&desc.shapes)?;
    let mut extents = Vec::new();
    let mut roles = vec![ResourceFixtureRole::U64; usize::from(desc.slot_words)];
    for o in &desc.owners {
        if state.width(o.shape) != Some(o.stride) || o.slot >= desc.marker_slot {
            return err("mutation owner shape/slot differs");
        }
        roles[usize::from(o.slot)] = ResourceFixtureRole::Owner;
        extents.push((o.local, o.slot, 1));
    }
    for c in &desc.copies {
        if state.width(c.shape) != Some(c.width) {
            return err("mutation copy shape/slot differs");
        }
        extents.push((c.local, c.slot, c.width.div_ceil(8)));
    }
    extents.sort_unstable();
    let mut next = 0u16;
    for (index, (local, slot, words)) in extents.into_iter().enumerate() {
        if usize::from(local) != index || slot != next || words == 0 {
            return err("mutation local order/extent differs");
        }
        next = next.checked_add(words).ok_or("mutation slot overflow")?;
    }
    if next != desc.marker_slot {
        return err("mutation role extent does not reach final marker");
    }
    let mut markers = BTreeSet::new();
    let mut values = BTreeSet::new();
    let mut ranges = Vec::new();
    for m in &desc.markers {
        let proper = match m.site {
            TypedMutationSite::Instruction { .. } | TypedMutationSite::Return { .. } => {
                m.outcome == O::Ordinary
            }
            TypedMutationSite::Exit { .. } => {
                m.outcome != O::Ordinary && exit(desc, m.site).is_ok()
            }
        };
        if !proper
            || m.value == 0
            || m.start >= m.end
            || u64::from(m.end) > size
            || !markers.insert((m.site, m.outcome))
            || !values.insert(m.value)
        {
            return err("mutation marker descriptor differs");
        }
        ranges.push((m.start, m.end));
    }
    if !desc
        .markers
        .iter()
        .any(|m| matches!(m.site, TypedMutationSite::Return { .. }))
    {
        return err("mutation fixture lacks return marker");
    }
    let mut exit_sites = BTreeSet::new();
    for &e in &desc.exits {
        let o = owner(desc, e.owner)?;
        let c = copy(desc, e.dest)?;
        if !exit_sites.insert(e.site())
            || e.some_block == e.none_block
            || o.shape != e.shape
            || o.stride != e.stride
            || c.shape != e.shape
            || c.width != e.stride
            || !matches!(
                (desc.profile, e.operation),
                (
                    TypedMutationProfile::Pop | TypedMutationProfile::Mixed,
                    TypedMutationExitOperation::Pop
                ) | (
                    TypedMutationProfile::Replace | TypedMutationProfile::Mixed,
                    TypedMutationExitOperation::Replace { .. }
                )
            )
            || !markers.contains(&(e.site(), O::None))
            || markers.contains(&(e.site(), O::Some)) != e.operation.some_possible()
        {
            return err("mutation exit identity differs");
        }
        if let TypedMutationExitOperation::Replace { index, range } = e.operation {
            let expected = index
                .checked_mul(u64::from(e.stride))
                .and_then(|start| {
                    start
                        .checked_add(u64::from(e.stride))
                        .map(|end| (start, end))
                })
                .filter(|&(_, end)| end <= 64);
            if expected != range {
                return err("mutation replacement range differs");
            }
        }
    }
    let mut keys = BTreeSet::new();
    let mut carrier = Vec::new();
    for c in &desc.calls {
        let o = owner(desc, c.owner)?;
        let is_lane = matches!(c.primitive, P::Push | P::Read | P::Write);
        if is_lane != c.lane.is_some()
            || c.lane.is_some_and(|lane| lane >= o.stride)
            || !keys.insert((c.site, c.ordinal))
        {
            return err("mutation call lane/ordinal differs");
        }
        match c.site {
            TypedMutationSite::Return { .. } => {
                return err("mutation return site cannot invoke primitive");
            }
            TypedMutationSite::Instruction { .. } => {
                if !markers.contains(&(c.site, O::Ordinary))
                    || c.guard == G::Some
                    || c.primitive.original().is_none()
                {
                    return err("mutation ordinary call descriptor differs");
                }
            }
            TypedMutationSite::Exit { .. } => {
                if c.owner != exit(desc, c.site)?.owner || !matches!(c.guard, G::Always | G::Some) {
                    return err("mutation exit call role differs");
                }
            }
        }
        ranges.push((
            c.offset,
            c.offset
                .checked_add(5)
                .ok_or("mutation call range overflow")?,
        ));
        if let Some(p) = c.primitive.original() {
            carrier.push(ResourceFixtureSite {
                offset: c.offset,
                target: ResourceFixtureTarget::Primitive(p),
                owner: Some(o.slot),
                block: site_block(c.site),
                instruction: match c.site {
                    TypedMutationSite::Instruction { op, .. } => op,
                    _ => u16::MAX,
                },
                arguments: vec![],
                owner_result: None,
            });
        }
    }
    ranges.sort_unstable();
    if ranges.iter().any(|&(_, end)| u64::from(end) > size)
        || ranges.windows(2).any(|p| p[0].1 > p[1].0)
    {
        return err("mutation call and marker ranges overlap or escape main");
    }
    // Compare every mutation exit's declared group independently from the
    // compiler plan: two queries; optional full read, write/tail, two queries.
    for &e in &desc.exits {
        let mut group = desc
            .calls
            .iter()
            .filter(|c| c.site == e.site())
            .copied()
            .collect::<Vec<_>>();
        group.sort_unstable_by_key(|c| c.ordinal);
        let mut expected = vec![(P::Cap, None, G::Always), (P::Len, None, G::Always)];
        if e.operation.some_possible() {
            expected.extend((0..e.stride).map(|lane| (P::Read, Some(lane), G::Some)));
            match e.operation {
                TypedMutationExitOperation::Pop => expected.push((P::TruncateTail, None, G::Some)),
                TypedMutationExitOperation::Replace { .. } => {
                    expected.extend((0..e.stride).map(|lane| (P::Write, Some(lane), G::Some)))
                }
            };
            expected.extend([(P::Len, None, G::Some), (P::Cap, None, G::Some)]);
        }
        if group.len() != expected.len()
            || group
                .iter()
                .zip(expected)
                .enumerate()
                .any(|(i, (c, (p, l, g)))| {
                    c.ordinal as usize != i || c.primitive != p || c.lane != l || c.guard != g
                })
        {
            return err("mutation exit primitive catalog differs");
        }
    }
    let resource = ResourceFixtureFrame {
        function: ResourceFixtureFunction::Main,
        frame_size: desc.frame_size,
        slot_offset: desc.slot_offset,
        slot_words: desc.slot_words,
        roles,
        calls: carrier,
        return_owner: None,
        parameter_slots: vec![],
    };
    resource.validate(size)?;
    Ok((resource, state))
}

#[derive(Clone)]
struct Pending {
    site: TypedMutationCallSite,
    owners_before: Vec<TypedSampleOwnerBinding>,
}
struct ExtraPending {
    common: Pending,
    token: u64,
    argument: u64,
    second: u64,
    before: Vec<ResourceFixtureSnapshot>,
    entry_sp: u64,
    return_ip: u64,
    target: (u64, u64),
    caller_recent: Vec<u8>,
}
pub(super) struct Trace {
    desc: TypedMutationFixtureFrame,
    state: GenericTypedState,
    extra_symbols: BTreeMap<TypedMutationPrimitive, (u64, u64)>,
    pending: Option<Pending>,
    extra: Option<ExtraPending>,
    events: Vec<TypedMutationPrimitiveObservation>,
    boundaries: Vec<TypedMutationBoundary>,
    seen: BTreeSet<u16>,
    seen_sites: BTreeSet<TypedMutationSite>,
}
impl Trace {
    fn new(
        desc: &TypedMutationFixtureFrame,
        state: GenericTypedState,
        extra_symbols: BTreeMap<TypedMutationPrimitive, (u64, u64)>,
    ) -> Self {
        Self {
            desc: desc.clone(),
            state,
            extra_symbols,
            pending: None,
            extra: None,
            events: vec![],
            boundaries: vec![],
            seen: BTreeSet::new(),
            seen_sites: BTreeSet::new(),
        }
    }
    fn terminal(&self) -> bool {
        self.boundaries
            .last()
            .is_some_and(|b| matches!(b.site.site, TypedMutationSite::Return { .. }))
    }
    fn budget(&self, plus: usize) -> Result<(), String> {
        if self
            .events
            .len()
            .checked_add(self.boundaries.len())
            .and_then(|n| n.checked_add(plus))
            .is_none_or(|n| n > self.desc.tag_bound)
        {
            return err("typed mutation actual tag budget exceeded");
        }
        Ok(())
    }
    fn group(&self) -> &[TypedMutationPrimitiveObservation] {
        &self.events[self.boundaries.last().map_or(0, |b| b.primitive_count)..]
    }
    fn bindings(&self, watch: &Watch) -> Result<Vec<TypedSampleOwnerBinding>, String> {
        let frame = watch.stack.last().ok_or("mutation active frame absent")?;
        let mut result = Vec::new();
        let mut ids = BTreeSet::new();
        for o in &self.desc.owners {
            let raw = frame.cells[usize::from(o.slot)]
                .word
                .ok_or("mutation owner slot not fresh")?;
            if raw != 0 {
                let id = watch.handle(raw)?.id;
                self.state.binding(id, o.shape)?;
                if !ids.insert(id) {
                    return err("mutation duplicate owner identity");
                }
                result.push(TypedSampleOwnerBinding {
                    local: o.local,
                    shape: o.shape,
                    stride: o.stride,
                    id,
                });
            }
        }
        if self.state.active_len() != result.len() {
            return err("mutation live shape registry differs");
        }
        result.sort_unstable_by_key(|o| o.local);
        Ok(result)
    }
    fn call_site(&self, watch: &Watch, i: &Instruction) -> Option<TypedMutationCallSite> {
        let offset = i.ip().checked_sub(watch.main_entry())?;
        self.desc
            .calls
            .iter()
            .find(|c| u64::from(c.offset) == offset)
            .copied()
    }
    fn begin(&self, watch: &Watch, site: TypedMutationCallSite) -> Result<Pending, String> {
        self.budget(1)?;
        if self.pending.is_some()
            || self.extra.is_some()
            || self.terminal()
            || self.seen_sites.contains(&site.site)
            || self
                .group()
                .last()
                .is_some_and(|e| e.site.site != site.site || e.site.ordinal >= site.ordinal)
        {
            return err("mutation call crossed exact operation boundary");
        }
        Ok(Pending {
            site,
            owners_before: self.bindings(watch)?,
        })
    }
    pub(super) fn enter_base(
        &mut self,
        watch: &Watch,
        i: &Instruction,
        role: u16,
        p: ResourceFixturePrimitive,
    ) -> Result<(), String> {
        let site = self
            .call_site(watch, i)
            .ok_or("mutation exact original call site absent")?;
        if site.primitive.original() != Some(p) || owner(&self.desc, site.owner)?.slot != role {
            return err("mutation original primitive role differs");
        }
        self.pending = Some(self.begin(watch, site)?);
        Ok(())
    }
    pub(super) fn finish_base(
        &mut self,
        watch: &Watch,
        p: ResourceFixturePrimitive,
        id: u64,
        argument: Option<u64>,
        result: i64,
        before: Vec<ResourceFixtureSnapshot>,
    ) -> Result<(), String> {
        let pending = self
            .pending
            .take()
            .ok_or("mutation original call not pending")?;
        if pending.site.primitive.original() != Some(p) {
            return err("mutation original return site differs");
        }
        let shape = owner(&self.desc, pending.site.owner)?.shape;
        match p {
            ResourceFixturePrimitive::New => self.state.born(id, shape)?,
            ResourceFixturePrimitive::Release => self.state.retired(id, shape)?,
            _ => self.state.binding(id, shape)?,
        }
        self.events.push(TypedMutationPrimitiveObservation {
            site: pending.site,
            owner_id: id,
            argument,
            second_argument: None,
            result,
            before,
            after: watch.snapshot(),
            owners_before: pending.owners_before,
        });
        Ok(())
    }
    pub(super) fn before_extra_call(
        &self,
        watch: &Watch,
        cpu: &Cpu<'_>,
        i: &Instruction,
        f: &Active,
    ) -> Result<bool, String> {
        let Some(site) = self
            .call_site(watch, i)
            .filter(|c| c.primitive.original().is_none())
        else {
            return Ok(false);
        };
        let target = self
            .extra_symbols
            .get(&site.primitive)
            .ok_or("fixed mutation symbol missing")?;
        if self.pending.is_some()
            || self.extra.is_some()
            || self.terminal()
            || i.mnemonic() != M::Call
            || i.op0_kind() != K::NearBranch64
            || i.next_ip() != i.ip() + 5
            || i.near_branch64() != target.0
        {
            return err("mutation call is not exact direct site");
        }
        watch.boundary(cpu, f, &BTreeSet::new())?;
        watch.verify_maps(cpu, None)?;
        Ok(true)
    }
    fn recent<'a>(cpu: &'a Cpu<'_>) -> Result<&'a [u8], String> {
        cpu.resource_frames
            .last()
            .and_then(|f| f.recent.as_deref())
            .ok_or("mutation frame freshness missing".into())
    }
    pub(super) fn enter_extra_if_target(
        &mut self,
        watch: &Watch,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
    ) -> Result<(), String> {
        let Some((&p, &target)) = self.extra_symbols.iter().find(|(_, r)| r.0 == cpu.ip) else {
            return Ok(());
        };
        let f = watch
            .stack
            .last()
            .ok_or("mutation call outside active frame")?;
        let site = self
            .call_site(watch, i)
            .ok_or("mutation extra call metadata absent")?;
        if site.primitive != p
            || i.mnemonic() != M::Call
            || i.op0_kind() != K::NearBranch64
            || i.near_branch64() != target.0
            || i.next_ip() != i.ip() + 5
            || watch.runtime.is_some()
            || cpu.reg(R::RSP)?.checked_add(8) != Some(f.base)
            || cpu.reg(R::RBP)? != f.rbp
        {
            return err("mutation extra direct call/frame differs");
        }
        let common = self.begin(watch, site)?;
        let role = owner(&self.desc, site.owner)?;
        let raw = cpu.reg(R::RDI)?;
        let argument = cpu.reg(R::RSI)?;
        let second = cpu.reg(R::RDX)?;
        if raw != Watch::slot(cpu, f, role.slot)? {
            return err("mutation actual token differs from role");
        }
        let handle = watch.handle(raw)?;
        self.state.binding(handle.id, role.shape)?;
        let e = exit(&self.desc, site.site)?;
        // Independent extent from the first two actual completed queries,
        // before any mutation. The exact old element has already been read.
        validate_extra_preflight(e, p, site, argument, second, handle, self.group())?;
        watch.verify_maps(cpu, None)?;
        let recent = Self::recent(cpu)?.to_vec();
        cpu.memory
            .as_mut()
            .ok_or("mutation memory absent")?
            .reset_resource_writes()?;
        self.extra = Some(ExtraPending {
            common,
            token: raw,
            argument,
            second,
            before: watch.snapshot(),
            entry_sp: cpu.reg(R::RSP)?,
            return_ip: i.next_ip(),
            target,
            caller_recent: recent,
        });
        Ok(())
    }
    pub(super) fn extra_pending(&self) -> bool {
        self.extra.is_some()
    }
    pub(super) fn before_extra_instruction(
        &self,
        cpu: &Cpu<'_>,
        i: &Instruction,
    ) -> Result<(), String> {
        let p = self
            .extra
            .as_ref()
            .ok_or("mutation extra primitive absent")?;
        if !(p.target.0..p.target.1).contains(&cpu.ip)
            || matches!(i.mnemonic(), M::Syscall | M::Call)
            || Self::recent(cpu)? != p.caller_recent.as_slice()
        {
            return err("mutation extra primitive escaped fixed pure call or wrote caller roles");
        }
        Ok(())
    }
    pub(super) fn after_extra_instruction(
        &mut self,
        watch: &mut Watch,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
    ) -> Result<(), String> {
        let p = self
            .extra
            .as_ref()
            .ok_or("mutation extra primitive absent")?;
        if Self::recent(cpu)? != p.caller_recent.as_slice() {
            return err("mutation extra primitive wrote caller role bytes");
        }
        if cpu.ip != p.return_ip {
            if !(p.target.0..p.target.1).contains(&cpu.ip) {
                return err("mutation extra primitive escaped fixed symbol");
            }
            return Ok(());
        }
        let p = self.extra.take().ok_or("missing mutation extra return")?;
        let f = watch
            .stack
            .last()
            .ok_or("mutation return active frame absent")?;
        if i.mnemonic() != M::Ret
            || cpu.reg(R::RSP)? != p.entry_sp + 8
            || cpu.reg(R::RBP)? != f.rbp
            || cpu.reg(R::RAX)? != 0
        {
            return err("mutation actual extra result/frame differs");
        }
        let id = finish_storage_mutation(
            watch,
            cpu,
            p.common.site.primitive,
            p.token,
            p.argument,
            p.second,
        )?;
        self.events.push(TypedMutationPrimitiveObservation {
            site: p.common.site,
            owner_id: id,
            argument: Some(p.argument),
            second_argument: Some(p.second),
            result: 0,
            before: p.before,
            after: watch.snapshot(),
            owners_before: p.common.owners_before,
        });
        Ok(())
    }
}

/// Validate exact actual initial queries, old element reads and ABI words
/// before permitting a storage-only call. No mutation occurs here.
pub(super) fn validate_extra_preflight(
    e: TypedMutationExitSite,
    p: TypedMutationPrimitive,
    site: TypedMutationCallSite,
    argument: u64,
    second: u64,
    handle: &Handle,
    group: &[TypedMutationPrimitiveObservation],
) -> Result<(), String> {
    let first = group.first().ok_or("mutation missing initial cap query")?;
    let len = group.get(1).ok_or("mutation missing initial len query")?;
    if first.site.primitive != TypedMutationPrimitive::Cap
        || len.site.primitive != TypedMutationPrimitive::Len
        || first.owner_id != handle.id
        || len.owner_id != handle.id
        || first.result < 0
        || len.result < 0
    {
        return err("mutation initial query identity differs");
    }
    let cap = first.result as u64;
    let old_len = len.result as u64;
    let stride = u64::from(e.stride);
    if cap != handle.cap
        || old_len != handle.bytes.len() as u64
        || !cap.is_multiple_of(stride)
        || old_len > cap
    {
        return err("mutation actual preflight extent differs");
    }
    let (start, end) = e
        .operation
        .range(old_len, stride)?
        .ok_or("mutation Some operation outside initialized extent")?;
    let prior = first
        .before
        .iter()
        .find(|h| h.id == handle.id)
        .ok_or("mutation old owner snapshot absent")?;
    let old_value = prior
        .bytes
        .get(start as usize..end as usize)
        .ok_or("mutation old element outside source prefix")?;
    if group.len() < 2 + usize::from(e.stride)
        || group[2..2 + usize::from(e.stride)]
            .iter()
            .enumerate()
            .any(|(i, r)| {
                r.site.primitive != TypedMutationPrimitive::Read
                    || r.owner_id != handle.id
                    || r.site.lane != Some(i as u16)
                    || r.argument != Some(start + i as u64)
                    || r.result != i64::from(old_value[i])
            })
    {
        return err("mutation complete old element reads absent");
    }
    match (p, e.operation) {
        (TypedMutationPrimitive::TruncateTail, TypedMutationExitOperation::Pop)
            if argument == old_len
                && second == stride
                && end == old_len
                && group.len() == 2 + usize::from(e.stride) => {}
        (TypedMutationPrimitive::Write, TypedMutationExitOperation::Replace { .. })
            if site.lane.is_some_and(|lane| {
                argument == start + u64::from(lane)
                    && argument < end
                    && group.len() == 2 + usize::from(e.stride) + usize::from(lane)
            }) && second <= 255 => {}
        _ => return err("mutation extra ABI index/byte/extent differs"),
    }
    Ok(())
}

/// Verify actual initialized bytes and exact write mask of a fixed
/// storage-only mutation call, then update the same normalized handle.
pub(super) fn finish_storage_mutation(
    watch: &mut Watch,
    cpu: &mut Cpu<'_>,
    primitive: TypedMutationPrimitive,
    token: u64,
    argument: u64,
    second: u64,
) -> Result<u64, String> {
    let h = watch.handle(token)?.clone();
    let old_len = h.bytes.len();
    let mut expected = h.bytes.clone();
    let touched = match primitive {
        TypedMutationPrimitive::Write => {
            let offset = usize::try_from(argument).map_err(|_| "mutation write offset")?;
            let b = u8::try_from(second).map_err(|_| "mutation write byte")?;
            *expected
                .get_mut(offset)
                .ok_or("mutation write outside prior initialized prefix")? = b;
            1u128 << offset
        }
        TypedMutationPrimitive::TruncateTail => {
            if argument != old_len as u64 {
                return err("mutation stale actual tail length");
            }
            let count = usize::try_from(second).map_err(|_| "mutation tail count")?;
            let start = old_len
                .checked_sub(count)
                .ok_or("mutation tail outside initialized prefix")?;
            if count == 0 {
                return err("zero mutation tail");
            }
            expected[start..].fill(0);
            mask(old_len) ^ mask(start)
        }
        _ => return err("non-extra mutation result"),
    };
    let map = h.map.ok_or("mutation extra owner has no observed map")?;
    // The entire former initialized extent is still mapped. Verify
    // actual removed bytes all zero, exact fresh writes (even zero),
    // no access to inactive storage or arbitrary address API.
    let (actual, writes) = mem(cpu)?.resource_snapshot(map, h.cap, old_len)?;
    if actual != expected || writes != touched {
        return err("mutation actual bytes or exact fresh write mask differs");
    }
    if primitive == TypedMutationPrimitive::TruncateTail {
        expected.truncate(old_len - second as usize);
    }
    watch
        .handles
        .get_mut(&token)
        .ok_or("mutation extra owner disappeared")?
        .bytes = expected;
    watch.verify_maps(cpu, Some((token, touched)))?;
    cpu.memory
        .as_mut()
        .ok_or("mutation memory absent")?
        .reset_resource_writes()?;
    Ok(h.id)
}

impl Trace {
    fn copies(
        &self,
        cpu: &Cpu<'_>,
        frame: &Active,
    ) -> Result<Vec<TypedSampleCopyObservation>, String> {
        let tracker = cpu
            .resource_frames
            .last()
            .ok_or("mutation active role tracker absent")?;
        let recent = Self::recent(cpu)?;
        let mut result = Vec::new();
        for c in &self.desc.copies {
            let start = 8 * usize::from(c.slot);
            let end = start + usize::from(c.width);
            let initialized = (start..end)
                .map(|j| tracker.fresh[j / 8] & (1 << (j % 8)) != 0)
                .collect::<Vec<_>>();
            let freshly_written = (start..end)
                .map(|j| recent[j / 8] & (1 << (j % 8)) != 0)
                .collect::<Vec<_>>();
            if initialized.iter().all(|&b| !b) {
                continue;
            }
            if initialized.iter().any(|&b| !b)
                || (freshly_written.iter().any(|&b| b) && freshly_written.iter().any(|&b| !b))
            {
                return err("mutation marker contains partial Copy role");
            }
            let bytes = (start..end)
                .map(|j| {
                    cpu.stack
                        .get(&(frame.slot + j as u64))
                        .copied()
                        .ok_or("mutation exact Copy byte absent")
                })
                .collect::<Result<Vec<_>, _>>()?;
            self.state.canonical(c.shape, &bytes)?;
            result.push(TypedSampleCopyObservation {
                local: c.local,
                shape: c.shape,
                bytes,
                freshly_written,
            });
        }
        result.sort_unstable_by_key(|c| c.local);
        Ok(result)
    }
    fn group_descriptor(&self, site: TypedMutationMarkerSite) -> Result<(), String> {
        let group = self.group();
        let mut expected = self
            .desc
            .calls
            .iter()
            .filter(|c| c.site == site.site)
            .copied()
            .collect::<Vec<_>>();
        expected.sort_unstable_by_key(|c| c.ordinal);
        if group.iter().any(|e| e.site.site != site.site) {
            return err("mutation observed primitives from another source site");
        }
        // For each exit the full/None decision comes from actual cap/len
        // and checked exact range, not from a guessed marker outcome.
        let some = if let TypedMutationSite::Exit { .. } = site.site {
            let e = exit(&self.desc, site.site)?;
            let cap = group.first().ok_or("mutation cap query absent")?.result;
            let len = group.get(1).ok_or("mutation len query absent")?.result;
            if cap < 0
                || len < 0
                || len > cap
                || cap > 64
                || !(cap as u64).is_multiple_of(u64::from(e.stride))
            {
                return err("mutation initial query extent invalid");
            }
            let some = e
                .operation
                .range(len as u64, u64::from(e.stride))?
                .is_some();
            if (site.outcome == TypedMutationMarkerOutcome::Some) != some {
                return err("mutation Some/None differs from actual initialized extent");
            }
            some
        } else {
            false
        };
        let push = if expected
            .iter()
            .any(|c| c.guard == TypedMutationCallGuard::PushFits)
        {
            let cap = group
                .first()
                .ok_or("mutation push cap query absent")?
                .result;
            let len = group.get(1).ok_or("mutation push len query absent")?.result;
            let stride = owner(&self.desc, expected[0].owner)?.stride;
            if len < 0
                || cap < 0
                || len > cap
                || cap > 64
                || !(len as u64).is_multiple_of(u64::from(stride))
                || !(cap as u64).is_multiple_of(u64::from(stride))
            {
                return err("mutation push extent invalid");
            }
            len + i64::from(stride) <= cap
        } else {
            false
        };
        // Reserve target belongs to sealed source metadata; omission of the
        // guarded Grow is checked again by the independent source comparator.
        // If a Grow occurs it must be exactly the tagged site, and the base
        // resource observer compares actual target/result and mapping.
        let grew = group
            .iter()
            .any(|e| e.site.primitive == TypedMutationPrimitive::Grow);
        expected.retain(|c| match c.guard {
            TypedMutationCallGuard::Always => true,
            TypedMutationCallGuard::GrowNeeded => grew,
            TypedMutationCallGuard::PushFits => push,
            TypedMutationCallGuard::Some => some,
        });
        if group.len() != expected.len()
            || group
                .iter()
                .zip(&expected)
                .any(|(actual, expected)| actual.site != *expected)
        {
            return err("mutation exact primitive group/guard/ordinal differs");
        }
        // A complete typed ordinary element read or append is one full
        // canonical contiguous lane group. Mutation Some groups are
        // independently checked below, including old and new values.
        if !matches!(site.site, TypedMutationSite::Exit { .. }) {
            let lanes = group
                .iter()
                .filter(|e| e.site.lane.is_some())
                .collect::<Vec<_>>();
            if let Some(first) = lanes.first() {
                let o = owner(&self.desc, first.site.owner)?;
                if lanes.len() != usize::from(o.stride)
                    || lanes.iter().enumerate().any(|(i, e)| {
                        e.site.owner != o.local
                            || e.owner_id != first.owner_id
                            || e.site.primitive != first.site.primitive
                            || e.site.lane != Some(i as u16)
                    })
                {
                    return err("mutation ordinary partial or mixed element lanes");
                }
                use TypedMutationPrimitive as P;
                let bytes = match first.site.primitive {
                    P::Read => {
                        let start = first.argument.ok_or("mutation read offset absent")?;
                        if !start.is_multiple_of(u64::from(o.stride))
                            || lanes
                                .iter()
                                .enumerate()
                                .any(|(i, e)| e.argument != start.checked_add(i as u64))
                        {
                            return err("mutation ordinary read range differs");
                        }
                        lanes
                            .iter()
                            .map(|e| u8::try_from(e.result).map_err(|_| "mutation read byte"))
                            .collect::<Result<Vec<_>, _>>()?
                    }
                    P::Push => {
                        let h = first
                            .before
                            .iter()
                            .find(|h| h.id == first.owner_id)
                            .ok_or("mutation push prior owner absent")?;
                        if !h.bytes.len().is_multiple_of(usize::from(o.stride))
                            || h.bytes
                                .len()
                                .checked_add(usize::from(o.stride))
                                .is_none_or(|n| n as u64 > h.capacity)
                            || lanes.iter().any(|e| e.result != 0)
                        {
                            return err("mutation ordinary append preflight differs");
                        }
                        lanes
                            .iter()
                            .map(|e| {
                                e.argument
                                    .and_then(|a| u8::try_from(a).ok())
                                    .ok_or("mutation push byte")
                            })
                            .collect::<Result<Vec<_>, _>>()?
                    }
                    _ => return err("mutation unexpected ordinary lane operation"),
                };
                self.state.canonical(o.shape, &bytes)?;
            }
        }
        Ok(())
    }
    fn validate_exit(
        &self,
        site: TypedMutationMarkerSite,
        live: &[ResourceFixtureSnapshot],
        owners: &[TypedSampleOwnerBinding],
        copies: &[TypedSampleCopyObservation],
        recent: &[u8],
    ) -> Result<(), String> {
        validate_exit_group(
            &self.state,
            &self.desc.owners,
            exit(&self.desc, site.site)?,
            site,
            self.group(),
            live,
            owners,
            copies,
            recent,
        )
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
        let recent = Self::recent(cpu)?;
        let marker_slot = usize::from(self.desc.marker_slot);
        if recent[marker_slot] == 0 {
            if self.terminal() && recent.iter().any(|&m| m != 0) {
                return err("mutation storage changed after terminal marker");
            }
            return Ok(());
        }
        self.budget(1)?;
        if recent[marker_slot] != 255
            || self.pending.is_some()
            || self.extra.is_some()
            || frame.prologue < 3
            || !frame.body
            || frame.closing != 0
            || self.terminal()
        {
            return err("mutation marker not full fresh operation store");
        }
        let offset = i
            .ip()
            .checked_sub(watch.main_entry())
            .ok_or("mutation marker before main")?;
        let marker = *self
            .desc
            .markers
            .iter()
            .find(|m| (u64::from(m.start)..u64::from(m.end)).contains(&offset))
            .ok_or("mutation marker outside actual source range")?;
        if known_word(cpu, frame.slot + 8 * marker_slot as u64)? != u64::from(marker.value)
            || !self.seen.insert(marker.value)
            || !self.seen_sites.insert(marker.site)
        {
            return err("mutation actual marker identity/duplicate differs");
        }
        self.group_descriptor(marker)?;
        watch.boundary(cpu, frame, &BTreeSet::new())?;
        watch.verify_maps(cpu, None)?;
        let owners = self.bindings(watch)?;
        let live = watch.snapshot();
        for h in &live {
            let o = owners
                .iter()
                .find(|o| o.id == h.id)
                .ok_or("mutation live owner binding absent")?;
            if !h.capacity.is_multiple_of(u64::from(o.stride))
                || !h.bytes.len().is_multiple_of(usize::from(o.stride))
            {
                return err("mutation marker observes incomplete element");
            }
            for bytes in h.bytes.chunks_exact(usize::from(o.stride)) {
                self.state.canonical(o.shape, bytes)?;
            }
        }
        let copies = self.copies(cpu, frame)?;
        if matches!(marker.site, TypedMutationSite::Exit { .. }) {
            self.validate_exit(marker, &live, &owners, &copies, recent)?;
        }
        self.boundaries.push(TypedMutationBoundary {
            site: marker,
            owners,
            live,
            copies,
            primitive_count: self.events.len(),
        });
        cpu.resource_frames
            .last_mut()
            .and_then(|f| f.recent.as_mut())
            .ok_or("mutation marker freshness unavailable")?
            .fill(0);
        Ok(())
    }
    fn finish(&self) -> Result<(), String> {
        self.budget(0)?;
        if self.pending.is_some()
            || self.extra.is_some()
            || self.state.active_len() != 0
            || self.boundaries.last().is_none_or(|b| {
                !matches!(b.site.site, TypedMutationSite::Return { .. })
                    || b.primitive_count != self.events.len()
                    || !b.owners.is_empty()
                    || !b.live.is_empty()
            })
        {
            return err("mutation observation missing complete terminal cleanup");
        }
        Ok(())
    }
}

/// Independently validate a complete exact mutation boundary in either
/// one-frame or composed scope. Inputs are actual decoded observations.
#[allow(clippy::too_many_arguments)] // explicit independent model inputs
pub(super) fn validate_exit_group(
    state: &GenericTypedState,
    roles: &[TypedSampleOwner],
    e: TypedMutationExitSite,
    site: TypedMutationMarkerSite,
    group: &[TypedMutationPrimitiveObservation],
    live: &[ResourceFixtureSnapshot],
    owners: &[TypedSampleOwnerBinding],
    copies: &[TypedSampleCopyObservation],
    recent: &[u8],
) -> Result<(), String> {
    use TypedMutationMarkerOutcome as O;
    use TypedMutationPrimitive as P;
    let first = group.first().ok_or("mutation first query absent")?;
    let len = group.get(1).ok_or("mutation second query absent")?;
    let id = first.owner_id;
    if first.site.primitive != P::Cap
        || len.site.primitive != P::Len
        || first.owner_id != len.owner_id
        || group
            .iter()
            .any(|x| x.site.owner != e.owner || x.owner_id != id)
        || !owners
            .iter()
            .any(|o| o.local == e.owner && o.id == id && o.shape == e.shape)
        || owners != first.owners_before.as_slice()
        || roles.iter().any(|o| recent[usize::from(o.slot)] != 0)
    {
        return err("mutation actual owner roles changed across conditional operation");
    }
    let mut expected = first.before.clone();
    let buffer = expected
        .iter_mut()
        .find(|h| h.id == id)
        .ok_or("mutation old normalized handle absent")?;
    let old = buffer.bytes.clone();
    let cap = buffer.capacity;
    let stride = usize::from(e.stride);
    if first.result != cap as i64
        || len.result != old.len() as i64
        || !old.len().is_multiple_of(stride)
        || !cap.is_multiple_of(stride as u64)
    {
        return err("mutation old exact cap/len differs");
    }
    let range = e.operation.range(old.len() as u64, stride as u64)?;
    let payload = copies.iter().find(|c| c.local == e.dest);
    if range.is_none() {
        if site.outcome != O::None
            || group.len() != 2
            || payload.is_some()
            || copies.iter().any(|c| c.freshly_written.iter().any(|&b| b))
            || live != expected
        {
            return err("mutation None initialized a payload or altered bytes");
        }
        return Ok(());
    }
    let (start, end) = range.ok_or("mutation Some range absent")?;
    let start = start as usize;
    let end = end as usize;
    if site.outcome != O::Some {
        return err("mutation wrong actual branch marker");
    }
    let read = group
        .get(2..2 + stride)
        .ok_or("mutation complete old read missing")?;
    let old_value = read
        .iter()
        .enumerate()
        .map(|(i, r)| {
            if r.site.primitive != P::Read
                || r.argument != Some((start + i) as u64)
                || r.site.lane != Some(i as u16)
                || r.second_argument.is_some()
            {
                return Err("mutation old read lane differs");
            }
            u8::try_from(r.result).map_err(|_| "mutation old read byte")
        })
        .collect::<Result<Vec<_>, _>>()?;
    if old.get(start..end) != Some(old_value.as_slice()) {
        return err("mutation old value differs from observed initialized bytes");
    }
    state.canonical(e.shape, &old_value)?;
    let payload = payload.ok_or("mutation Some payload missing")?;
    if payload.shape != e.shape
        || payload.bytes != old_value
        || !payload.freshly_written.iter().all(|&b| b)
        || copies
            .iter()
            .any(|c| c.local != e.dest && c.freshly_written.iter().any(|&b| b))
    {
        return err("mutation Some result not actual fresh exact old Copy");
    }
    let tail = group
        .get(2 + stride..)
        .ok_or("mutation tail operations missing")?;
    match e.operation {
        TypedMutationExitOperation::Pop => {
            let t = tail.first().ok_or("mutation actual truncate absent")?;
            if t.site.primitive != P::TruncateTail
                || t.argument != Some(old.len() as u64)
                || t.second_argument != Some(stride as u64)
                || t.result != 0
                || tail.len() != 3
                || end != old.len()
            {
                return err("mutation actual truncate extent differs");
            }
            buffer.bytes.truncate(start);
        }
        TypedMutationExitOperation::Replace { .. } => {
            if tail.len() != stride + 2 {
                return err("mutation actual replacement extent differs");
            }
            let bytes = tail[..stride]
                .iter()
                .enumerate()
                .map(|(i, w)| {
                    if w.site.primitive != P::Write
                        || w.argument != Some((start + i) as u64)
                        || w.site.lane != Some(i as u16)
                        || w.result != 0
                    {
                        return Err("mutation replacement actual lane differs");
                    }
                    w.second_argument
                        .and_then(|b| u8::try_from(b).ok())
                        .ok_or("mutation replacement actual byte")
                })
                .collect::<Result<Vec<_>, _>>()?;
            state.canonical(e.shape, &bytes)?;
            buffer.bytes[start..end].copy_from_slice(&bytes);
        }
    }
    let new_len = buffer.bytes.len() as i64;
    let last = tail.last().ok_or("mutation post-cap query absent")?;
    let before_last = tail
        .get(
            tail.len()
                .checked_sub(2)
                .ok_or("mutation post-len absent")?,
        )
        .ok_or("mutation post-len query absent")?;
    if last.site.primitive != P::Cap
        || last.result != cap as i64
        || before_last.site.primitive != P::Len
        || before_last.result != new_len
        || live != expected
    {
        return err("mutation post extent, prefix or peer differs");
    }
    Ok(())
}

/// Separate private decoded observation only; the caller must independently compare the exact linked image and source histories.
#[doc(hidden)]
pub fn model_closed_typed_mutation_elf(
    bytes: &[u8],
    fuel: u64,
    frame: &TypedMutationFixtureFrame,
    allocations: &[ResourceFixtureAllocation],
) -> Result<TypedMutationObservation, String> {
    if bytes.len() > 16 * 1024 * 1024
        || fuel > 5_000_000
        || allocations.len() > 3
        || allocations.len() > usize::from(frame.max_growth_responses)
        || frame.calls.len() > MAX_EVENTS
    {
        return err("mutation observation exceeds fixed budget");
    }
    let used = frame
        .calls
        .iter()
        .map(|c| c.primitive)
        .collect::<BTreeSet<_>>();
    let mut names = vec![b"rable_main\0".as_slice()];
    names.extend(used.iter().map(|p| p.name()));
    let ranges = bounded_resource_symbols(bytes, &names, 0)?;
    let main = ranges[0];
    let (resource, state) = roles(frame, main.1 - main.0)?;
    let mut primitives = BTreeMap::new();
    let mut extra = BTreeMap::new();
    for (p, r) in used.into_iter().zip(ranges[1..].iter().copied()) {
        if let Some(base) = p.original() {
            primitives.insert(base, r);
        } else {
            extra.insert(p, r);
        }
    }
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
        typed: None,
        composed: None,
        mutation: Some(Trace::new(frame, state, extra)),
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
        return err("mutation observation did not finish exact resource cleanup");
    }
    let consumed = watch.allocation_events();
    if consumed > allocations.len() {
        return err("mutation allocations exceed fixed policy");
    }
    let trace = watch.mutation.take().ok_or("mutation trace absent")?;
    trace.finish()?;
    Ok(TypedMutationObservation {
        elf,
        events: trace.events,
        boundaries: trace.boundaries,
        allocations_consumed: consumed,
        unused_allocations: allocations.len() - consumed,
        retired: watch.retired,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn bounded_mutation_range_distinguishes_empty_and_whole_elements() {
        let pop = TypedMutationExitOperation::Pop;
        assert_eq!(pop.range(0, 4).unwrap(), None);
        assert_eq!(pop.range(8, 4).unwrap(), Some((4, 8)));
        assert!(pop.range(7, 4).is_err());
        let replace = TypedMutationExitOperation::Replace {
            index: 1,
            range: Some((4, 8)),
        };
        assert_eq!(replace.range(4, 4).unwrap(), None);
        assert_eq!(replace.range(8, 4).unwrap(), Some((4, 8)));
        assert_eq!(
            TypedMutationExitOperation::Replace {
                index: u64::MAX,
                range: None
            }
            .range(64, 4)
            .unwrap(),
            None
        );
    }
}
