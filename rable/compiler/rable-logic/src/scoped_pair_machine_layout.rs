//! Relative metadata for a separate, bounded two-loan packet ABI.
//! The two source loans are activated/restored atomically. Future decoded
//! observation must bind both input tokens and both hidden return tokens to
//! these ordered slots; no address, machine instruction, emitter or native
//! admission is supplied here. The single-loan profile remains separate.
use super::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ScopedPairFormal {
    pub local: u16,
    pub shape: u16,
    pub mode: LoanMode,
    pub offset: u32,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScopedPairMachineAbi {
    EntryU8,
    /// Two ordered formals of a source Unit function. Both opaque tokens
    /// must return to the exact original lenders, in this same formal order.
    UnitPair([ScopedPairFormal; 2]),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ScopedPairLoan {
    pub lender: u16,
    pub lender_offset: u32,
    pub holder: ScopedPairFormal,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ScopedPairCall {
    pub site: ScopedLoanMachineSite,
    pub callee: u16,
    pub loans: [ScopedPairLoan; 2],
}
#[derive(Debug)]
pub struct ScopedPairMachineFrame {
    function: u16,
    abi: ScopedPairMachineAbi,
    slots: Vec<ScopedLoanMachineSlot>,
    marker_offset: u32,
    markers: BTreeMap<(ScopedLoanMachineSite, ScopedLoanMachinePhase), ScopedLoanMachineMarker>,
    calls: BTreeMap<ScopedLoanMachineSite, ScopedPairCall>,
    returns: BTreeSet<ScopedLoanMachineSite>,
    reserves: BTreeMap<ScopedLoanMachineSite, u64>,
    reads: BTreeMap<ScopedLoanMachineSite, Range<u64>>,
    costs: Vec<usize>,
}
impl LoanLocalGeometry for ScopedPairMachineFrame {
    fn slots(&self) -> &[ScopedLoanMachineSlot] {
        &self.slots
    }
    fn reserve(&mut self, site: ScopedLoanMachineSite, target: u64) {
        self.reserves.insert(site, target);
    }
    fn read(&mut self, site: ScopedLoanMachineSite, range: Range<u64>) {
        self.reads.insert(site, range);
    }
    fn has_reserve(&self, site: ScopedLoanMachineSite) -> bool {
        self.reserves.contains_key(&site)
    }
    fn has_read(&self, site: ScopedLoanMachineSite) -> bool {
        self.reads.contains_key(&site)
    }
}
impl ScopedPairMachineFrame {
    pub fn function(&self) -> u16 {
        self.function
    }
    pub fn abi(&self) -> ScopedPairMachineAbi {
        self.abi
    }
    pub fn slots(&self) -> &[ScopedLoanMachineSlot] {
        &self.slots
    }
    pub fn marker_offset(&self) -> u32 {
        self.marker_offset
    }
    pub fn explicit_frame_bytes(&self) -> u32 {
        self.marker_offset + 8
    }
    pub fn markers(&self) -> impl Iterator<Item = &ScopedLoanMachineMarker> {
        self.markers.values()
    }
    /// LoanStart/LoanEnd each denote an atomic packet boundary. The two
    /// logical events at that boundary remain in the exact ordered history.
    pub fn marker(
        &self,
        at: ScopedLoanMachineSite,
        phase: ScopedLoanMachinePhase,
    ) -> Option<&ScopedLoanMachineMarker> {
        self.markers.get(&(at, phase))
    }
    pub fn calls(&self) -> impl Iterator<Item = &ScopedPairCall> {
        self.calls.values()
    }
    pub fn call(&self, at: ScopedLoanMachineSite) -> Option<&ScopedPairCall> {
        self.calls.get(&at)
    }
    pub fn return_formals(&self, at: ScopedLoanMachineSite) -> Option<[ScopedPairFormal; 2]> {
        if self.returns.contains(&at)
            && let ScopedPairMachineAbi::UnitPair(formals) = self.abi
        {
            Some(formals)
        } else {
            None
        }
    }
    pub fn reserve_byte_target(&self, at: ScopedLoanMachineSite) -> Option<u64> {
        self.reserves.get(&at).copied()
    }
    pub fn read_byte_range(&self, at: ScopedLoanMachineSite) -> Option<Range<u64>> {
        self.reads.get(&at).cloned()
    }
}
#[derive(Debug)]
pub struct PreparedScopedPairMachineLayout<'a> {
    graph: &'a PreparedScopedLoanByteGraph<'a>,
    frames: Vec<ScopedPairMachineFrame>,
    explicit_stack_bound: u32,
    event_bound: usize,
    max_depth: usize,
    max_activations: usize,
}
impl PreparedScopedPairMachineLayout<'_> {
    pub fn graph(&self) -> &PreparedScopedLoanByteGraph<'_> {
        self.graph
    }
    pub fn entry(&self) -> u16 {
        self.graph.entry() as u16
    }
    pub fn frames(&self) -> &[ScopedPairMachineFrame] {
        &self.frames
    }
    pub fn explicit_stack_bound(&self) -> u32 {
        self.explicit_stack_bound
    }
    pub fn event_bound(&self) -> usize {
        self.event_bound
    }
    pub fn max_depth(&self) -> usize {
        self.max_depth
    }
    pub fn max_activations(&self) -> usize {
        self.max_activations
    }
    pub fn max_growth_responses(&self) -> usize {
        self.graph.max_growth_responses()
    }
    pub fn capacity_limit(&self) -> u64 {
        CAP
    }
}
fn pair_roles(
    graph: &PreparedScopedLoanByteGraph<'_>,
    id: usize,
) -> Result<ScopedPairMachineFrame> {
    let f = &graph.verified_module().module().functions[id];
    let function = narrow(id)?;
    let bad = E::BadFrame(function);
    let params = if id == graph.entry() {
        if !f.params.is_empty()
            || !matches!(f.result,FunctionResult::Copy(s) if graph.layout(s).is_some_and(|l|l.ty()==&Ty::U8))
        {
            return Err(bad);
        }
        None
    } else {
        let [a, b] = f.params.as_slice() else {
            return Err(bad);
        };
        if a == b || f.result != FunctionResult::Unit {
            return Err(bad);
        }
        Some([*a, *b])
    };
    let mut offset = 0;
    let mut slots = Vec::new();
    for (local, d) in f.locals.iter().enumerate() {
        narrow(local)?;
        let in_formals = params.is_some_and(|ps| ps.contains(&local));
        let (role, width) = match d.kind {
            LocalKind::Value(shape) if !in_formals => (
                ScopedLoanMachineRole::Copy {
                    shape,
                    mutable: d.mutable,
                },
                graph.layout(shape).ok_or(bad.clone())?.stride(),
            ),
            LocalKind::Owner(o) if !in_formals && o.flavor == OwnerFlavor::Vector => (
                ScopedLoanMachineRole::Owner {
                    shape: o.shape,
                    mutable: d.mutable,
                },
                8,
            ),
            LocalKind::Shared(shape) | LocalKind::Exclusive(shape) if in_formals && !d.mutable => {
                let (mode, s) = d.kind.loan().ok_or(bad.clone())?;
                if s != shape {
                    return Err(bad);
                }
                (ScopedLoanMachineRole::Holder { shape, mode }, 8)
            }
            _ => return Err(bad),
        };
        if !(1..=CAP).contains(&width) {
            return Err(bad);
        }
        let width = width as u32;
        let (reserved_width, end) = aligned_role_geometry(offset, width).ok_or(bad.clone())?;
        slots.push(ScopedLoanMachineSlot {
            role,
            offset,
            width,
            reserved_width,
        });
        offset = end;
    }
    if offset as usize != graph.frames()[id].frame_bytes
        || offset.checked_add(8).is_none_or(|n| n > FRAME)
    {
        return Err(bad);
    }
    let abi = if let Some([a, b]) = params {
        let formal = |local: usize| -> Result<ScopedPairFormal> {
            let s = slots.get(local).ok_or(bad.clone())?;
            let ScopedLoanMachineRole::Holder { shape, mode } = s.role else {
                return Err(bad.clone());
            };
            Ok(ScopedPairFormal {
                local: narrow(local)?,
                shape: narrow(shape)?,
                mode,
                offset: s.offset,
            })
        };
        ScopedPairMachineAbi::UnitPair([formal(a)?, formal(b)?])
    } else {
        ScopedPairMachineAbi::EntryU8
    };
    Ok(ScopedPairMachineFrame {
        function,
        abi,
        slots,
        marker_offset: offset,
        markers: BTreeMap::new(),
        calls: BTreeMap::new(),
        returns: BTreeSet::new(),
        reserves: BTreeMap::new(),
        reads: BTreeMap::new(),
        costs: vec![],
    })
}
fn pair_call(
    frames: &[ScopedPairMachineFrame],
    caller: usize,
    callee: usize,
    args: &[ScopedByteCallArg],
    dest: CallDest,
    at: ScopedLoanMachineSite,
) -> Result<ScopedPairCall> {
    let target = frames.get(callee).ok_or(E::BadSite(at))?;
    let ScopedPairMachineAbi::UnitPair(formals) = target.abi else {
        return Err(E::BadSite(at));
    };
    let [a, b] = args else {
        return Err(E::BadSite(at));
    };
    if dest != CallDest::Unit {
        return Err(E::BadSite(at));
    }
    let frame = &frames[caller];
    let loan = |arg: &ScopedByteCallArg, holder: ScopedPairFormal| -> Result<ScopedPairLoan> {
        let lender = match (holder.mode, arg) {
            (LoanMode::Shared, ScopedByteCallArg::Share(local))
            | (LoanMode::Exclusive, ScopedByteCallArg::Mut(local)) => *local,
            _ => return Err(E::BadSite(at)),
        };
        // Holder forwarding and every alias of a lender are outside ABI.
        if owned(frame, lender, holder.mode == LoanMode::Exclusive, at)?
            != usize::from(holder.shape)
        {
            return Err(E::BadSite(at));
        }
        Ok(ScopedPairLoan {
            lender: narrow(lender)?,
            lender_offset: frame.slots[lender].offset,
            holder,
        })
    };
    let loans = [loan(a, formals[0])?, loan(b, formals[1])?];
    if loans[0].lender == loans[1].lender {
        return Err(E::BadSite(at));
    }
    Ok(ScopedPairCall {
        site: at,
        callee: narrow(callee)?,
        loans,
    })
}
fn pair_marker(
    frame: &mut ScopedPairMachineFrame,
    at: ScopedLoanMachineSite,
    phase: ScopedLoanMachinePhase,
    next: &mut usize,
) -> Result<()> {
    *next = next.checked_add(1).ok_or(E::Bounds)?;
    if *next > EVENTS
        || frame
            .markers
            .insert(
                (at, phase),
                ScopedLoanMachineMarker {
                    site: at,
                    phase,
                    value: narrow(*next)?,
                },
            )
            .is_some()
    {
        return Err(E::Bounds);
    }
    Ok(())
}
fn pair_catalog(
    graph: &PreparedScopedLoanByteGraph<'_>,
    frames: &mut [ScopedPairMachineFrame],
) -> Result<()> {
    use ScopedLoanMachinePhase as P;
    let mut next = 0;
    for id in 0..frames.len() {
        order(graph, id)?;
        let body = &graph.frames()[id];
        let enter = site(id, body.entry, None)?;
        if id != graph.entry() {
            pair_marker(&mut frames[id], enter, P::LoanStart, &mut next)?;
        }
        pair_marker(&mut frames[id], enter, P::Enter, &mut next)?;
        for (block, b) in body.blocks.iter().enumerate() {
            let mut cost = 2usize;
            for (op, instruction) in b.instructions.iter().enumerate() {
                let at = site(id, block, Some(op))?;
                let added = match instruction {
                    ComposedByteInstruction::Local(inst) => {
                        let c = local_cost(graph, &mut frames[id], inst, at)?;
                        pair_marker(&mut frames[id], at, P::Local, &mut next)?;
                        c
                    }
                    ComposedByteInstruction::ScopedCall { callee, args, dest } => {
                        let call = pair_call(frames, id, *callee, args, *dest, at)?;
                        frames[id].calls.insert(at, call);
                        for phase in [P::Call, P::LoanEnd, P::Resume] {
                            pair_marker(&mut frames[id], at, phase, &mut next)?;
                        }
                        // Conservative two-edge packet overhead, including
                        // both logical loan ends in addition to one marker.
                        8
                    }
                    _ => return Err(E::BadSite(at)),
                };
                cost = cost
                    .checked_add(added)
                    .filter(|n| *n <= EVENTS)
                    .ok_or(E::Bounds)?;
            }
            let at = site(id, block, None)?;
            match &b.exit {
                ComposedByteExit::Goto(_) => (),
                ComposedByteExit::Branch { condition, .. } => scalar(
                    graph,
                    operand(graph, &frames[id], condition, at)?,
                    Ty::Bool,
                    at,
                )?,
                ComposedByteExit::ReturnScalar(value)
                    if frames[id].abi == ScopedPairMachineAbi::EntryU8 =>
                {
                    scalar(graph, operand(graph, &frames[id], value, at)?, Ty::U8, at)?;
                    frames[id].returns.insert(at);
                    pair_marker(&mut frames[id], at, P::Return, &mut next)?;
                }
                ComposedByteExit::ReturnUnit
                    if matches!(frames[id].abi, ScopedPairMachineAbi::UnitPair(_)) =>
                {
                    frames[id].returns.insert(at);
                    pair_marker(&mut frames[id], at, P::Return, &mut next)?;
                }
                _ => return Err(E::BadSite(at)),
            }
            frames[id].costs.push(cost);
        }
        if frames[id].returns.is_empty() {
            return Err(E::BadFrame(narrow(id)?));
        }
    }
    Ok(())
}
fn pair_expand(
    graph: &PreparedScopedLoanByteGraph<'_>,
    frames: &[ScopedPairMachineFrame],
    id: usize,
    memo: &mut [Option<Bound>],
    active: &mut BTreeSet<usize>,
) -> Result<Bound> {
    if let Some(b) = memo[id] {
        return Ok(b);
    }
    if !active.insert(id) {
        return Err(E::Bounds);
    }
    // Conservative sum of all reachable blocks/call occurrences. This is
    // deliberately stricter than a path-specific dynamic admission.
    let mut bound = Bound {
        events: 5,
        depth: 1,
        activations: 1,
    };
    for block in order(graph, id)? {
        bound.events = bound
            .events
            .checked_add(frames[id].costs[block])
            .ok_or(E::Bounds)?;
        for op in 0..graph.frames()[id].blocks[block].instructions.len() {
            if let Some(call) = frames[id].call(site(id, block, Some(op))?) {
                let child = pair_expand(graph, frames, usize::from(call.callee), memo, active)?;
                bound.events = bound.events.checked_add(child.events).ok_or(E::Bounds)?;
                bound.depth = bound
                    .depth
                    .max(child.depth.checked_add(1).ok_or(E::Bounds)?);
                bound.activations = bound
                    .activations
                    .checked_add(child.activations)
                    .ok_or(E::Bounds)?;
            }
        }
        bounded(bound)?;
    }
    active.remove(&id);
    let bound = bounded(bound)?;
    memo[id] = Some(bound);
    Ok(bound)
}

#[derive(Clone, Debug)]
struct Packet {
    meta: ScopedPairCall,
    site: SequenceModuleSite,
    bindings: [LoanBinding; 2],
    before: [TypedByteOwnerSnapshot; 2],
    arguments: Vec<ScopedByteArgument>,
}
#[derive(Debug)]
struct PairActive {
    function: usize,
    activation: usize,
    incoming: Option<Packet>,
}
enum PairPending {
    Start(Packet, usize),
    Enter(Packet),
    End(Packet, [TypedByteOwnerSnapshot; 2], usize),
    Resume(Packet),
}
fn packet_relocated(
    prior: &[ComposedByteOwner],
    after: &[ComposedByteOwner],
    bindings: [LoanBinding; 2],
    start: bool,
) -> bool {
    let mut expected = prior.to_vec();
    for binding in bindings {
        let (from, to) = if start {
            (binding.lender, binding.holder)
        } else {
            (binding.holder, binding.lender)
        };
        if find_owner(prior, to).is_some() {
            return false;
        }
        let Some(row) = expected.iter_mut().find(|r| {
            (r.function, r.activation, r.owner.local)
                == (from.function, from.activation, from.local)
        }) else {
            return false;
        };
        if row.owner.identity != binding.identity {
            return false;
        }
        row.function = to.function;
        row.activation = to.activation;
        row.owner.local = to.local;
    }
    expected.sort_by_key(|r| (r.activation, r.function, r.owner.local));
    expected == after
}
fn pair_live(
    plan: &PreparedScopedPairMachineLayout<'_>,
    frames: &[PairActive],
    live: &[ComposedByteOwner],
) -> bool {
    if live.len() > ir::MAX_LIVE_OWNERS {
        return false;
    }
    let mut ids = BTreeSet::new();
    let mut places = BTreeSet::new();
    for row in live {
        let Some(frame) = frames
            .iter()
            .find(|f| (f.function, f.activation) == (row.function, row.activation))
        else {
            return false;
        };
        let Some(slot) = plan.frames[frame.function].slots.get(row.owner.local) else {
            return false;
        };
        let shape = match slot.role {
            ScopedLoanMachineRole::Owner { shape, .. } => shape,
            ScopedLoanMachineRole::Holder { shape, mode } => {
                let Some(packet) = &frame.incoming else {
                    return false;
                };
                let Some(i) = packet
                    .bindings
                    .iter()
                    .position(|b| b.holder.local == row.owner.local)
                else {
                    return false;
                };
                if packet.bindings[i].mode != mode
                    || !same_packet(&packet.before[i], &row.owner, mode)
                {
                    return false;
                }
                shape
            }
            ScopedLoanMachineRole::Copy { .. } => return false,
        };
        let Some(layout) = plan.graph.layout(shape) else {
            return false;
        };
        let stride = layout.stride();
        if row.owner.shape != shape
            || row.owner.flavor != OwnerFlavor::Vector
            || !ids.insert(row.owner.identity)
            || !places.insert((row.activation, row.function, row.owner.local))
            || row.owner.byte_capacity > CAP
            || !row.owner.byte_capacity.is_multiple_of(stride)
            || row.owner.initialized.len() as u64 > row.owner.byte_capacity
            || !(row.owner.initialized.len() as u64).is_multiple_of(stride)
            || row
                .owner
                .initialized
                .chunks_exact(stride as usize)
                .any(|b| layout.decode_copy_bytes(b).is_none())
        {
            return false;
        }
    }
    frames.iter().all(|f| {
        f.incoming.as_ref().is_none_or(|packet| {
            packet
                .bindings
                .iter()
                .zip(&packet.before)
                .all(|(binding, before)| {
                    find_owner(live, binding.lender).is_none()
                        && find_owner(live, binding.holder)
                            .is_some_and(|o| same_packet(before, o, binding.mode))
                })
        })
    })
}
fn peer_unchanged(
    prior: &[ComposedByteOwner],
    after: &[ComposedByteOwner],
    frame: &PairActive,
    event: &ByteSequenceEvent,
) -> bool {
    let suspended = |rows: &[ComposedByteOwner]| {
        rows.iter()
            .filter(|o| o.activation != frame.activation)
            .cloned()
            .collect::<Vec<_>>()
    };
    if suspended(prior) != suspended(after) {
        return false;
    }
    frame.incoming.as_ref().is_none_or(|packet| {
        packet.bindings.iter().all(|binding| {
            let (Some(a), Some(b)) = (
                find_owner(prior, binding.holder),
                find_owner(after, binding.holder),
            ) else {
                return false;
            };
            match event {
                ByteSequenceEvent::Reserve { owner, .. }
                | ByteSequenceEvent::Push { owner, .. }
                    if *owner == binding.holder.local =>
                {
                    same_packet(a, b, binding.mode)
                }
                _ => a == b,
            }
        })
    })
}
fn pair_history(
    plan: &PreparedScopedPairMachineLayout<'_>,
    report: &ComposedByteReport,
    status: u8,
) -> Result<()> {
    use ComposedByteEvent as V;
    use ScopedLoanMachinePhase as P;
    let bad = E::Bounds;
    let mut frames = Vec::<PairActive>::new();
    let mut pending = None;
    let mut next = 1usize;
    let mut prior = Vec::new();
    let mut finished = false;
    if report.steps.len() > plan.event_bound {
        return Err(bad);
    }
    let active_site = |frames: &[PairActive], step: &ComposedByteStep| {
        frames.last().is_some_and(|f| {
            (f.function, f.activation) == (step.site.function, step.site.activation)
        })
    };
    let marker = |at: ScopedLoanMachineSite, phase: P| {
        plan.frames
            .get(usize::from(at.function))
            .is_some_and(|f| f.marker(at, phase).is_some())
    };
    for step in &report.steps {
        if finished {
            return Err(bad);
        }
        let at = dynamic(step.site)?;
        match (&step.event, pending.take()) {
            (
                V::ScopedEnter {
                    caller: None,
                    arguments,
                },
                None,
            ) if frames.is_empty()
                && next == 1
                && step.site.function == plan.graph.entry()
                && step.site.activation == 0
                && arguments.is_empty()
                && step.live.is_empty()
                && marker(at, P::Enter) =>
            {
                frames.push(PairActive {
                    function: step.site.function,
                    activation: 0,
                    incoming: None,
                });
            }
            (
                V::ScopedCall {
                    callee,
                    callee_activation,
                    arguments,
                    dest: CallDest::Unit,
                },
                None,
            ) => {
                if !active_site(&frames, step)
                    || step.live != prior
                    || *callee_activation != next
                    || !marker(at, P::Call)
                {
                    return Err(bad);
                }
                let meta = *plan.frames[step.site.function]
                    .call(at)
                    .ok_or(bad.clone())?;
                if usize::from(meta.callee) != *callee {
                    return Err(bad);
                }
                let [a, b] = arguments.as_slice() else {
                    return Err(bad);
                };
                let prepare = |i: usize,
                               arg: &ScopedByteArgument|
                 -> Result<(LoanBinding, TypedByteOwnerSnapshot)> {
                    let loan = meta.loans[i];
                    let lender = LoanPlace {
                        function: step.site.function,
                        activation: step.site.activation,
                        local: usize::from(loan.lender),
                    };
                    let holder = LoanPlace {
                        function: *callee,
                        activation: *callee_activation,
                        local: usize::from(loan.holder.local),
                    };
                    let old = find_owner(&prior, lender).ok_or(bad.clone())?;
                    let supplied = match (loan.holder.mode, arg) {
                        (LoanMode::Shared, ScopedByteArgument::Share(v))
                        | (LoanMode::Exclusive, ScopedByteArgument::Mut(v)) => v,
                        _ => return Err(bad.clone()),
                    };
                    if supplied != old
                        || old.shape != usize::from(loan.holder.shape)
                        || old.flavor != OwnerFlavor::Vector
                    {
                        return Err(bad.clone());
                    }
                    Ok((
                        LoanBinding {
                            lender,
                            holder,
                            shape: old.shape,
                            mode: loan.holder.mode,
                            identity: old.identity,
                        },
                        old.clone(),
                    ))
                };
                let (a, x) = prepare(0, a)?;
                let (b, y) = prepare(1, b)?;
                if a.identity == b.identity {
                    return Err(bad);
                }
                next = next.checked_add(1).ok_or(E::Bounds)?;
                pending = Some(PairPending::Start(
                    Packet {
                        meta,
                        site: step.site,
                        bindings: [a, b],
                        before: [x, y],
                        arguments: arguments.clone(),
                    },
                    0,
                ));
            }
            (V::LoanStart { binding, before }, Some(PairPending::Start(packet, i))) => {
                let child = packet.bindings[0].holder;
                let physical = site(
                    child.function,
                    plan.graph.frames()[child.function].entry,
                    None,
                )?;
                if step.site != packet.site
                    || *binding != packet.bindings[i]
                    || *before != packet.before[i]
                    || !marker(physical, P::LoanStart)
                {
                    return Err(bad);
                }
                if i == 0 {
                    if !packet_relocated(&prior, &step.live, packet.bindings, true) {
                        return Err(bad);
                    }
                    frames.push(PairActive {
                        function: child.function,
                        activation: child.activation,
                        incoming: Some(packet.clone()),
                    });
                    pending = Some(PairPending::Start(packet, 1));
                } else {
                    if prior != step.live {
                        return Err(bad);
                    }
                    pending = Some(PairPending::Enter(packet));
                }
            }
            (
                V::ScopedEnter {
                    caller: Some(caller),
                    arguments,
                },
                Some(PairPending::Enter(packet)),
            ) => {
                if !active_site(&frames, step)
                    || *caller != packet.site
                    || *arguments != packet.arguments
                    || prior != step.live
                    || usize::from(at.block) != plan.graph.frames()[step.site.function].entry
                    || !marker(at, P::Enter)
                {
                    return Err(bad);
                }
            }
            (V::Operation(event), None) => {
                let top = frames.last().ok_or(bad.clone())?;
                let Some(op) = step.site.site.op else {
                    return Err(bad);
                };
                let Some(ComposedByteInstruction::Local(inst)) = plan.graph.frames()
                    [step.site.function]
                    .blocks
                    .get(step.site.site.block)
                    .and_then(|b| b.instructions.get(op))
                else {
                    return Err(bad);
                };
                if !active_site(&frames, step)
                    || !marker(at, P::Local)
                    || !local_matches(&plan.frames[step.site.function], at, inst, event)
                    || !peer_unchanged(&prior, &step.live, top, event)
                {
                    return Err(bad);
                }
            }
            (
                V::ScopedReturn {
                    caller: Some(caller),
                    arguments,
                    value: ComposedByteReturn::Unit,
                },
                None,
            ) => {
                let top = frames.last().ok_or(bad.clone())?;
                let packet = top.incoming.as_ref().ok_or(bad.clone())?;
                if !active_site(&frames, step)
                    || *caller != packet.site
                    || *arguments != packet.arguments
                    || prior != step.live
                    || plan.frames[top.function].return_formals(at)
                        != Some([packet.meta.loans[0].holder, packet.meta.loans[1].holder])
                    || !marker(at, P::Return)
                    || step
                        .live
                        .iter()
                        .filter(|o| o.activation == top.activation)
                        .count()
                        != 2
                {
                    return Err(bad);
                }
                let holder = |i: usize| -> Result<TypedByteOwnerSnapshot> {
                    let o = find_owner(&step.live, packet.bindings[i].holder).ok_or(bad.clone())?;
                    if !same_packet(&packet.before[i], o, packet.bindings[i].mode) {
                        return Err(bad.clone());
                    }
                    Ok(o.clone())
                };
                pending = Some(PairPending::End(
                    packet.clone(),
                    [holder(0)?, holder(1)?],
                    0,
                ));
            }
            (V::LoanEnd { binding, after }, Some(PairPending::End(packet, holders, i))) => {
                let mut expected = holders[i].clone();
                expected.local = packet.bindings[i].lender.local;
                if step.site != packet.site
                    || *binding != packet.bindings[i]
                    || *after != expected
                    || !marker(at, P::LoanEnd)
                {
                    return Err(bad);
                }
                if i == 0 {
                    if !packet_relocated(&prior, &step.live, packet.bindings, false) {
                        return Err(bad);
                    }
                    let retired = frames.pop().ok_or(bad.clone())?;
                    if retired.activation != binding.holder.activation
                        || retired.function != binding.holder.function
                        || !active_site(&frames, step)
                    {
                        return Err(bad);
                    }
                    pending = Some(PairPending::End(packet, holders, 1));
                } else {
                    if prior != step.live || !active_site(&frames, step) {
                        return Err(bad);
                    }
                    pending = Some(PairPending::Resume(packet));
                }
            }
            (
                V::ScopedResume {
                    callee_activation,
                    dest: CallDest::Unit,
                    value: ComposedByteReturn::Unit,
                },
                Some(PairPending::Resume(packet)),
            ) => {
                if !active_site(&frames, step)
                    || step.site != packet.site
                    || *callee_activation != packet.bindings[0].holder.activation
                    || prior != step.live
                    || !marker(at, P::Resume)
                {
                    return Err(bad);
                }
            }
            (
                V::ScopedReturn {
                    caller: None,
                    arguments,
                    value: ComposedByteReturn::Copy(v),
                },
                None,
            ) => {
                if frames.len() != 1
                    || !active_site(&frames, step)
                    || !arguments.is_empty()
                    || !prior.is_empty()
                    || !step.live.is_empty()
                    || plan.graph.layout(v.shape).is_none_or(|l| l.ty() != &Ty::U8)
                    || v.bytes != [status]
                    || !marker(at, P::Return)
                {
                    return Err(bad);
                }
                frames.pop();
                finished = true;
            }
            _ => return Err(bad),
        }
        if frames.len() > plan.max_depth
            || next > plan.max_activations
            || !pair_live(plan, &frames, &step.live)
        {
            return Err(bad);
        }
        prior = step.live.clone();
    }
    if !finished || !frames.is_empty() || pending.is_some() || !report.live.is_empty() {
        return Err(bad);
    }
    Ok(())
}
/// New separate proof-bound profile. It cannot broaden the one-loan
/// machine layout, typed-sequence route, or any native mode.
pub fn prepare_scoped_pair_machine_layout<'a>(
    graph: &'a PreparedScopedLoanByteGraph<'a>,
) -> Result<PreparedScopedPairMachineLayout<'a>> {
    let verified = graph.verified_module();
    let module = verified.module();
    if ir::check_module(module).ok().as_ref() != Some(verified.bounds())
        || graph.frames().len() != module.functions.len()
        || graph.max_growth_responses() > GROWTH
        || verified.bounds().peak_owners > ir::MAX_LIVE_OWNERS
        || verified.bounds().call_depth > ir::MAX_CALL_DEPTH
        || module.shapes.len() > ir::MAX_SHAPES
    {
        return Err(E::Bounds);
    }
    let mut frames = (0..module.functions.len())
        .map(|id| pair_roles(graph, id))
        .collect::<Result<Vec<_>>>()?;
    let explicit_stack_bound = frames.iter().try_fold(0u32, |n, f| {
        n.checked_add(f.explicit_frame_bytes()).ok_or(E::Bounds)
    })?;
    if explicit_stack_bound > STACK {
        return Err(E::Bounds);
    }
    pair_catalog(graph, &mut frames)?;
    let mut memo = vec![None; frames.len()];
    for id in 0..frames.len() {
        pair_expand(graph, &frames, id, &mut memo, &mut BTreeSet::new())?;
    }
    let bound = memo[graph.entry()].ok_or(E::Bounds)?;
    let plan = PreparedScopedPairMachineLayout {
        graph,
        frames,
        explicit_stack_bound,
        event_bound: bound.events,
        max_depth: bound.depth,
        max_activations: bound.activations,
    };
    let k = graph.max_growth_responses();
    let mut actual_pair = false;
    for mask in 0..(1usize << k) {
        let response = (0..k)
            .map(|i| {
                if mask & (1 << i) == 0 {
                    R::Denied
                } else {
                    R::Available
                }
            })
            .collect::<Vec<_>>();
        let report = evaluate_scoped_loan_byte_graph(graph, &response);
        let ComposedByteCompletion::Returned(status) = report.completion else {
            return Err(E::BadHistory(mask));
        };
        if report
            .responses_consumed
            .checked_add(report.unused_responses)
            != Some(k)
            || pair_history(&plan, &report, status).is_err()
        {
            return Err(E::BadHistory(mask));
        }
        actual_pair |= report
            .steps
            .iter()
            .any(|s| matches!(s.event, ComposedByteEvent::LoanStart { .. }));
    }
    if !actual_pair {
        return Err(E::Bounds);
    }
    Ok(plan)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{prepare_scoped_loan_byte_graph, verify_sequence_module};
    use rable_semantics::owned_sequence_reference::{ModuleCompletion, run_module};
    const SHARED: &str = r#"
#[verified] fn inspect(first:&Vec<u8>,second:&Vec<u8>) effects [Alloc] ensures{true}
{let one:u64=vec_len(first);let two:u64=vec_len(second);return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==83}
{let first:Vec<u8>=vec_empty::<u8>();let second:Vec<u8>=vec_empty::<u8>();inspect(&first,&second);vec_drop(first);vec_drop(second);return 83;}
"#;
    const MIXED: &str = r#"
#[verified] fn inspect(first:&Vec<i16>,second:&mut Vec<i16>) effects [Alloc] ensures{true}
{
 let value:i16=vec_at(first,0);
 let room:bool=vec_try_reserve(second,1);
 if room {let added:bool=vec_try_push(second,-123);} else {}
 return;
}
#[verified] fn main()->u8 effects [Alloc] ensures{result==17 || result==42}
{
 let mut first:Vec<i16>=vec_empty::<i16>();
 let mut second:Vec<i16>=vec_empty::<i16>();
 let peer:Vec<u8>=vec_empty::<u8>();
 let enough:bool=vec_try_reserve(&mut first,1);
 if enough {} else {vec_drop(first);vec_drop(second);vec_drop(peer);return 17;}
 let added:bool=vec_try_push(&mut first,321);
 if added {} else {vec_drop(first);vec_drop(second);vec_drop(peer);return 99;}
 inspect(&first,&mut second);
 let count:u64=vec_len(&second);
 vec_drop(first);vec_drop(second);vec_drop(peer);return 42;
}
"#;
    fn module(s: &str) -> ir::SequenceModule {
        ir::lower_module(&rable_syntax::parse(s).unwrap()).unwrap()
    }
    #[test]
    fn pair_loan_distinct_shared_and_mixed_packets_have_exact_atomic_histories() {
        for (src, k, modes) in [
            (SHARED, 0, [LoanMode::Shared, LoanMode::Shared]),
            (MIXED, 2, [LoanMode::Shared, LoanMode::Exclusive]),
        ] {
            let module = module(src);
            let verified = verify_sequence_module(&module).unwrap();
            let graph = prepare_scoped_loan_byte_graph(&verified).unwrap();
            assert!(prepare_scoped_loan_machine_layout(&graph).is_err());
            let pair = prepare_scoped_pair_machine_layout(&graph).unwrap();
            assert_eq!(pair.max_growth_responses(), k);
            let main = &pair.frames()[usize::from(pair.entry())];
            let call = *main.calls().next().unwrap();
            assert_ne!(call.loans[0].lender, call.loans[1].lender);
            assert_ne!(call.loans[0].lender_offset, call.loans[1].lender_offset);
            let helper = &pair.frames()[usize::from(call.callee)];
            let ScopedPairMachineAbi::UnitPair(formals) = helper.abi() else {
                panic!("pair formal missing")
            };
            assert_eq!(formals.map(|p| p.mode), modes);
            assert_eq!(formals, call.loans.map(|l| l.holder));
            assert_ne!(formals[0].offset, formals[1].offset);
            for len in 0..=k {
                for mask in 0..(1usize << len) {
                    let response = (0..len)
                        .map(|i| {
                            if mask & (1 << i) == 0 {
                                R::Denied
                            } else {
                                R::Available
                            }
                        })
                        .collect::<Vec<_>>();
                    let report = evaluate_scoped_loan_byte_graph(&graph, &response);
                    let reference = run_module(&module, &response, ir::MAX_WORK as u64).unwrap();
                    assert_eq!(report.responses_consumed, reference.reserves_consumed);
                    match report.completion{
                        ComposedByteCompletion::Returned(status)=>{
                            assert_eq!(reference.completion,ModuleCompletion::Returned(Some(ir::Value::U8(status))));
                            pair_history(&pair,&report,status).unwrap();
                            let loans=report.steps.iter().filter(|s|matches!(s.event,ComposedByteEvent::LoanStart{..}|ComposedByteEvent::LoanEnd{..})).collect::<Vec<_>>();
                            if status==17{assert!(loans.is_empty());}else{
                                assert_eq!(loans.len(),4);
                                assert_eq!(loans[0].live,loans[1].live);assert_eq!(loans[2].live,loans[3].live);
                                let bindings=loans.iter().map(|s|match &s.event{ComposedByteEvent::LoanStart{binding,..}|ComposedByteEvent::LoanEnd{binding,..}=>*binding,_=>unreachable!()}).collect::<Vec<_>>();
                                assert_eq!(&bindings[..2],&bindings[2..]);
                                assert_ne!(bindings[0].identity,bindings[1].identity);
                            }
                        }
                        ComposedByteCompletion::Stopped{error:crate::SequenceByteError::MissingResponse,..}=>assert!(matches!(reference.completion,ModuleCompletion::Incomplete(rable_semantics::owned_sequence_reference::Incomplete::MissingReserveResponse))),
                        other=>panic!("unexpected pair completion {other:?}"),
                    }
                }
            }
        }
    }
    #[test]
    fn pair_metadata_rejects_aliasing_forwarded_holder_and_partial_relocation() {
        let mut bad = module(MIXED);
        let entry = bad.entry;
        let args = bad.functions[entry]
            .blocks
            .iter_mut()
            .flat_map(|b| &mut b.ops)
            .find_map(|op| match op {
                ir::Op::Call { args, .. } => Some(args),
                _ => None,
            })
            .unwrap();
        let ir::CallArg::Share(local) = args[0] else {
            panic!("missing shared arg")
        };
        args[1] = ir::CallArg::Mut(local);
        assert!(verify_sequence_module(&bad).is_err());
        let verified = verify_sequence_module(&module(MIXED)).unwrap();
        let graph = prepare_scoped_loan_byte_graph(&verified).unwrap();
        let pair = prepare_scoped_pair_machine_layout(&graph).unwrap();
        let call = *pair.frames()[usize::from(pair.entry())]
            .calls()
            .next()
            .unwrap();
        let helper = usize::from(call.callee);
        let [a, b] = call.loans;
        let forwarded = [
            ScopedByteCallArg::Share(usize::from(a.holder.local)),
            ScopedByteCallArg::Mut(usize::from(b.holder.local)),
        ];
        assert!(
            pair_call(
                &pair.frames,
                helper,
                helper,
                &forwarded,
                CallDest::Unit,
                site(helper, 0, Some(0)).unwrap()
            )
            .is_err()
        );
        // Even shared/shared aliases are excluded by this disjoint packet ABI.
        let verified_shared = verify_sequence_module(&module(SHARED)).unwrap();
        let shared_graph = prepare_scoped_loan_byte_graph(&verified_shared).unwrap();
        let shared = prepare_scoped_pair_machine_layout(&shared_graph).unwrap();
        let entry = usize::from(shared.entry());
        let call = *shared.frames()[entry].calls().next().unwrap();
        let same = ScopedByteCallArg::Share(usize::from(call.loans[0].lender));
        assert!(
            pair_call(
                &shared.frames,
                entry,
                usize::from(call.callee),
                &[same.clone(), same],
                CallDest::Unit,
                call.site
            )
            .is_err()
        );
        let mut report = evaluate_scoped_loan_byte_graph(&graph, &[R::Available; 2]);
        let start = report
            .steps
            .iter()
            .position(|s| matches!(s.event, ComposedByteEvent::LoanStart { .. }))
            .unwrap();
        report.steps.swap(start, start + 1);
        assert!(pair_history(&pair, &report, 42).is_err());
        let mut report = evaluate_scoped_loan_byte_graph(&graph, &[R::Available; 2]);
        let binding = match &report.steps[start + 1].event {
            ComposedByteEvent::LoanStart { binding, .. } => *binding,
            _ => unreachable!(),
        };
        // A single relocated member plus one original lender is not the atomic pair.
        let rows = &mut report.steps[start].live;
        let row = rows
            .iter_mut()
            .find(|r| {
                (r.function, r.activation, r.owner.local)
                    == (
                        binding.holder.function,
                        binding.holder.activation,
                        binding.holder.local,
                    )
            })
            .unwrap();
        row.function = binding.lender.function;
        row.activation = binding.lender.activation;
        row.owner.local = binding.lender.local;
        rows.sort_by_key(|r| (r.activation, r.function, r.owner.local));
        assert!(pair_history(&pair, &report, 42).is_err());
        let mut report = evaluate_scoped_loan_byte_graph(&graph, &[R::Available; 2]);
        let end = report
            .steps
            .iter()
            .position(|s| matches!(s.event, ComposedByteEvent::LoanEnd { .. }))
            .unwrap();
        report.steps.swap(end, end + 1);
        assert!(pair_history(&pair, &report, 42).is_err());
    }
}
