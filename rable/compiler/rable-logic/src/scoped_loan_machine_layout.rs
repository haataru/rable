//! Sealed relative frame/site metadata for the first narrow private
//! scoped-loan machine candidate. No actual code, addresses, symbols,
//! machine observation, runtime permissions or executable admission.
use crate::{
    ByteSequenceEvent, ByteSequenceInstruction as Op, ByteSequenceOperand, ComposedByteCompletion,
    ComposedByteEvent, ComposedByteExit, ComposedByteInstruction, ComposedByteOwner,
    ComposedByteReport, ComposedByteReturn, ComposedByteStep, LoanBinding, LoanPlace,
    PreparedScopedLoanByteGraph, ScopedByteArgument, ScopedByteCallArg, SequenceModuleSite,
    TypedByteOwnerSnapshot, evaluate_scoped_loan_byte_graph,
    typed_machine_layout::aligned_role_geometry,
};
use rable_mir::{
    BlockId, Ty,
    owned_sequence::{self as ir, CallDest, FunctionResult, LoanMode, LocalKind, OwnerFlavor},
};
use rable_semantics::resource_reference::ReserveResponse as R;
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

const CAP: u64 = 64;
const FRAME: u32 = 2048;
const STACK: u32 = 4096;
const EVENTS: usize = 4096;
const GROWTH: usize = 3;

#[path = "scoped_pair_machine_layout.rs"]
mod pair;
pub use pair::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct ScopedLoanMachineSite {
    pub function: u16,
    pub block: u16,
    pub op: Option<u16>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum ScopedLoanMachinePhase {
    Enter,
    Local,
    Call,
    LoanStart,
    Return,
    LoanEnd,
    Resume,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ScopedLoanMachineMarker {
    pub site: ScopedLoanMachineSite,
    pub phase: ScopedLoanMachinePhase,
    /// Unique static nonzero word; actual stores require independent decoding.
    pub value: u16,
}
/// Source Unit helper; the future private machine ABI must restore the
/// actual same single handle received in its sole argument. No user result
/// owner or independent hidden alias token is part of this metadata.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScopedLoanMachineAbi {
    EntryU8,
    LoanUnit {
        mode: LoanMode,
        shape: u16,
        param: u16,
    },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScopedLoanMachineRole {
    Copy { shape: ir::ShapeId, mutable: bool },
    Owner { shape: ir::ShapeId, mutable: bool },
    Holder { shape: ir::ShapeId, mode: LoanMode },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ScopedLoanMachineSlot {
    role: ScopedLoanMachineRole,
    offset: u32,
    width: u32,
    reserved_width: u32,
}
impl ScopedLoanMachineSlot {
    pub fn role(&self) -> ScopedLoanMachineRole {
        self.role
    }
    pub fn offset(&self) -> u32 {
        self.offset
    }
    pub fn width(&self) -> u32 {
        self.width
    }
    pub fn reserved_width(&self) -> u32 {
        self.reserved_width
    }
}
/// Actual caller and callee relative role identities; the lender must be
/// vacant-but-reserved while the holder is live. Both offsets are relative
/// to their own distinct activation's explicit role area.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ScopedLoanMachineCall {
    pub site: ScopedLoanMachineSite,
    pub callee: u16,
    pub lender: u16,
    pub holder: u16,
    pub mode: LoanMode,
    pub shape: u16,
    pub lender_offset: u32,
    pub holder_offset: u32,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ScopedLoanMachineLayoutError {
    Bounds,
    BadFrame(u16),
    BadSite(ScopedLoanMachineSite),
    BadHistory(usize),
}
use ScopedLoanMachineLayoutError as E;
type Result<T> = std::result::Result<T, E>;

#[derive(Debug)]
pub struct ScopedLoanMachineFrame {
    function: u16,
    abi: ScopedLoanMachineAbi,
    slots: Vec<ScopedLoanMachineSlot>,
    marker_offset: u32,
    markers: BTreeMap<(ScopedLoanMachineSite, ScopedLoanMachinePhase), ScopedLoanMachineMarker>,
    calls: BTreeMap<ScopedLoanMachineSite, ScopedLoanMachineCall>,
    returns: BTreeSet<ScopedLoanMachineSite>,
    reserves: BTreeMap<ScopedLoanMachineSite, u64>,
    reads: BTreeMap<ScopedLoanMachineSite, Range<u64>>,
    costs: Vec<usize>,
}
impl ScopedLoanMachineFrame {
    pub fn function(&self) -> u16 {
        self.function
    }
    pub fn abi(&self) -> ScopedLoanMachineAbi {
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
    pub fn marker(
        &self,
        site: ScopedLoanMachineSite,
        phase: ScopedLoanMachinePhase,
    ) -> Option<&ScopedLoanMachineMarker> {
        self.markers.get(&(site, phase))
    }
    pub fn calls(&self) -> impl Iterator<Item = &ScopedLoanMachineCall> {
        self.calls.values()
    }
    pub fn call(&self, site: ScopedLoanMachineSite) -> Option<&ScopedLoanMachineCall> {
        self.calls.get(&site)
    }
    pub fn returns(&self) -> impl Iterator<Item = &ScopedLoanMachineSite> {
        self.returns.iter()
    }
    pub fn return_holder(&self, site: ScopedLoanMachineSite) -> Option<u16> {
        if self.returns.contains(&site)
            && let ScopedLoanMachineAbi::LoanUnit { param, .. } = self.abi
        {
            Some(param)
        } else {
            None
        }
    }
    pub fn reserve_byte_target(&self, site: ScopedLoanMachineSite) -> Option<u64> {
        self.reserves.get(&site).copied()
    }
    pub fn read_byte_range(&self, site: ScopedLoanMachineSite) -> Option<Range<u64>> {
        self.reads.get(&site).cloned()
    }
}
/// Sealed read-only metadata bound to this exact closed scoped source graph.
/// Relative frame extent is not actual machine stack geometry. No native
/// token or conversion to other profile types exists.
#[derive(Debug)]
pub struct PreparedScopedLoanMachineLayout<'a> {
    graph: &'a PreparedScopedLoanByteGraph<'a>,
    frames: Vec<ScopedLoanMachineFrame>,
    explicit_stack_bound: u32,
    event_bound: usize,
    max_depth: usize,
    max_activations: usize,
}
impl PreparedScopedLoanMachineLayout<'_> {
    pub fn graph(&self) -> &PreparedScopedLoanByteGraph<'_> {
        self.graph
    }
    pub fn frames(&self) -> &[ScopedLoanMachineFrame] {
        &self.frames
    }
    pub fn entry(&self) -> u16 {
        self.graph.entry() as u16
    }
    pub fn capacity_limit(&self) -> u64 {
        CAP
    }
    pub fn live_owner_limit(&self) -> usize {
        ir::MAX_LIVE_OWNERS
    }
    pub fn max_growth_responses(&self) -> usize {
        self.graph.max_growth_responses()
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
}
fn narrow(n: usize) -> Result<u16> {
    u16::try_from(n).map_err(|_| E::Bounds)
}
fn site(function: usize, block: usize, op: Option<usize>) -> Result<ScopedLoanMachineSite> {
    Ok(ScopedLoanMachineSite {
        function: narrow(function)?,
        block: narrow(block)?,
        op: op.map(narrow).transpose()?,
    })
}
fn dynamic(s: SequenceModuleSite) -> Result<ScopedLoanMachineSite> {
    site(s.function, s.site.block, s.site.op)
}
fn abi(graph: &PreparedScopedLoanByteGraph<'_>, id: usize) -> Result<ScopedLoanMachineAbi> {
    let f = &graph.verified_module().module().functions[id];
    let bad = E::BadFrame(narrow(id)?);
    if id == graph.entry() {
        if f.params.is_empty()
            && matches!(f.result,FunctionResult::Copy(s) if graph.layout(s).is_some_and(|l|l.ty()==&Ty::U8))
        {
            return Ok(ScopedLoanMachineAbi::EntryU8);
        }
        return Err(bad);
    }
    let [param] = f.params.as_slice() else {
        return Err(bad);
    };
    let d = f.locals.get(*param).ok_or(bad.clone())?;
    if f.result != FunctionResult::Unit || d.mutable {
        return Err(bad);
    }
    let (mode, shape) = d.kind.loan().ok_or(bad)?;
    Ok(ScopedLoanMachineAbi::LoanUnit {
        mode,
        shape: narrow(shape)?,
        param: narrow(*param)?,
    })
}
fn roles(
    graph: &PreparedScopedLoanByteGraph<'_>,
    id: usize,
    abi: ScopedLoanMachineAbi,
) -> Result<ScopedLoanMachineFrame> {
    let f = &graph.verified_module().module().functions[id];
    let body = &graph.frames()[id];
    let function = narrow(id)?;
    let bad = E::BadFrame(function);
    let mut offset = 0u32;
    let mut slots = Vec::new();
    for (local, d) in f.locals.iter().enumerate() {
        narrow(local)?;
        let (role, width) = match d.kind {
            LocalKind::Value(shape) => (
                ScopedLoanMachineRole::Copy {
                    shape,
                    mutable: d.mutable,
                },
                graph.layout(shape).ok_or(bad.clone())?.stride(),
            ),
            LocalKind::Owner(o) if o.flavor == OwnerFlavor::Vector => (
                ScopedLoanMachineRole::Owner {
                    shape: o.shape,
                    mutable: d.mutable,
                },
                8,
            ),
            LocalKind::Shared(shape) | LocalKind::Exclusive(shape) if matches!(abi,ScopedLoanMachineAbi::LoanUnit{mode,shape:s,param} if !d.mutable && usize::from(param)==local && usize::from(s)==shape && d.kind.loan()==Some((mode,shape))) =>
            {
                let mode = d.kind.loan().ok_or(bad.clone())?.0;
                (ScopedLoanMachineRole::Holder { shape, mode }, 8)
            }
            _ => return Err(bad),
        };
        if !(1..=CAP).contains(&width) {
            return Err(bad);
        }
        let width = width as u32;
        let (reserved_width, _) = aligned_role_geometry(offset, width).ok_or(bad.clone())?;
        slots.push(ScopedLoanMachineSlot {
            role,
            offset,
            width,
            reserved_width,
        });
        offset = offset.checked_add(reserved_width).ok_or(E::Bounds)?;
    }
    if offset as usize != body.frame_bytes || offset.checked_add(8).is_none_or(|n| n > FRAME) {
        return Err(bad);
    }
    Ok(ScopedLoanMachineFrame {
        function,
        abi,
        slots,
        marker_offset: offset,
        markers: BTreeMap::new(),
        calls: BTreeMap::new(),
        returns: BTreeSet::new(),
        reserves: BTreeMap::new(),
        reads: BTreeMap::new(),
        costs: Vec::new(),
    })
}
// Shared structural validation only. A second ABI must still supply its
// own exact call, marker, return and whole-history checks.
trait LoanLocalGeometry {
    fn slots(&self) -> &[ScopedLoanMachineSlot];
    fn reserve(&mut self, site: ScopedLoanMachineSite, target: u64);
    fn read(&mut self, site: ScopedLoanMachineSite, range: Range<u64>);
    fn has_reserve(&self, site: ScopedLoanMachineSite) -> bool;
    fn has_read(&self, site: ScopedLoanMachineSite) -> bool;
}
impl LoanLocalGeometry for ScopedLoanMachineFrame {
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
fn owned(
    frame: &impl LoanLocalGeometry,
    local: usize,
    write: bool,
    at: ScopedLoanMachineSite,
) -> Result<usize> {
    match frame.slots().get(local).map(|s| s.role) {
        Some(ScopedLoanMachineRole::Owner { shape, mutable }) if !write || mutable => Ok(shape),
        _ => Err(E::BadSite(at)),
    }
}
fn access(
    frame: &impl LoanLocalGeometry,
    local: usize,
    write: bool,
    at: ScopedLoanMachineSite,
) -> Result<usize> {
    match frame.slots().get(local).map(|s| s.role) {
        Some(ScopedLoanMachineRole::Holder { shape, mode })
            if !write || mode == LoanMode::Exclusive =>
        {
            Ok(shape)
        }
        _ => owned(frame, local, write, at),
    }
}
fn copy_shape(
    frame: &impl LoanLocalGeometry,
    local: usize,
    at: ScopedLoanMachineSite,
) -> Result<usize> {
    match frame.slots().get(local).map(|s| s.role) {
        Some(ScopedLoanMachineRole::Copy { shape, .. }) => Ok(shape),
        _ => Err(E::BadSite(at)),
    }
}
fn operand(
    graph: &PreparedScopedLoanByteGraph<'_>,
    frame: &impl LoanLocalGeometry,
    value: &ByteSequenceOperand,
    at: ScopedLoanMachineSite,
) -> Result<usize> {
    match value {
        ByteSequenceOperand::Local(l) => copy_shape(frame, *l, at),
        ByteSequenceOperand::Literal(v) => {
            graph
                .layout(v.shape)
                .and_then(|l| l.decode_copy_bytes(&v.bytes))
                .ok_or(E::BadSite(at))?;
            Ok(v.shape)
        }
    }
}
fn literal(
    graph: &PreparedScopedLoanByteGraph<'_>,
    value: &ByteSequenceOperand,
    at: ScopedLoanMachineSite,
) -> Result<u64> {
    let ByteSequenceOperand::Literal(v) = value else {
        return Err(E::BadSite(at));
    };
    if graph.layout(v.shape).is_none_or(|l| l.ty() != &Ty::U64) {
        return Err(E::BadSite(at));
    }
    Ok(u64::from_le_bytes(
        v.bytes.as_slice().try_into().map_err(|_| E::BadSite(at))?,
    ))
}
fn width(
    graph: &PreparedScopedLoanByteGraph<'_>,
    shape: usize,
    at: ScopedLoanMachineSite,
) -> Result<u64> {
    graph
        .layout(shape)
        .map(|l| l.stride())
        .filter(|n| (1..=CAP).contains(n))
        .ok_or(E::BadSite(at))
}
fn scalar(
    graph: &PreparedScopedLoanByteGraph<'_>,
    shape: usize,
    ty: Ty,
    at: ScopedLoanMachineSite,
) -> Result<()> {
    if graph.layout(shape).is_some_and(|l| l.ty() == &ty) {
        Ok(())
    } else {
        Err(E::BadSite(at))
    }
}
fn add_marker(
    frame: &mut ScopedLoanMachineFrame,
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
/// Count marker + conservative two watcher edges per storage primitive.
fn local_cost(
    graph: &PreparedScopedLoanByteGraph<'_>,
    frame: &mut impl LoanLocalGeometry,
    op: &Op,
    at: ScopedLoanMachineSite,
) -> Result<usize> {
    let calls = match op {
        Op::Copy { dest, value } => {
            if copy_shape(frame, *dest, at)? != operand(graph, frame, value, at)? {
                return Err(E::BadSite(at));
            }
            0
        }
        Op::Project {
            source,
            dest,
            start,
            end,
            ..
        } => {
            let source = copy_shape(frame, *source, at)?;
            let target = copy_shape(frame, *dest, at)?;
            if *end > width(graph, source, at)? as usize
                || end.checked_sub(*start) != Some(width(graph, target, at)? as usize)
            {
                return Err(E::BadSite(at));
            }
            0
        }
        Op::Empty { owner } | Op::Drop { owner } => {
            owned(frame, *owner, false, at)?;
            1
        }
        Op::Move { source, dest } => {
            if source == dest
                || owned(frame, *source, false, at)? != owned(frame, *dest, false, at)?
            {
                return Err(E::BadSite(at));
            }
            0
        }
        Op::Len { owner, dest } => {
            access(frame, *owner, false, at)?;
            scalar(graph, copy_shape(frame, *dest, at)?, Ty::U64, at)?;
            1
        }
        Op::Reserve {
            owner,
            target,
            success,
        } => {
            let stride = width(graph, access(frame, *owner, true, at)?, at)?;
            scalar(graph, copy_shape(frame, *success, at)?, Ty::Bool, at)?;
            let n = literal(graph, target, at)?
                .checked_mul(stride)
                .filter(|n| *n <= CAP)
                .ok_or(E::BadSite(at))?;
            frame.reserve(at, n);
            if n == 0 { 1 } else { 2 }
        }
        Op::Push {
            owner,
            value,
            success,
        } => {
            let shape = access(frame, *owner, true, at)?;
            if shape != operand(graph, frame, value, at)? {
                return Err(E::BadSite(at));
            }
            scalar(graph, copy_shape(frame, *success, at)?, Ty::Bool, at)?;
            2 + width(graph, shape, at)? as usize
        }
        Op::At { owner, index, dest } => {
            let shape = access(frame, *owner, false, at)?;
            if copy_shape(frame, *dest, at)? != shape {
                return Err(E::BadSite(at));
            }
            let stride = width(graph, shape, at)?;
            let start = literal(graph, index, at)?
                .checked_mul(stride)
                .ok_or(E::BadSite(at))?;
            let end = start
                .checked_add(stride)
                .filter(|n| *n <= CAP)
                .ok_or(E::BadSite(at))?;
            frame.read(at, start..end);
            1 + stride as usize
        }
    };
    Ok(1 + 2 * calls)
}
fn call_meta(
    frames: &[ScopedLoanMachineFrame],
    caller: usize,
    callee: usize,
    args: &[ScopedByteCallArg],
    dest: CallDest,
    at: ScopedLoanMachineSite,
) -> Result<ScopedLoanMachineCall> {
    let target = frames.get(callee).ok_or(E::BadSite(at))?;
    let ScopedLoanMachineAbi::LoanUnit { mode, shape, param } = target.abi else {
        return Err(E::BadSite(at));
    };
    let lender = match (mode, args, dest) {
        (LoanMode::Shared, [ScopedByteCallArg::Share(local)], CallDest::Unit)
        | (LoanMode::Exclusive, [ScopedByteCallArg::Mut(local)], CallDest::Unit) => *local,
        _ => return Err(E::BadSite(at)),
    };
    let frame = &frames[caller];
    if owned(frame, lender, mode == LoanMode::Exclusive, at)? != usize::from(shape) {
        return Err(E::BadSite(at));
    }
    let holder = &target.slots[usize::from(param)];
    if holder.role
        != (ScopedLoanMachineRole::Holder {
            shape: usize::from(shape),
            mode,
        })
    {
        return Err(E::BadSite(at));
    }
    Ok(ScopedLoanMachineCall {
        site: at,
        callee: narrow(callee)?,
        lender: narrow(lender)?,
        holder: param,
        mode,
        shape,
        lender_offset: frame.slots[lender].offset,
        holder_offset: holder.offset,
    })
}
fn catalog(
    graph: &PreparedScopedLoanByteGraph<'_>,
    frames: &mut [ScopedLoanMachineFrame],
) -> Result<()> {
    use ScopedLoanMachinePhase as P;
    let mut next = 0;
    for id in 0..frames.len() {
        let body = &graph.frames()[id];
        let enter = site(id, body.entry, None)?;
        if matches!(frames[id].abi, ScopedLoanMachineAbi::LoanUnit { .. }) {
            // Physical static site is the callee entry. The actual logical
            // LoanStart is associated with the dynamically matched caller.
            add_marker(&mut frames[id], enter, P::LoanStart, &mut next)?;
        }
        add_marker(&mut frames[id], enter, P::Enter, &mut next)?;
        for (block, b) in body.blocks.iter().enumerate() {
            let mut cost = 2usize;
            for (op, instruction) in b.instructions.iter().enumerate() {
                let at = site(id, block, Some(op))?;
                let added = match instruction {
                    ComposedByteInstruction::Local(op) => {
                        add_marker(&mut frames[id], at, P::Local, &mut next)?;
                        local_cost(graph, &mut frames[id], op, at)?
                    }
                    ComposedByteInstruction::ScopedCall { callee, args, dest } => {
                        let call = call_meta(frames, id, *callee, args, *dest, at)?;
                        frames[id].calls.insert(at, call);
                        for phase in [P::Call, P::LoanEnd, P::Resume] {
                            add_marker(&mut frames[id], at, phase, &mut next)?;
                        }
                        // Local call markers plus transfer/return watcher
                        // edges; child entry/return/LoanStart counted below.
                        6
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
                    if frames[id].abi == ScopedLoanMachineAbi::EntryU8 =>
                {
                    scalar(graph, operand(graph, &frames[id], value, at)?, Ty::U8, at)?;
                    frames[id].returns.insert(at);
                    add_marker(&mut frames[id], at, P::Return, &mut next)?;
                }
                ComposedByteExit::ReturnUnit
                    if matches!(frames[id].abi, ScopedLoanMachineAbi::LoanUnit { .. }) =>
                {
                    frames[id].returns.insert(at);
                    add_marker(&mut frames[id], at, P::Return, &mut next)?;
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
fn successors(exit: &ComposedByteExit) -> [Option<BlockId>; 2] {
    match exit {
        ComposedByteExit::Goto(n) => [Some(*n), None],
        ComposedByteExit::Branch {
            then_block,
            else_block,
            ..
        } => [Some(*then_block), Some(*else_block)],
        _ => [None, None],
    }
}
/// All stored blocks, including dead sites, must be acyclic. Separately
/// reproduce the reachable topological schedule from the exact graph.
fn order(graph: &PreparedScopedLoanByteGraph<'_>, id: usize) -> Result<Vec<BlockId>> {
    let f = &graph.frames()[id];
    let mut incoming = vec![0usize; f.blocks.len()];
    let mut reachable = vec![false; f.blocks.len()];
    *reachable.get_mut(f.entry).ok_or(E::Bounds)? = true;
    for b in &f.blocks {
        for next in successors(&b.exit).into_iter().flatten() {
            let count = incoming.get_mut(next).ok_or(E::Bounds)?;
            *count = count.checked_add(1).ok_or(E::Bounds)?;
        }
    }
    let mut ready = incoming
        .iter()
        .enumerate()
        .filter_map(|(id, &n)| (n == 0).then_some(id))
        .collect::<BTreeSet<_>>();
    let mut all = Vec::new();
    let mut live = Vec::new();
    while let Some(block) = ready.pop_first() {
        all.push(block);
        if reachable[block] {
            live.push(block);
        }
        for next in successors(&f.blocks[block].exit).into_iter().flatten() {
            if reachable[block] {
                reachable[next] = true;
            }
            incoming[next] = incoming[next].checked_sub(1).ok_or(E::Bounds)?;
            if incoming[next] == 0 {
                ready.insert(next);
            }
        }
    }
    if all.len() != f.blocks.len() || live != f.schedule {
        return Err(E::Bounds);
    }
    Ok(all)
}
#[derive(Clone, Copy, Default)]
struct Bound {
    events: usize,
    depth: usize,
    activations: usize,
}
fn bounded(b: Bound) -> Result<Bound> {
    if b.events > EVENTS || b.depth > ir::MAX_CALL_DEPTH || b.activations > EVENTS {
        return Err(E::Bounds);
    }
    Ok(b)
}
fn expand(
    graph: &PreparedScopedLoanByteGraph<'_>,
    frames: &[ScopedLoanMachineFrame],
    id: usize,
    memo: &mut [Option<Bound>],
    active: &mut BTreeSet<usize>,
) -> Result<Bound> {
    if let Some(b) = memo[id] {
        return Ok(b);
    }
    if !active.insert(id) || active.len() > ir::MAX_CALL_DEPTH {
        return Err(E::Bounds);
    }
    let f = &graph.frames()[id];
    let mut block_bounds = vec![Bound::default(); f.blocks.len()];
    let mut bound = Bound::default();
    for block in order(graph, id)?.into_iter().rev() {
        let mut b = Bound {
            events: frames[id].costs[block],
            depth: 1,
            activations: 0,
        };
        for (op, _) in f.blocks[block].instructions.iter().enumerate() {
            if let Some(c) = frames[id].call(site(id, block, Some(op))?) {
                let child = expand(graph, frames, usize::from(c.callee), memo, active)?;
                b.events = b.events.checked_add(child.events).ok_or(E::Bounds)?;
                b.activations = b
                    .activations
                    .checked_add(child.activations)
                    .ok_or(E::Bounds)?;
                b.depth = b.depth.max(child.depth.checked_add(1).ok_or(E::Bounds)?);
            }
        }
        let mut suffix = Bound::default();
        for next in successors(&f.blocks[block].exit).into_iter().flatten() {
            let n = block_bounds[next];
            suffix.events = suffix.events.max(n.events);
            suffix.activations = suffix.activations.max(n.activations);
            suffix.depth = suffix.depth.max(n.depth);
        }
        b.events = b.events.checked_add(suffix.events).ok_or(E::Bounds)?;
        b.activations = b
            .activations
            .checked_add(suffix.activations)
            .ok_or(E::Bounds)?;
        b.depth = b.depth.max(suffix.depth);
        block_bounds[block] = bounded(b)?;
        bound.events = bound.events.max(b.events);
        bound.activations = bound.activations.max(b.activations);
        bound.depth = bound.depth.max(b.depth);
    }
    bound.events = bound.events.checked_add(4).ok_or(E::Bounds)?;
    bound.activations = bound.activations.checked_add(1).ok_or(E::Bounds)?;
    let bound = bounded(bound)?;
    active.remove(&id);
    memo[id] = Some(bound);
    Ok(bound)
}

#[derive(Clone, Debug)]
struct ActiveCall {
    meta: ScopedLoanMachineCall,
    site: SequenceModuleSite,
    binding: LoanBinding,
    before: TypedByteOwnerSnapshot,
    arguments: Vec<ScopedByteArgument>,
}
#[derive(Debug)]
struct Active {
    function: usize,
    activation: usize,
    call: Option<ActiveCall>,
}
enum Pending {
    Start(ActiveCall),
    Enter(ActiveCall),
    End(ActiveCall, TypedByteOwnerSnapshot),
    Resume(ActiveCall),
}
fn find_owner(live: &[ComposedByteOwner], place: LoanPlace) -> Option<&TypedByteOwnerSnapshot> {
    live.iter()
        .find(|p| {
            (p.function, p.activation, p.owner.local)
                == (place.function, place.activation, place.local)
        })
        .map(|p| &p.owner)
}
fn same_packet(
    before: &TypedByteOwnerSnapshot,
    after: &TypedByteOwnerSnapshot,
    mode: LoanMode,
) -> bool {
    before.identity == after.identity
        && before.owner_type() == after.owner_type()
        && match mode {
            LoanMode::Shared => {
                before.byte_capacity == after.byte_capacity
                    && before.initialized == after.initialized
            }
            LoanMode::Exclusive => {
                before.byte_capacity <= after.byte_capacity
                    && after.initialized.starts_with(&before.initialized)
            }
        }
}
fn relocated(
    before: &[ComposedByteOwner],
    after: &[ComposedByteOwner],
    from: LoanPlace,
    to: LoanPlace,
) -> bool {
    let mut expected = before.to_vec();
    let Some(row) = expected.iter_mut().find(|o| {
        (o.function, o.activation, o.owner.local) == (from.function, from.activation, from.local)
    }) else {
        return false;
    };
    if find_owner(before, to).is_some() {
        return false;
    }
    row.function = to.function;
    row.activation = to.activation;
    row.owner.local = to.local;
    expected.sort_by_key(|r| (r.activation, r.function, r.owner.local));
    expected == after
}
fn validate_live(
    plan: &PreparedScopedLoanMachineLayout<'_>,
    frames: &[Active],
    live: &[ComposedByteOwner],
) -> bool {
    if live.len() > ir::MAX_LIVE_OWNERS {
        return false;
    }
    let mut ids = BTreeSet::new();
    let mut places = BTreeSet::new();
    for row in live {
        let Some(active) = frames
            .iter()
            .find(|f| f.function == row.function && f.activation == row.activation)
        else {
            return false;
        };
        let Some(slot) = plan.frames[active.function].slots.get(row.owner.local) else {
            return false;
        };
        let shape = match slot.role {
            ScopedLoanMachineRole::Owner { shape, .. } => shape,
            ScopedLoanMachineRole::Holder { shape, mode } => {
                let Some(call) = &active.call else {
                    return false;
                };
                if call.binding.mode != mode
                    || call.binding.holder.local != row.owner.local
                    || call.binding.identity != row.owner.identity
                    || !same_packet(&call.before, &row.owner, mode)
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
        f.call.as_ref().is_none_or(|call| {
            find_owner(live, call.binding.lender).is_none()
                && find_owner(live, call.binding.holder)
                    .is_some_and(|o| same_packet(&call.before, o, call.binding.mode))
        })
    })
}
fn local_matches(
    meta: &impl LoanLocalGeometry,
    at: ScopedLoanMachineSite,
    op: &Op,
    event: &ByteSequenceEvent,
) -> bool {
    use ByteSequenceEvent as V;
    match (op, event) {
        (Op::Copy { dest, .. }, V::Copy { dest: d, .. }) => dest == d,
        (
            Op::Project {
                source,
                field,
                dest,
                ..
            },
            V::Project {
                source: s,
                field: f,
                dest: d,
                ..
            },
        ) => source == s && field == f && dest == d,
        (Op::Empty { owner }, V::Empty { owner: o }) => owner == o,
        (Op::Reserve { owner, .. }, V::Reserve { owner: o, .. }) => {
            owner == o && meta.has_reserve(at)
        }
        (Op::Push { owner, .. }, V::Push { owner: o, .. }) => owner == o,
        (
            Op::At { owner, dest, .. },
            V::At {
                owner: o, dest: d, ..
            },
        ) => owner == o && dest == d && meta.has_read(at),
        (
            Op::Len { owner, dest },
            V::Len {
                owner: o, dest: d, ..
            },
        ) => owner == o && dest == d,
        (
            Op::Move { source, dest },
            V::Move {
                source: s, dest: d, ..
            },
        ) => source == s && dest == d,
        (Op::Drop { owner }, V::Drop { retired }) => *owner == retired.local,
        _ => false,
    }
}
fn active_site(frames: &[Active], step: &ComposedByteStep) -> bool {
    frames
        .last()
        .is_some_and(|a| (a.function, a.activation) == (step.site.function, step.site.activation))
}
fn marker(
    plan: &PreparedScopedLoanMachineLayout<'_>,
    at: ScopedLoanMachineSite,
    phase: ScopedLoanMachinePhase,
) -> bool {
    plan.frames
        .get(usize::from(at.function))
        .is_some_and(|f| f.marker(at, phase).is_some())
}
/// Verify the exact ordered model phase history on each complete growth
/// schedule, independent of any emitted machine. The byte evaluator has
/// already established actual ordinary value/proof correspondence; this
/// checks the stronger prospective frame/loan marker obligations.
fn history(
    plan: &PreparedScopedLoanMachineLayout<'_>,
    report: &ComposedByteReport,
    status: u8,
) -> Result<()> {
    use ComposedByteEvent as V;
    use ScopedLoanMachinePhase as P;
    let bad = E::Bounds;
    let mut frames = Vec::<Active>::new();
    let mut pending = None;
    let mut next = 1usize;
    let mut prior = Vec::new();
    let mut finished = false;
    if report.steps.len() > plan.event_bound {
        return Err(bad);
    }
    for (index, step) in report.steps.iter().enumerate() {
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
            ) if index == 0 => {
                if step.site.function != plan.graph.entry()
                    || step.site.activation != 0
                    || !arguments.is_empty()
                    || !step.live.is_empty()
                    || at
                        != site(
                            plan.graph.entry(),
                            plan.graph.frames()[plan.graph.entry()].entry,
                            None,
                        )?
                    || !marker(plan, at, P::Enter)
                {
                    return Err(bad);
                }
                frames.push(Active {
                    function: step.site.function,
                    activation: 0,
                    call: None,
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
                    || !marker(plan, at, P::Call)
                {
                    return Err(bad);
                }
                let call = *plan.frames[step.site.function]
                    .call(at)
                    .ok_or(bad.clone())?;
                if usize::from(call.callee) != *callee {
                    return Err(bad);
                }
                let lender = LoanPlace {
                    function: step.site.function,
                    activation: step.site.activation,
                    local: usize::from(call.lender),
                };
                let holder = LoanPlace {
                    function: *callee,
                    activation: *callee_activation,
                    local: usize::from(call.holder),
                };
                let before = find_owner(&prior, lender).ok_or(bad.clone())?;
                let supplied = match (call.mode, arguments.as_slice()) {
                    (LoanMode::Shared, [ScopedByteArgument::Share(s)])
                    | (LoanMode::Exclusive, [ScopedByteArgument::Mut(s)]) => s,
                    _ => return Err(bad),
                };
                if supplied != before
                    || before.shape != usize::from(call.shape)
                    || before.flavor != OwnerFlavor::Vector
                {
                    return Err(bad);
                }
                next = next.checked_add(1).ok_or(E::Bounds)?;
                pending = Some(Pending::Start(ActiveCall {
                    meta: call,
                    site: step.site,
                    binding: LoanBinding {
                        lender,
                        holder,
                        mode: call.mode,
                        shape: before.shape,
                        identity: before.identity,
                    },
                    before: before.clone(),
                    arguments: arguments.clone(),
                }));
            }
            (V::LoanStart { binding, before }, Some(Pending::Start(call))) => {
                let h = call.binding.holder;
                let physical = site(h.function, plan.graph.frames()[h.function].entry, None)?;
                if step.site != call.site
                    || *binding != call.binding
                    || before != &call.before
                    || !marker(plan, physical, P::LoanStart)
                    || !relocated(&prior, &step.live, binding.lender, binding.holder)
                {
                    return Err(bad);
                }
                frames.push(Active {
                    function: h.function,
                    activation: h.activation,
                    call: Some(call.clone()),
                });
                pending = Some(Pending::Enter(call));
            }
            (
                V::ScopedEnter {
                    caller: Some(caller),
                    arguments,
                },
                Some(Pending::Enter(call)),
            ) => {
                if !active_site(&frames, step)
                    || *caller != call.site
                    || *arguments != call.arguments
                    || step.live != prior
                    || at
                        != site(
                            call.binding.holder.function,
                            plan.graph.frames()[call.binding.holder.function].entry,
                            None,
                        )?
                    || !marker(plan, at, P::Enter)
                {
                    return Err(bad);
                }
            }
            (V::Operation(event), None) => {
                if !active_site(&frames, step) || !marker(plan, at, P::Local) {
                    return Err(bad);
                }
                let body = plan
                    .graph
                    .frames()
                    .get(step.site.function)
                    .and_then(|f| f.blocks.get(step.site.site.block))
                    .ok_or(bad.clone())?;
                let Some(ComposedByteInstruction::Local(op)) =
                    step.site.site.op.and_then(|i| body.instructions.get(i))
                else {
                    return Err(bad);
                };
                if !local_matches(&plan.frames[step.site.function], at, op, event) {
                    return Err(bad);
                }
                // Suspended frames and their complete byte maps cannot be
                // touched, including an independently lent ancestor holder.
                if !prior
                    .iter()
                    .filter(|o| o.activation != step.site.activation)
                    .eq(step
                        .live
                        .iter()
                        .filter(|o| o.activation != step.site.activation))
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
                let call = top.call.as_ref().ok_or(bad.clone())?;
                if !active_site(&frames, step)
                    || *caller != call.site
                    || *arguments != call.arguments
                    || prior != step.live
                    || plan.frames[top.function].return_holder(at) != Some(call.meta.holder)
                    || !marker(plan, at, P::Return)
                {
                    return Err(bad);
                }
                let holder = find_owner(&step.live, call.binding.holder).ok_or(bad.clone())?;
                if step
                    .live
                    .iter()
                    .filter(|o| o.activation == top.activation)
                    .count()
                    != 1
                    || !same_packet(&call.before, holder, call.binding.mode)
                {
                    return Err(bad);
                }
                pending = Some(Pending::End(call.clone(), holder.clone()));
            }
            (V::LoanEnd { binding, after }, Some(Pending::End(call, holder))) => {
                let caller = call.binding.lender;
                let mut expected = holder;
                expected.local = caller.local;
                if step.site != call.site
                    || *binding != call.binding
                    || *after != expected
                    || !marker(plan, at, P::LoanEnd)
                    || !relocated(&prior, &step.live, binding.holder, caller)
                {
                    return Err(bad);
                }
                let retired = frames.pop().ok_or(bad.clone())?;
                if retired.activation != binding.holder.activation
                    || retired.function != binding.holder.function
                    || !active_site(&frames, step)
                {
                    return Err(bad);
                }
                pending = Some(Pending::Resume(call));
            }
            (
                V::ScopedResume {
                    callee_activation,
                    dest: CallDest::Unit,
                    value: ComposedByteReturn::Unit,
                },
                Some(Pending::Resume(call)),
            ) => {
                if !active_site(&frames, step)
                    || step.site != call.site
                    || *callee_activation != call.binding.holder.activation
                    || step.live != prior
                    || !marker(plan, at, P::Resume)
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
                if !active_site(&frames, step)
                    || frames.len() != 1
                    || !arguments.is_empty()
                    || !step.live.is_empty()
                    || !prior.is_empty()
                    || plan.graph.layout(v.shape).is_none_or(|l| l.ty() != &Ty::U8)
                    || v.bytes != [status]
                    || !marker(plan, at, P::Return)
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
            || !validate_live(plan, &frames, &step.live)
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

pub fn prepare_scoped_loan_machine_layout<'a>(
    graph: &'a PreparedScopedLoanByteGraph<'a>,
) -> Result<PreparedScopedLoanMachineLayout<'a>> {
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
        .map(|id| roles(graph, id, abi(graph, id)?))
        .collect::<Result<Vec<_>>>()?;
    let explicit_stack_bound = frames.iter().try_fold(0u32, |n, f| {
        n.checked_add(f.explicit_frame_bytes()).ok_or(E::Bounds)
    })?;
    if explicit_stack_bound > STACK {
        return Err(E::Bounds);
    }
    catalog(graph, &mut frames)?;
    let mut memo = vec![None; frames.len()];
    for id in 0..frames.len() {
        expand(graph, &frames, id, &mut memo, &mut BTreeSet::new())?;
    }
    let bound = memo[graph.entry()].ok_or(E::Bounds)?;
    let plan = PreparedScopedLoanMachineLayout {
        graph,
        frames,
        explicit_stack_bound,
        event_bound: bound.events,
        max_depth: bound.depth,
        max_activations: bound.activations,
    };
    let k = graph.max_growth_responses();
    let mut actual_call = false;
    for mask in 0..(1usize << k) {
        let replies = (0..k)
            .map(|i| {
                if mask & (1 << i) == 0 {
                    R::Denied
                } else {
                    R::Available
                }
            })
            .collect::<Vec<_>>();
        let report = evaluate_scoped_loan_byte_graph(graph, &replies);
        let ComposedByteCompletion::Returned(status) = report.completion else {
            return Err(E::BadHistory(mask));
        };
        if report
            .responses_consumed
            .checked_add(report.unused_responses)
            != Some(k)
            || history(&plan, &report, status).is_err()
        {
            return Err(E::BadHistory(mask));
        }
        actual_call |= report
            .steps
            .iter()
            .any(|s| matches!(s.event, ComposedByteEvent::LoanStart { .. }));
    }
    if !actual_call {
        return Err(E::Bounds);
    }
    Ok(plan)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{prepare_scoped_loan_byte_graph, verify_sequence_module};

    // Exact first ABI: one owner loan at a time, actual source Unit returns.
    // Includes a nested *distinct locally owned* loan while ancestor holder
    // and root peer are suspended. No forwarded formals or result tokens.
    const SOURCE: &str = r#"
#[verified] fn fill(v:&mut Vec<i16>) effects [Alloc] ensures{true}
{
 let ready:bool=vec_try_reserve(v,2);
 if ready {let appended:bool=vec_try_push(v,-32768);} else {}
 return;
}
#[verified] fn inspect(v:&Vec<i16>) effects [Alloc] ensures{true}
{
 let first:i16=vec_at(v,0);
 let mut temporary:Vec<i16>=vec_empty::<i16>();
 fill(&mut temporary);
 let n:u64=vec_len(&temporary);
 vec_drop(temporary);return;
}
#[verified] fn main()->u8 effects [Alloc] ensures{result==17 || result==42}
{
 let mut values:Vec<i16>=vec_empty::<i16>();
 let peer:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut values,1);
 if ready{} else {vec_drop(peer);vec_drop(values);return 17;}
 let added:bool=vec_try_push(&mut values,32767);
 inspect(&values);
 fill(&mut values);
 let n:u64=vec_len(&values);
 vec_drop(values);vec_drop(peer);return 42;
}
"#;
    fn proof(source: &str) -> crate::VerifiedSequenceModule {
        let module = ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
        verify_sequence_module(&module).unwrap()
    }
    #[test]
    fn exact_single_loan_relative_frames_sites_and_unit_abi_all_histories() {
        let proof = proof(SOURCE);
        let graph = prepare_scoped_loan_byte_graph(&proof).unwrap();
        let plan = prepare_scoped_loan_machine_layout(&graph).unwrap();
        assert!(std::ptr::eq(plan.graph(), &graph));
        assert_eq!(plan.capacity_limit(), 64);
        assert_eq!(plan.max_growth_responses(), 3);
        assert_eq!(plan.max_depth(), 3);
        assert_eq!(plan.max_activations(), 4);
        assert_eq!(plan.frames().len(), 3);
        let mut words = BTreeSet::new();
        let mut calls = 0;
        for frame in plan.frames() {
            let id = usize::from(frame.function());
            let source = &proof.module().functions[id];
            let mut end = 0;
            assert_eq!(frame.slots().len(), source.locals.len());
            for (slot, decl) in frame.slots().iter().zip(&source.locals) {
                let expected = match decl.kind {
                    LocalKind::Value(shape) => ScopedLoanMachineRole::Copy {
                        shape,
                        mutable: decl.mutable,
                    },
                    LocalKind::Owner(owner) => ScopedLoanMachineRole::Owner {
                        shape: owner.shape,
                        mutable: decl.mutable,
                    },
                    LocalKind::Shared(shape) => ScopedLoanMachineRole::Holder {
                        shape,
                        mode: LoanMode::Shared,
                    },
                    LocalKind::Exclusive(shape) => ScopedLoanMachineRole::Holder {
                        shape,
                        mode: LoanMode::Exclusive,
                    },
                };
                assert_eq!(slot.role(), expected);
                assert_eq!(slot.offset(), end);
                assert_eq!(slot.offset() % 8, 0);
                assert_eq!(slot.reserved_width(), slot.width().div_ceil(8) * 8);
                end += slot.reserved_width();
            }
            assert_eq!(frame.marker_offset(), end);
            assert_eq!(frame.explicit_frame_bytes(), end + 8);
            for marker in frame.markers() {
                assert!(marker.value != 0 && words.insert(marker.value));
                assert_eq!(marker.site.function, frame.function());
                assert_eq!(frame.marker(marker.site, marker.phase), Some(marker));
            }
            let enter = site(id, graph.frames()[id].entry, None).unwrap();
            assert!(frame.marker(enter, ScopedLoanMachinePhase::Enter).is_some());
            if let ScopedLoanMachineAbi::LoanUnit { mode, shape, param } = frame.abi() {
                assert_eq!(source.params, [usize::from(param)]);
                assert_eq!(source.result, FunctionResult::Unit);
                assert_eq!(
                    frame.slots()[usize::from(param)].role(),
                    ScopedLoanMachineRole::Holder {
                        shape: usize::from(shape),
                        mode
                    }
                );
                assert!(
                    frame
                        .marker(enter, ScopedLoanMachinePhase::LoanStart)
                        .is_some()
                );
                for at in frame.returns() {
                    assert_eq!(frame.return_holder(*at), Some(param));
                }
            } else {
                assert_eq!(id, graph.entry());
                assert!(
                    frame
                        .marker(enter, ScopedLoanMachinePhase::LoanStart)
                        .is_none()
                );
            }
            for call in frame.calls() {
                calls += 1;
                let target = &plan.frames()[usize::from(call.callee)];
                assert_eq!(
                    target.abi(),
                    ScopedLoanMachineAbi::LoanUnit {
                        mode: call.mode,
                        shape: call.shape,
                        param: call.holder
                    }
                );
                assert_eq!(
                    frame.slots()[usize::from(call.lender)].offset(),
                    call.lender_offset
                );
                assert_eq!(
                    target.slots()[usize::from(call.holder)].offset(),
                    call.holder_offset
                );
                for phase in [
                    ScopedLoanMachinePhase::Call,
                    ScopedLoanMachinePhase::LoanEnd,
                    ScopedLoanMachinePhase::Resume,
                ] {
                    assert!(frame.marker(call.site, phase).is_some());
                }
            }
        }
        assert_eq!(calls, 3);
        assert_eq!(
            plan.explicit_stack_bound(),
            plan.frames()
                .iter()
                .map(ScopedLoanMachineFrame::explicit_frame_bytes)
                .sum::<u32>()
        );
        assert!(plan.explicit_stack_bound() <= 4096 && plan.event_bound() <= 4096);
        for mask in 0..8 {
            let reply = std::array::from_fn::<_, 3, _>(|i| {
                if mask & (1 << i) == 0 {
                    R::Denied
                } else {
                    R::Available
                }
            });
            let report = evaluate_scoped_loan_byte_graph(&graph, &reply);
            let status = if reply[0] == R::Denied { 17 } else { 42 };
            assert_eq!(report.completion, ComposedByteCompletion::Returned(status));
            assert_eq!(
                report.responses_consumed,
                if reply[0] == R::Denied { 1 } else { 3 }
            );
            history(&plan, &report, status).unwrap();
        }
    }

    #[test]
    fn byte_proved_broader_call_abis_and_dormant_declarations_are_denied() {
        let copy_result = SOURCE
            .replace(
                "fn inspect(v:&Vec<i16>) effects [Alloc] ensures{true}",
                "fn inspect(v:&Vec<i16>)->u64 effects [Alloc] ensures{result==0}",
            )
            .replace(
                "vec_drop(temporary);return;",
                "vec_drop(temporary);return 0;",
            )
            .replace("inspect(&values);", "let observed:u64=inspect(&values);");
        let copy_arg = SOURCE
            .replace(
                "fn fill(v:&mut Vec<i16>)",
                "fn fill(v:&mut Vec<i16>, item:i16)",
            )
            .replace("fill(&mut temporary);", "fill(&mut temporary,-32768);")
            .replace("fill(&mut values);", "fill(&mut values,-32768);");
        let dormant = format!(
            "{SOURCE}\n#[verified] fn unused(v:&Vec<i16>)->u64 effects [Alloc] ensures{{result==0}} {{return 0;}}"
        );
        let mixed = r#"#[verified] fn both(a:&Vec<u8>,b:&mut Vec<u8>) effects [Alloc] ensures{true}
        {let n:u64=vec_len(a);let m:u64=vec_len(b);return;}
        #[verified] fn main()->u8 effects [Alloc] ensures{result==42}
        {let a:Vec<u8>=vec_empty::<u8>();let mut b:Vec<u8>=vec_empty::<u8>();both(&a,&mut b);vec_drop(a);vec_drop(b);return 42;}"#;
        for source in [
            copy_result.as_str(),
            copy_arg.as_str(),
            dormant.as_str(),
            mixed,
        ] {
            let proof = proof(source);
            let graph = prepare_scoped_loan_byte_graph(&proof).unwrap();
            assert!(prepare_scoped_loan_machine_layout(&graph).is_err());
        }
    }

    #[test]
    fn dynamic_phase_and_same_identity_tamper_are_rejected() {
        let proof = proof(SOURCE);
        let graph = prepare_scoped_loan_byte_graph(&proof).unwrap();
        let plan = prepare_scoped_loan_machine_layout(&graph).unwrap();
        let mut report = evaluate_scoped_loan_byte_graph(&graph, &[R::Available; 3]);
        assert!(history(&plan, &report, 42).is_ok());
        let index = report
            .steps
            .iter()
            .position(|s| matches!(s.event, ComposedByteEvent::LoanStart { .. }))
            .unwrap();
        let (function, activation, local) = match &report.steps[index].event {
            ComposedByteEvent::LoanStart { binding, .. } => (
                binding.holder.function,
                binding.holder.activation,
                binding.holder.local,
            ),
            _ => unreachable!(),
        };
        let row = report.steps[index]
            .live
            .iter_mut()
            .find(|r| (r.function, r.activation, r.owner.local) == (function, activation, local))
            .unwrap();
        row.owner.identity += 100;
        assert!(history(&plan, &report, 42).is_err());
        let mut report = evaluate_scoped_loan_byte_graph(&graph, &[R::Available; 3]);
        report.steps.remove(index);
        assert!(history(&plan, &report, 42).is_err());
        let mut plan = plan;
        let f = &mut plan.frames[function];
        let site = site(function, graph.frames()[function].entry, None).unwrap();
        f.markers.remove(&(site, ScopedLoanMachinePhase::LoanStart));
        let report = evaluate_scoped_loan_byte_graph(&graph, &[R::Available; 3]);
        assert!(history(&plan, &report, 42).is_err());
    }
}

#[cfg(test)]
mod zero_tests {
    use super::*;
    #[test]
    fn zero_growth_shared_empty_owner_still_has_actual_loan_phase() {
        let source = r#"
#[verified] fn observe(v:&Vec<u8>) effects [Alloc] ensures{true} {let n:u64=vec_len(v);return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==83}
{let values:Vec<u8>=vec_empty::<u8>();observe(&values);vec_drop(values);return 83;}
"#;
        let module = ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
        let proof = crate::verify_sequence_module(&module).unwrap();
        let graph = crate::prepare_scoped_loan_byte_graph(&proof).unwrap();
        let plan = prepare_scoped_loan_machine_layout(&graph).unwrap();
        assert_eq!(plan.max_growth_responses(), 0);
        let report = evaluate_scoped_loan_byte_graph(&graph, &[]);
        assert_eq!(report.completion, ComposedByteCompletion::Returned(83));
        history(&plan, &report, 83).unwrap();
        assert!(report.steps.iter().any(|s|matches!(&s.event,ComposedByteEvent::LoanStart{binding,before}
            if binding.mode==LoanMode::Shared && before.byte_capacity==0 && before.initialized.is_empty())));
    }
}
