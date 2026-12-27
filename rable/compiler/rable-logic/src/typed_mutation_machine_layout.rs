//! Evidence-only machine preparation for the isolated typed Pop and Replace
//! models. The exact immutable verified graph owns all roles and sites. This
//! catalog describes prospective compiler/decoder obligations, not native
//! code, actual frame geometry, physical allocation, or executable admission.
use crate::{
    ByteMutationBlock, ByteMutationEvent, ByteMutationExit, ByteMutationReport,
    ByteSequenceCompletion, ByteSequenceEvent, ByteSequenceExit, ByteSequenceInstruction as Op,
    ByteSequenceOperand, NativeSequenceLayout, PackedSequenceCopy, PreparedByteMixedGraph,
    PreparedBytePopGraph, PreparedByteReplaceGraph, SequenceByteSnapshot, SequenceSite,
    TypedMachineRole, TypedMachineSlot, VerifiedSequenceModule, evaluate_byte_mixed_graph,
    evaluate_byte_pop_graph, evaluate_byte_replace_graph,
};
use rable_mir::owned_sequence::{self as ir, LocalKind, ShapeId};
use rable_mir::{BlockId, Ty};
use rable_semantics::resource_reference::ReserveResponse as R;
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

const MAX_BYTES: u64 = 64;
const MAX_FRAME: u32 = 256 * 8;
const MAX_TAGS: usize = 4096 - 2;
const MAX_GROWTH: usize = 3;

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
pub enum TypedMutationMachineSite {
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
pub struct TypedMutationMarker {
    pub site: TypedMutationMachineSite,
    pub outcome: TypedMutationMarkerOutcome,
    /// A unique nonzero static word. Actual fresh stores and machine ranges
    /// must still be independently captured and checked by a future consumer.
    pub value: u16,
}
/// Semantic operation categories only. No symbol, address, ABI authority,
/// callable runtime, or new public import table is exposed here.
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
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TypedMutationCallGuard {
    Always,
    GrowNeeded,
    PushFits,
    Some,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TypedMutationCallSite {
    pub site: TypedMutationMachineSite,
    pub owner: u16,
    pub primitive: TypedMutationPrimitive,
    pub ordinal: u16,
    pub lane: Option<u16>,
    pub guard: TypedMutationCallGuard,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TypedMutationExitOperation {
    Pop,
    /// None means the literal is outside every possible initialized length
    /// under the 64-byte machine profile. No multiplication or Some-only
    /// call/marker is generated for such a literal (including u64::MAX).
    Replace {
        index: u64,
        range: Option<(u64, u64)>,
    },
}
impl TypedMutationExitOperation {
    pub fn kind(self) -> TypedMutationExitKind {
        match self {
            Self::Pop => TypedMutationExitKind::Pop,
            Self::Replace { .. } => TypedMutationExitKind::Replace,
        }
    }
    pub fn some_possible(self) -> bool {
        !matches!(self, Self::Replace { range: None, .. })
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
    pub fn site(self) -> TypedMutationMachineSite {
        TypedMutationMachineSite::Exit {
            block: self.block,
            kind: self.operation.kind(),
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TypedMutationLayoutError {
    Bounds,
    UnsupportedShape(ShapeId),
    UnsupportedLoan,
    UnsupportedText,
    BadSite(SequenceSite),
    InvalidSchedule,
    InvalidHistory(u8),
}
use TypedMutationLayoutError as E;
type Result<T> = std::result::Result<T, E>;

#[derive(Clone, Copy, Debug)]
enum Graph<'a> {
    Pop(&'a PreparedBytePopGraph<'a>),
    Replace(&'a PreparedByteReplaceGraph<'a>),
    Mixed(&'a PreparedByteMixedGraph<'a>),
}
impl<'a> Graph<'a> {
    fn profile(self) -> TypedMutationProfile {
        match self {
            Self::Pop(_) => TypedMutationProfile::Pop,
            Self::Replace(_) => TypedMutationProfile::Replace,
            Self::Mixed(_) => TypedMutationProfile::Mixed,
        }
    }
    fn verified(self) -> &'a VerifiedSequenceModule {
        match self {
            Self::Pop(g) => g.verified_module(),
            Self::Replace(g) => g.verified_module(),
            Self::Mixed(g) => g.verified_module(),
        }
    }
    fn layout(self, shape: ShapeId) -> Option<&'a NativeSequenceLayout<'a>> {
        match self {
            Self::Pop(g) => g.layout(shape),
            Self::Replace(g) => g.layout(shape),
            Self::Mixed(g) => g.layout(shape),
        }
    }
    fn blocks(self) -> &'a [ByteMutationBlock] {
        match self {
            Self::Pop(g) => g.blocks(),
            Self::Replace(g) => g.blocks(),
            Self::Mixed(g) => g.blocks(),
        }
    }
    fn entry(self) -> BlockId {
        match self {
            Self::Pop(g) => g.entry(),
            Self::Replace(g) => g.entry(),
            Self::Mixed(g) => g.entry(),
        }
    }
    fn growth(self) -> usize {
        match self {
            Self::Pop(g) => g.max_growth_responses(),
            Self::Replace(g) => g.max_growth_responses(),
            Self::Mixed(g) => g.max_growth_responses(),
        }
    }
    fn evaluate(self, responses: &[R]) -> ByteMutationReport {
        match self {
            Self::Pop(g) => evaluate_byte_pop_graph(g, responses),
            Self::Replace(g) => evaluate_byte_replace_graph(g, responses),
            Self::Mixed(g) => evaluate_byte_mixed_graph(g, responses),
        }
    }
}

/// Separate sealed immutable metadata. It grants no conversion to the old
/// TypedMachineLayout, legacy graph, runtime symbol set, or a compiled image.
#[derive(Debug)]
pub struct PreparedTypedMutationMachineLayout<'a> {
    graph: Graph<'a>,
    slots: Vec<TypedMachineSlot>,
    frame_bytes: u32,
    schedule: Vec<BlockId>,
    successors: Vec<[Option<BlockId>; 2]>,
    reserves: Vec<Vec<Option<u64>>>,
    reads: Vec<Vec<Option<Range<u64>>>>,
    exits: Vec<Option<TypedMutationExitSite>>,
    markers: BTreeMap<(TypedMutationMachineSite, TypedMutationMarkerOutcome), TypedMutationMarker>,
    calls: BTreeMap<TypedMutationMachineSite, Vec<TypedMutationCallSite>>,
    required: BTreeSet<TypedMutationPrimitive>,
    tag_bound: usize,
}
impl PreparedTypedMutationMachineLayout<'_> {
    pub fn profile(&self) -> TypedMutationProfile {
        self.graph.profile()
    }
    pub fn verified_module(&self) -> &VerifiedSequenceModule {
        self.graph.verified()
    }
    pub fn layout(&self, shape: ShapeId) -> Option<&NativeSequenceLayout<'_>> {
        self.graph.layout(shape)
    }
    pub fn blocks(&self) -> &[ByteMutationBlock] {
        self.graph.blocks()
    }
    pub fn entry(&self) -> BlockId {
        self.graph.entry()
    }
    pub fn slots(&self) -> &[TypedMachineSlot] {
        &self.slots
    }
    /// Role cells only. The next aligned 8-byte cell is the unique marker.
    pub fn frame_bytes(&self) -> u32 {
        self.frame_bytes
    }
    pub fn marker_offset(&self) -> u32 {
        self.frame_bytes
    }
    pub fn explicit_frame_bytes(&self) -> u32 {
        self.frame_bytes + 8
    }
    /// Canonical emission-reachable topological order, pruning only static
    /// literal branch facts and impossible Replace ranges. All stored sites
    /// are checked, including the ones excluded by this order.
    pub fn schedule(&self) -> &[BlockId] {
        &self.schedule
    }
    pub fn successors(&self, block: BlockId) -> Option<[Option<BlockId>; 2]> {
        self.successors.get(block).copied()
    }
    pub fn reserve_byte_target(&self, block: BlockId, op: usize) -> Option<u64> {
        self.reserves.get(block)?.get(op).copied().flatten()
    }
    pub fn read_byte_range(&self, block: BlockId, op: usize) -> Option<Range<u64>> {
        self.reads.get(block)?.get(op)?.clone()
    }
    pub fn mutation_exit(&self, block: BlockId) -> Option<TypedMutationExitSite> {
        self.exits.get(block).copied().flatten()
    }
    pub fn markers(&self) -> impl Iterator<Item = &TypedMutationMarker> {
        self.markers.values()
    }
    pub fn marker(
        &self,
        site: TypedMutationMachineSite,
        outcome: TypedMutationMarkerOutcome,
    ) -> Option<&TypedMutationMarker> {
        self.markers.get(&(site, outcome))
    }
    pub fn call_sites(&self, site: TypedMutationMachineSite) -> &[TypedMutationCallSite] {
        self.calls.get(&site).map_or(&[], Vec::as_slice)
    }
    pub fn required_primitives(&self) -> &BTreeSet<TypedMutationPrimitive> {
        &self.required
    }
    /// Conservative static tagged call/marker count (incl alternatives).
    /// This is not an instruction fuel or actual decoded observation.
    pub fn tag_bound(&self) -> usize {
        self.tag_bound
    }
    pub fn max_growth_responses(&self) -> usize {
        self.graph.growth()
    }
    pub fn capacity_limit(&self) -> u64 {
        MAX_BYTES
    }
    pub fn live_owner_limit(&self) -> usize {
        4
    }
    /// Independent mathematical model on the exact immutable plan, not an
    /// arbitrary caller-supplied result. Short schedules remain incomplete.
    pub fn evaluate(&self, responses: &[R]) -> ByteMutationReport {
        self.graph.evaluate(responses)
    }
}

pub fn prepare_typed_pop_machine_layout<'a>(
    graph: &'a PreparedBytePopGraph<'a>,
) -> Result<PreparedTypedMutationMachineLayout<'a>> {
    prepare(Graph::Pop(graph))
}
pub fn prepare_typed_replace_machine_layout<'a>(
    graph: &'a PreparedByteReplaceGraph<'a>,
) -> Result<PreparedTypedMutationMachineLayout<'a>> {
    prepare(Graph::Replace(graph))
}
pub fn prepare_typed_mixed_machine_layout<'a>(
    graph: &'a PreparedByteMixedGraph<'a>,
) -> Result<PreparedTypedMutationMachineLayout<'a>> {
    prepare(Graph::Mixed(graph))
}
fn narrow(n: usize) -> Result<u16> {
    u16::try_from(n).map_err(|_| E::Bounds)
}
fn original_site(block: usize, op: Option<usize>) -> SequenceSite {
    SequenceSite { block, op }
}
fn instruction_site(block: usize, op: usize) -> Result<TypedMutationMachineSite> {
    Ok(TypedMutationMachineSite::Instruction {
        block: narrow(block)?,
        op: narrow(op)?,
    })
}
fn return_site(block: usize) -> Result<TypedMutationMachineSite> {
    Ok(TypedMutationMachineSite::Return {
        block: narrow(block)?,
    })
}
fn literal_u64(graph: Graph<'_>, value: &ByteSequenceOperand, site: SequenceSite) -> Result<u64> {
    let ByteSequenceOperand::Literal(value) = value else {
        return Err(E::BadSite(site));
    };
    if graph.layout(value.shape).map(|layout| layout.ty()) != Some(&Ty::U64) {
        return Err(E::BadSite(site));
    }
    Ok(u64::from_le_bytes(
        value
            .bytes
            .as_slice()
            .try_into()
            .map_err(|_| E::BadSite(site))?,
    ))
}
fn owner_shape(
    slots: &[TypedMachineSlot],
    local: usize,
    write: bool,
    site: SequenceSite,
) -> Result<ShapeId> {
    match slots.get(local).map(TypedMachineSlot::role) {
        Some(TypedMachineRole::Owner { shape, mutable }) if !write || mutable => Ok(shape),
        _ => Err(E::BadSite(site)),
    }
}
fn operand_shape(
    graph: Graph<'_>,
    slots: &[TypedMachineSlot],
    operand: &ByteSequenceOperand,
    site: SequenceSite,
) -> Result<ShapeId> {
    match operand {
        ByteSequenceOperand::Local(local) => match slots.get(*local).map(TypedMachineSlot::role) {
            Some(TypedMachineRole::Copy { shape, .. }) => Ok(shape),
            _ => Err(E::BadSite(site)),
        },
        ByteSequenceOperand::Literal(value) => {
            graph
                .layout(value.shape)
                .and_then(|l| l.decode_copy_bytes(&value.bytes))
                .ok_or(E::BadSite(site))?;
            Ok(value.shape)
        }
    }
}
fn raw_successors(exit: &ByteMutationExit) -> [Option<BlockId>; 2] {
    match exit {
        ByteMutationExit::Ordinary(ByteSequenceExit::Goto(next)) => [Some(*next), None],
        ByteMutationExit::Ordinary(ByteSequenceExit::Branch {
            then_block,
            else_block,
            ..
        }) => [Some(*then_block), Some(*else_block)],
        ByteMutationExit::Ordinary(ByteSequenceExit::Return(_)) => [None, None],
        ByteMutationExit::TryPop {
            some_block,
            none_block,
            ..
        }
        | ByteMutationExit::TryReplace {
            some_block,
            none_block,
            ..
        } => [Some(*some_block), Some(*none_block)],
    }
}
fn topo(graph: Graph<'_>, effective: &[[Option<BlockId>; 2]]) -> Result<Vec<BlockId>> {
    let mut incoming = vec![0usize; graph.blocks().len()];
    let mut reachable = vec![false; incoming.len()];
    *reachable.get_mut(graph.entry()).ok_or(E::InvalidSchedule)? = true;
    for block in graph.blocks() {
        let successors = raw_successors(&block.exit);
        if successors[0].is_some() && successors[0] == successors[1] {
            return Err(E::InvalidSchedule);
        }
        for next in successors.into_iter().flatten() {
            let count = incoming.get_mut(next).ok_or(E::InvalidSchedule)?;
            *count = count.checked_add(1).ok_or(E::Bounds)?;
        }
    }
    let mut ready: BTreeSet<_> = incoming
        .iter()
        .enumerate()
        .filter_map(|(id, n)| (*n == 0).then_some(id))
        .collect();
    let mut ordered = Vec::new();
    let mut visited = 0;
    while let Some(block) = ready.pop_first() {
        visited += 1;
        if reachable[block] {
            ordered.push(block);
            for next in effective[block].into_iter().flatten() {
                reachable[next] = true;
            }
        }
        for next in raw_successors(&graph.blocks()[block].exit)
            .into_iter()
            .flatten()
        {
            incoming[next] = incoming[next].checked_sub(1).ok_or(E::InvalidSchedule)?;
            if incoming[next] == 0 {
                ready.insert(next);
            }
        }
    }
    if visited != graph.blocks().len() || ordered.first() != Some(&graph.entry()) {
        return Err(E::InvalidSchedule);
    }
    Ok(ordered)
}

fn exit_metadata(
    graph: Graph<'_>,
    slots: &[TypedMachineSlot],
    block: usize,
    exit: &ByteMutationExit,
) -> Result<Option<TypedMutationExitSite>> {
    let site = original_site(block, None);
    let (owner, dest, some_block, none_block, operation) = match exit {
        ByteMutationExit::TryPop {
            owner,
            dest,
            some_block,
            none_block,
        } if matches!(
            graph.profile(),
            TypedMutationProfile::Pop | TypedMutationProfile::Mixed
        ) =>
        {
            (
                *owner,
                *dest,
                *some_block,
                *none_block,
                TypedMutationExitOperation::Pop,
            )
        }
        ByteMutationExit::TryReplace {
            owner,
            index,
            value,
            dest,
            some_block,
            none_block,
        } if matches!(
            graph.profile(),
            TypedMutationProfile::Replace | TypedMutationProfile::Mixed
        ) =>
        {
            let shape = owner_shape(slots, *owner, true, site)?;
            if operand_shape(graph, slots, value, site)? != shape {
                return Err(E::BadSite(site));
            }
            let stride = graph.layout(shape).ok_or(E::BadSite(site))?.stride();
            let index = literal_u64(graph, index, site)?;
            let range = if index >= MAX_BYTES / stride {
                None
            } else {
                let start = index.checked_mul(stride).ok_or(E::BadSite(site))?;
                let end = start
                    .checked_add(stride)
                    .filter(|end| *end <= MAX_BYTES)
                    .ok_or(E::BadSite(site))?;
                Some((start, end))
            };
            (
                *owner,
                *dest,
                *some_block,
                *none_block,
                TypedMutationExitOperation::Replace { index, range },
            )
        }
        ByteMutationExit::Ordinary(_) => return Ok(None),
        _ => return Err(E::BadSite(site)),
    };
    let shape = owner_shape(slots, owner, true, site)?;
    let stride = graph.layout(shape).ok_or(E::BadSite(site))?.stride();
    if !matches!(slots.get(dest).map(TypedMachineSlot::role),Some(TypedMachineRole::Copy{shape:s,mutable:false}) if s==shape)
        || some_block == none_block
    {
        return Err(E::BadSite(site));
    }
    Ok(Some(TypedMutationExitSite {
        block: narrow(block)?,
        owner: narrow(owner)?,
        dest: narrow(dest)?,
        shape: narrow(shape)?,
        stride: narrow(stride as usize)?,
        some_block: narrow(some_block)?,
        none_block: narrow(none_block)?,
        operation,
    }))
}

struct Catalog {
    markers: BTreeMap<(TypedMutationMachineSite, TypedMutationMarkerOutcome), TypedMutationMarker>,
    calls: BTreeMap<TypedMutationMachineSite, Vec<TypedMutationCallSite>>,
    required: BTreeSet<TypedMutationPrimitive>,
    tags: usize,
}
impl Catalog {
    fn new() -> Self {
        Self {
            markers: BTreeMap::new(),
            calls: BTreeMap::new(),
            required: BTreeSet::new(),
            tags: 0,
        }
    }
    fn charge(&mut self) -> Result<()> {
        self.tags = self
            .tags
            .checked_add(1)
            .filter(|n| *n <= MAX_TAGS)
            .ok_or(E::Bounds)?;
        Ok(())
    }
    fn marker(
        &mut self,
        site: TypedMutationMachineSite,
        outcome: TypedMutationMarkerOutcome,
    ) -> Result<()> {
        self.charge()?;
        let value = narrow(self.markers.len() + 1)?;
        if self
            .markers
            .insert(
                (site, outcome),
                TypedMutationMarker {
                    site,
                    outcome,
                    value,
                },
            )
            .is_some()
        {
            return Err(E::InvalidSchedule);
        }
        Ok(())
    }
    fn call(
        &mut self,
        site: TypedMutationMachineSite,
        owner: u16,
        primitive: TypedMutationPrimitive,
        lane: Option<u16>,
        guard: TypedMutationCallGuard,
    ) -> Result<()> {
        self.charge()?;
        self.required.insert(primitive);
        let calls = self.calls.entry(site).or_default();
        let ordinal = narrow(calls.len())?;
        calls.push(TypedMutationCallSite {
            site,
            owner,
            primitive,
            ordinal,
            lane,
            guard,
        });
        Ok(())
    }
    fn operation(
        &mut self,
        graph: Graph<'_>,
        slots: &[TypedMachineSlot],
        block: usize,
        op: usize,
        instruction: &Op,
        reserve: Option<u64>,
    ) -> Result<()> {
        use TypedMutationCallGuard as G;
        use TypedMutationPrimitive as P;
        let site = instruction_site(block, op)?;
        let bad = original_site(block, Some(op));
        let role = |owner: usize, write| -> Result<(u16, u16)> {
            let shape = owner_shape(slots, owner, write, bad)?;
            Ok((
                narrow(owner)?,
                narrow(graph.layout(shape).ok_or(E::BadSite(bad))?.stride() as usize)?,
            ))
        };
        match instruction {
            Op::Empty { owner } => {
                self.call(site, role(*owner, false)?.0, P::New, None, G::Always)?
            }
            Op::Reserve { owner, .. } => {
                let owner = role(*owner, true)?.0;
                self.call(site, owner, P::Cap, None, G::Always)?;
                if reserve.ok_or(E::BadSite(bad))? > 0 {
                    self.call(site, owner, P::Grow, None, G::GrowNeeded)?;
                }
            }
            Op::Push { owner, .. } => {
                let (owner, stride) = role(*owner, true)?;
                self.call(site, owner, P::Cap, None, G::Always)?;
                self.call(site, owner, P::Len, None, G::Always)?;
                for lane in 0..stride {
                    self.call(site, owner, P::Push, Some(lane), G::PushFits)?;
                }
            }
            Op::At { owner, .. } => {
                let (owner, stride) = role(*owner, false)?;
                self.call(site, owner, P::Len, None, G::Always)?;
                for lane in 0..stride {
                    self.call(site, owner, P::Read, Some(lane), G::Always)?;
                }
            }
            Op::Len { owner, .. } => {
                self.call(site, role(*owner, false)?.0, P::Len, None, G::Always)?
            }
            Op::Drop { owner } => {
                self.call(site, role(*owner, false)?.0, P::Release, None, G::Always)?
            }
            Op::Copy { .. } | Op::Project { .. } | Op::Move { .. } => {}
        }
        self.marker(site, TypedMutationMarkerOutcome::Ordinary)
    }
    fn exit(&mut self, exit: TypedMutationExitSite) -> Result<()> {
        let site = exit.site();
        for (primitive, lane, guard) in mutation_exit_call_specs(exit) {
            self.call(site, exit.owner, primitive, lane, guard)?;
        }
        if exit.operation.some_possible() {
            self.marker(site, TypedMutationMarkerOutcome::Some)?;
        }
        self.marker(site, TypedMutationMarkerOutcome::None)
    }
}

/// Exact per-exit primitive templates shared by the independent one-frame
/// and composed metadata preparations. No machine addresses or host calls.
pub(crate) fn mutation_exit_call_specs(
    exit: TypedMutationExitSite,
) -> Vec<(TypedMutationPrimitive, Option<u16>, TypedMutationCallGuard)> {
    use TypedMutationCallGuard as G;
    use TypedMutationPrimitive as P;
    let mut calls = vec![(P::Cap, None, G::Always), (P::Len, None, G::Always)];
    if exit.operation.some_possible() {
        calls.extend((0..exit.stride).map(|lane| (P::Read, Some(lane), G::Some)));
        match exit.operation {
            TypedMutationExitOperation::Pop => calls.push((P::TruncateTail, None, G::Some)),
            TypedMutationExitOperation::Replace { .. } => {
                calls.extend((0..exit.stride).map(|lane| (P::Write, Some(lane), G::Some)))
            }
        }
        calls.push((P::Len, None, G::Some));
        calls.push((P::Cap, None, G::Some));
    }
    calls
}

fn prepare(graph: Graph<'_>) -> Result<PreparedTypedMutationMachineLayout<'_>> {
    let module = graph.verified().module();
    if module.entry != 0
        || module.functions.len() != 1
        || module.shapes.is_empty()
        || module.shapes.len() > 64
        || graph.growth() > MAX_GROWTH
    {
        return Err(E::Bounds);
    }
    let main = &module.functions[0];
    if !main.params.is_empty()
        || main.name != "main"
        || main.effects != [ir::Effect::Alloc]
        || !matches!(main.result,ir::FunctionResult::Copy(shape) if module.shapes.get(shape)==Some(&Ty::U8))
        || main.locals.is_empty()
        || main.locals.len() > 256
    {
        return Err(E::Bounds);
    }
    for (shape, ty) in module.shapes.iter().enumerate() {
        let layout = graph.layout(shape).ok_or(E::UnsupportedShape(shape))?;
        if layout.ty() != ty || !(1..=MAX_BYTES).contains(&layout.stride()) {
            return Err(E::UnsupportedShape(shape));
        }
    }
    let mut slots = Vec::with_capacity(main.locals.len());
    let mut frame_bytes = 0u32;
    for local in &main.locals {
        let (role, width) = match local.kind {
            LocalKind::Owner(owner) if owner.flavor == ir::OwnerFlavor::Vector => (
                TypedMachineRole::Owner {
                    shape: owner.shape,
                    mutable: local.mutable,
                },
                8,
            ),
            LocalKind::Value(shape) => (
                TypedMachineRole::Copy {
                    shape,
                    mutable: local.mutable,
                },
                graph
                    .layout(shape)
                    .ok_or(E::UnsupportedShape(shape))?
                    .stride() as u32,
            ),
            LocalKind::Shared(_) | LocalKind::Exclusive(_) => return Err(E::UnsupportedLoan),
            LocalKind::Owner(_) => return Err(E::UnsupportedText),
        };
        let slot = TypedMachineSlot::at(role, frame_bytes, width).ok_or(E::Bounds)?;
        frame_bytes = frame_bytes
            .checked_add(slot.reserved_width())
            .filter(|n| n.checked_add(8).is_some_and(|extent| extent <= MAX_FRAME))
            .ok_or(E::Bounds)?;
        slots.push(slot);
    }
    let mut successors = Vec::new();
    let mut exits = Vec::new();
    let mut reserves = Vec::new();
    let mut reads = Vec::new();
    for (block, body) in graph.blocks().iter().enumerate() {
        narrow(block)?;
        let mut reserve_sites = vec![None; body.instructions.len()];
        let mut read_sites = vec![None; body.instructions.len()];
        for (op, instruction) in body.instructions.iter().enumerate() {
            narrow(op)?;
            let site = original_site(block, Some(op));
            let (owner, operand, read) = match instruction {
                Op::Reserve { owner, target, .. } => (*owner, target, false),
                Op::At { owner, index, .. } => (*owner, index, true),
                Op::Empty { owner } | Op::Len { owner, .. } | Op::Drop { owner } => {
                    owner_shape(&slots, *owner, false, site)?;
                    continue;
                }
                Op::Push { owner, .. } => {
                    owner_shape(&slots, *owner, true, site)?;
                    continue;
                }
                _ => continue,
            };
            let shape = owner_shape(&slots, owner, !read, site)?;
            let layout = graph.layout(shape).ok_or(E::BadSite(site))?;
            let count = literal_u64(graph, operand, site)?;
            let start = layout
                .byte_count(count)
                .filter(|n| *n <= MAX_BYTES)
                .ok_or(E::BadSite(site))?;
            if read {
                let end = count
                    .checked_add(1)
                    .and_then(|n| layout.byte_count(n))
                    .filter(|n| *n <= MAX_BYTES)
                    .ok_or(E::BadSite(site))?;
                read_sites[op] = Some(start..end);
            } else {
                reserve_sites[op] = Some(start);
            }
        }
        let exit = exit_metadata(graph, &slots, block, &body.exit)?;
        let mut edges = raw_successors(&body.exit);
        if exit.is_some_and(|e| !e.operation.some_possible()) {
            edges[0] = None;
        }
        if let ByteMutationExit::Ordinary(ByteSequenceExit::Branch {
            condition: ByteSequenceOperand::Literal(value),
            ..
        }) = &body.exit
        {
            if graph.layout(value.shape).map(|l| l.ty()) != Some(&Ty::Bool) {
                return Err(E::BadSite(original_site(block, None)));
            }
            match value.bytes.as_slice() {
                [0] => edges[0] = None,
                [1] => edges[1] = None,
                _ => return Err(E::BadSite(original_site(block, None))),
            }
        }
        successors.push(edges);
        exits.push(exit);
        reserves.push(reserve_sites);
        reads.push(read_sites);
    }
    let schedule = topo(graph, &successors)?;
    let mut catalog = Catalog::new();
    let mut mutation_count = 0usize;
    for &block in &schedule {
        let body = &graph.blocks()[block];
        for (op, instruction) in body.instructions.iter().enumerate() {
            catalog.operation(graph, &slots, block, op, instruction, reserves[block][op])?;
        }
        if let Some(exit) = exits[block] {
            catalog.exit(exit)?;
            mutation_count += 1;
        } else if matches!(
            &body.exit,
            ByteMutationExit::Ordinary(ByteSequenceExit::Return(_))
        ) {
            catalog.marker(return_site(block)?, TypedMutationMarkerOutcome::Ordinary)?;
        }
    }
    if mutation_count == 0
        || !catalog.required.contains(&TypedMutationPrimitive::New)
        || !catalog.required.contains(&TypedMutationPrimitive::Release)
    {
        return Err(E::Bounds);
    }
    let plan = PreparedTypedMutationMachineLayout {
        graph,
        slots,
        frame_bytes,
        schedule,
        successors,
        reserves,
        reads,
        exits,
        markers: catalog.markers,
        calls: catalog.calls,
        required: catalog.required,
        tag_bound: catalog.tags,
    };
    verify_histories(&plan)?;
    Ok(plan)
}

fn bounded_snapshot(
    plan: &PreparedTypedMutationMachineLayout<'_>,
    s: &SequenceByteSnapshot,
) -> bool {
    let Some(TypedMachineRole::Owner { shape, .. }) =
        plan.slots.get(s.local).map(TypedMachineSlot::role)
    else {
        return false;
    };
    let Some(layout) = plan.layout(shape) else {
        return false;
    };
    shape == s.shape
        && s.byte_capacity <= MAX_BYTES
        && s.byte_capacity <= layout.byte_capacity()
        && s.byte_capacity.is_multiple_of(layout.stride())
        && s.initialized.len() as u64 <= s.byte_capacity
        && s.initialized.len().is_multiple_of(layout.stride() as usize)
        && s.initialized
            .chunks_exact(layout.stride() as usize)
            .all(|bytes| layout.decode_copy_bytes(bytes).is_some())
}
fn bounded_live(
    plan: &PreparedTypedMutationMachineLayout<'_>,
    live: &[SequenceByteSnapshot],
) -> bool {
    let mut ids = BTreeSet::new();
    let mut locals = BTreeSet::new();
    live.len() <= plan.live_owner_limit()
        && live
            .iter()
            .all(|s| bounded_snapshot(plan, s) && ids.insert(s.identity) && locals.insert(s.local))
}
fn valid_copy(
    plan: &PreparedTypedMutationMachineLayout<'_>,
    shape: u16,
    copy: &PackedSequenceCopy,
) -> bool {
    copy.shape == usize::from(shape)
        && plan
            .layout(copy.shape)
            .is_some_and(|l| l.decode_copy_bytes(&copy.bytes).is_some())
}
fn mutation_transition(
    plan: &PreparedTypedMutationMachineLayout<'_>,
    exit: TypedMutationExitSite,
    event: &ByteMutationEvent,
    before: &[SequenceByteSnapshot],
    after: &[SequenceByteSnapshot],
) -> Option<bool> {
    let owner = usize::from(exit.owner);
    let dest = usize::from(exit.dest);
    let prior = before.iter().find(|s| s.local == owner)?;
    let mut expected = before.to_vec();
    let target = expected.iter_mut().find(|s| s.local == owner)?;
    let (old, range, replacement) = match (exit.operation, event) {
        (
            TypedMutationExitOperation::Pop,
            ByteMutationEvent::TryPop {
                owner: o,
                dest: d,
                old,
            },
        ) if *o == owner && *d == dest => {
            let end = prior.initialized.len();
            let range = if end == 0 {
                None
            } else {
                Some(end.checked_sub(usize::from(exit.stride))?..end)
            };
            (old, range, None)
        }
        (
            TypedMutationExitOperation::Replace { index, range },
            ByteMutationEvent::TryReplace {
                owner: o,
                index: i,
                value,
                dest: d,
                old,
            },
        ) if *o == owner && *d == dest && *i == index && valid_copy(plan, exit.shape, value) => (
            old,
            range
                .filter(|(_, end)| *end <= prior.initialized.len() as u64)
                .map(|(start, end)| start as usize..end as usize),
            Some(value),
        ),
        _ => return None,
    };
    match (range, old) {
        (Some(range), Some(old))
            if valid_copy(plan, exit.shape, old)
                && prior.initialized.get(range.clone()) == Some(old.bytes.as_slice()) =>
        {
            if let Some(value) = replacement {
                let selected = target.initialized.get_mut(range)?;
                if selected.len() != value.bytes.len() {
                    return None;
                }
                selected.copy_from_slice(&value.bytes);
            } else {
                target.initialized.truncate(range.start);
            }
            (expected == after).then_some(true)
        }
        (None, None) => (expected == after).then_some(false),
        _ => None,
    }
}
fn ordinary_event_matches(op: &Op, event: &ByteSequenceEvent) -> bool {
    match (op, event) {
        (Op::Copy { dest, .. }, ByteSequenceEvent::Copy { dest: d, .. }) => dest == d,
        (
            Op::Project {
                source,
                field,
                dest,
                ..
            },
            ByteSequenceEvent::Project {
                source: s,
                field: f,
                dest: d,
                ..
            },
        ) => source == s && field == f && dest == d,
        (Op::Empty { owner }, ByteSequenceEvent::Empty { owner: o }) => owner == o,
        (Op::Reserve { owner, .. }, ByteSequenceEvent::Reserve { owner: o, .. })
        | (Op::Push { owner, .. }, ByteSequenceEvent::Push { owner: o, .. }) => owner == o,
        (
            Op::At { owner, dest, .. },
            ByteSequenceEvent::At {
                owner: o, dest: d, ..
            },
        )
        | (
            Op::Len { owner, dest },
            ByteSequenceEvent::Len {
                owner: o, dest: d, ..
            },
        ) => owner == o && dest == d,
        (
            Op::Move { source, dest },
            ByteSequenceEvent::Move {
                source: s, dest: d, ..
            },
        ) => source == s && dest == d,
        (Op::Drop { owner }, ByteSequenceEvent::Drop { retired }) => *owner == retired.local,
        _ => false,
    }
}
/// Reach the next observed block only across ordinary, event-free jumps.
/// The exact conditional Some/None successor is supplied after mutation;
/// no path may silently skip a local operation, Return, or mutation marker.
fn reaches_without_event(
    plan: &PreparedTypedMutationMachineLayout<'_>,
    starts: [Option<BlockId>; 2],
    target: BlockId,
) -> bool {
    let mut pending: Vec<_> = starts.into_iter().flatten().collect();
    let mut seen = BTreeSet::new();
    while let Some(block) = pending.pop() {
        if block == target {
            return true;
        }
        if !seen.insert(block) {
            continue;
        }
        let Some(body) = plan.blocks().get(block) else {
            return false;
        };
        if body.instructions.is_empty()
            && matches!(
                &body.exit,
                ByteMutationExit::Ordinary(
                    ByteSequenceExit::Goto(_) | ByteSequenceExit::Branch { .. }
                )
            )
        {
            let Some(edges) = plan.successors(block) else {
                return false;
            };
            pending.extend(edges.into_iter().flatten());
        }
    }
    false
}

fn verify_history(
    plan: &PreparedTypedMutationMachineLayout<'_>,
    responses: &[R; MAX_GROWTH],
    report: &ByteMutationReport,
) -> Option<usize> {
    let ByteSequenceCompletion::Returned(exit) = report.completion else {
        return None;
    };
    if !report.live.is_empty()
        || report.responses_consumed > MAX_GROWTH
        || report
            .responses_consumed
            .checked_add(report.unused_responses)
            != Some(MAX_GROWTH)
    {
        return None;
    }
    let mut prior: &[SequenceByteSnapshot] = &[];
    let mut seen = BTreeSet::new();
    let mut growth = Vec::new();
    let mut tags = 0usize;
    let mut returned = false;
    let positions: BTreeMap<_, _> = plan
        .schedule
        .iter()
        .enumerate()
        .map(|(i, &b)| (b, i))
        .collect();
    let mut previous: Option<(BlockId, usize, [Option<BlockId>; 2])> = None;
    for step in &report.steps {
        if returned || !bounded_live(plan, &step.live) {
            return None;
        }
        let block = plan.blocks().get(step.site.block)?;
        let order = *positions.get(&step.site.block)?;
        let op_position = step.site.op.unwrap_or(block.instructions.len());
        if let Some((last, last_op, edges)) = previous {
            if last == step.site.block {
                if op_position != last_op.checked_add(1)? {
                    return None;
                }
            } else {
                let prev = plan.blocks().get(last)?;
                // A previous instruction can leave its block only after the
                // final operation of an ordinary jump/branch. A mutation exit
                // has its one exact selected successor recorded below.
                if order <= *positions.get(&last)?
                    || op_position != 0
                    || (last_op < prev.instructions.len()
                        && (last_op + 1 != prev.instructions.len()
                            || !matches!(
                                &prev.exit,
                                ByteMutationExit::Ordinary(
                                    ByteSequenceExit::Goto(_) | ByteSequenceExit::Branch { .. }
                                )
                            )))
                    || !reaches_without_event(plan, edges, step.site.block)
                {
                    return None;
                }
            }
        } else if op_position != 0
            || !reaches_without_event(plan, [Some(plan.entry()), None], step.site.block)
        {
            return None;
        }
        let mut next = plan.successors(step.site.block)?;
        let (site, outcome, grow, push) = match (&step.event, step.site.op) {
            (ByteMutationEvent::Ordinary(event), Some(op))
                if ordinary_event_matches(block.instructions.get(op)?, event) =>
            {
                if let ByteSequenceEvent::Drop { retired } = event
                    && !bounded_snapshot(plan, retired)
                {
                    return None;
                }
                let grow = if let ByteSequenceEvent::Reserve {
                    response: Some(value),
                    ..
                } = event
                {
                    growth.push(*value);
                    true
                } else {
                    false
                };
                let push = matches!(event, ByteSequenceEvent::Push { success: true, .. });
                (
                    instruction_site(step.site.block, op).ok()?,
                    TypedMutationMarkerOutcome::Ordinary,
                    grow,
                    push,
                )
            }
            (ByteMutationEvent::Ordinary(ByteSequenceEvent::Return(value)), None)
                if matches!(
                    block.exit,
                    ByteMutationExit::Ordinary(ByteSequenceExit::Return(_))
                ) =>
            {
                if value.bytes != [exit]
                    || plan.layout(value.shape)?.ty() != &Ty::U8
                    || !step.live.is_empty()
                {
                    return None;
                }
                returned = true;
                (
                    return_site(step.site.block).ok()?,
                    TypedMutationMarkerOutcome::Ordinary,
                    false,
                    false,
                )
            }
            (event, None) => {
                let metadata = plan.mutation_exit(step.site.block)?;
                let some = mutation_transition(plan, metadata, event, prior, &step.live)?;
                next = if some {
                    [Some(usize::from(metadata.some_block)), None]
                } else {
                    [Some(usize::from(metadata.none_block)), None]
                };
                (
                    metadata.site(),
                    if some {
                        TypedMutationMarkerOutcome::Some
                    } else {
                        TypedMutationMarkerOutcome::None
                    },
                    false,
                    false,
                )
            }
            _ => return None,
        };
        let marker = plan.marker(site, outcome)?;
        if !seen.insert(marker.value) {
            return None;
        }
        let calls = plan.call_sites(site);
        if (grow
            && !calls
                .iter()
                .any(|call| call.guard == TypedMutationCallGuard::GrowNeeded))
            || (push
                && !calls
                    .iter()
                    .any(|call| call.guard == TypedMutationCallGuard::PushFits))
            || (outcome == TypedMutationMarkerOutcome::Some
                && !calls
                    .iter()
                    .any(|call| call.guard == TypedMutationCallGuard::Some))
        {
            return None;
        }
        let selected = calls
            .iter()
            .filter(|call| match call.guard {
                TypedMutationCallGuard::Always => true,
                TypedMutationCallGuard::GrowNeeded => grow,
                TypedMutationCallGuard::PushFits => push,
                TypedMutationCallGuard::Some => outcome == TypedMutationMarkerOutcome::Some,
            })
            .count();
        tags = tags.checked_add(1 + selected)?;
        if tags > plan.tag_bound() {
            return None;
        }
        previous = Some((step.site.block, op_position, next));
        prior = &step.live;
    }
    (returned
        && growth.len() == report.responses_consumed
        && responses.get(..growth.len()) == Some(growth.as_slice()))
    .then_some(growth.len())
}
fn verify_histories(plan: &PreparedTypedMutationMachineLayout<'_>) -> Result<()> {
    let mut max = 0;
    for mask in 0u8..8 {
        let responses = std::array::from_fn::<_, MAX_GROWTH, _>(|i| {
            if mask & (1 << i) == 0 {
                R::Denied
            } else {
                R::Available
            }
        });
        let report = plan.evaluate(&responses);
        max = max.max(verify_history(plan, &responses, &report).ok_or(E::InvalidHistory(mask))?);
    }
    if max != plan.max_growth_responses() {
        return Err(E::Bounds);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    const POP: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==17 || result==42}
{
 let mut values:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut values,1);
 if ready {} else {vec_drop(values);return 17;}
 let added:bool=vec_try_push(&mut values,42);
 if added {} else {vec_drop(values);return 99;}
 match vec_try_pop(&mut values){Option::<u8>::Some(previous)=>{vec_drop(values);return previous;},Option::<u8>::None=>{vec_drop(values);return 99;},}
}
"#;
    #[test]
    fn synthetic_history_mutations_fail_closed_before_machine_metadata_use() {
        let module = ir::lower_module(&rable_syntax::parse(POP).unwrap()).unwrap();
        let proof = crate::verify_sequence_module(&module).unwrap();
        let graph = crate::prepare_byte_pop_graph(&proof).unwrap();
        let plan = prepare_typed_pop_machine_layout(&graph).unwrap();
        let replies = [R::Available; MAX_GROWTH];
        let report = plan.evaluate(&replies);
        assert_eq!(verify_history(&plan, &replies, &report), Some(1));
        let index = report
            .steps
            .iter()
            .position(|row| matches!(row.event, ByteMutationEvent::TryPop { old: Some(_), .. }))
            .unwrap();
        for mutation in 0..5 {
            let mut bad = plan.evaluate(&replies);
            let step = &mut bad.steps[index];
            match mutation {
                0 => {
                    let ByteMutationEvent::TryPop { old: Some(old), .. } = &mut step.event else {
                        panic!()
                    };
                    old.bytes[0] ^= 1;
                }
                1 => step.live[0].identity += 1,
                2 => step.live[0].byte_capacity = 0,
                3 => {
                    let ByteMutationEvent::TryPop { old, .. } = &mut step.event else {
                        panic!()
                    };
                    *old = None;
                }
                4 => {
                    bad.steps.remove(index);
                }
                _ => unreachable!(),
            }
            assert_eq!(verify_history(&plan, &replies, &bad), None);
        }
        assert_eq!(
            verify_history(&plan, &[R::Denied; MAX_GROWTH], &report),
            None
        );
    }
    #[test]
    fn exact_static_tag_limit_never_wraps_or_widens() {
        let mut catalog = Catalog::new();
        for _ in 0..MAX_TAGS {
            catalog.charge().unwrap();
        }
        assert_eq!(catalog.tags, MAX_TAGS);
        assert_eq!(catalog.charge(), Err(E::Bounds));
        assert_eq!(catalog.tags, MAX_TAGS);
    }
}
