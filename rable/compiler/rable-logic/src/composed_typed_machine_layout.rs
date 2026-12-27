//! Evidence-only machine preparation for the closed composed owner graph.
//! No addresses, symbols, machine instructions, code emission or executable
//! admission. Relative role cells and phase markers describe obligations for
//! an independent future decoder, not evidence that any actual frame exists.
use crate::{
    ByteMutationEvent, ByteMutationExit, ByteSequenceInstruction as Op, ByteSequenceOperand,
    ComposedByteCompletion, ComposedByteEvent, ComposedByteExit, ComposedByteInstruction,
    ComposedByteReturn, PreparedComposedByteGraph, PreparedComposedMutationGraph,
    SequenceModuleSite, TypedByteOwnerSnapshot, TypedMachineRole, TypedMachineSlot,
    TypedMutationCallSite, TypedMutationExitOperation, TypedMutationExitSite,
    evaluate_composed_byte_graph, evaluate_composed_mutation_graph,
    typed_mutation_machine_layout::mutation_exit_call_specs,
};
use rable_mir::Ty;
use rable_mir::owned_sequence::{
    self as ir, FunctionResult, LocalKind, OwnerOrigin, ReturnRelation,
};
use rable_semantics::resource_reference::ReserveResponse as R;
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

const MAX_FRAME: u32 = 4096;
const MAX_EVENTS: usize = 4096;
const MAX_BYTES: u64 = 64;
const MAX_GROWTH: usize = 3;

/// Static numeric source identity, deliberately without a runtime activation.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ComposedMachineSite {
    pub function: u16,
    pub block: u16,
    pub op: Option<u16>,
}
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ComposedMachinePhase {
    Enter,
    Local,
    Call,
    Return,
    Resume,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ComposedMachineMarker {
    pub site: ComposedMachineSite,
    pub phase: ComposedMachinePhase,
    /// A unique nonzero *static* value, reused only across different actual
    /// activations of this exact site. Not a proof of fresh stores by itself.
    pub value: u16,
}
/// Exactly the existing private opaque handle calling convention. This is
/// intentionally not a layout for foreign arguments, references, or structs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ComposedMachineAbi {
    EntryU8,
    FreshOwner { shape: u16 },
    TakeReturnOwner { shape: u16, param: u16 },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ComposedMachineCall {
    pub site: ComposedMachineSite,
    pub callee: u16,
    pub take: Option<u16>,
    pub dest: u16,
    pub abi: ComposedMachineAbi,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ComposedMachineLayoutError {
    Bounds,
    BadFrame(u16),
    BadSite(ComposedMachineSite),
    BadHistory(usize),
}
use ComposedMachineLayoutError as E;
type Result<T> = std::result::Result<T, E>;

/// A mutation exit is qualified by the containing frame's function ID.
/// Marker tags share the global static namespace with ordinary phase tags.
/// These are expected primitive templates, not evidence of machine CALLs.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComposedMutationSite {
    pub site: ComposedMachineSite,
    pub exit: TypedMutationExitSite,
    pub some_marker: Option<u16>,
    pub none_marker: u16,
    pub calls: Vec<TypedMutationCallSite>,
}
#[derive(Debug)]
pub struct ComposedMachineFrame {
    function: u16,
    abi: ComposedMachineAbi,
    slots: Vec<TypedMachineSlot>,
    marker_offset: u32,
    markers: BTreeMap<(ComposedMachineSite, ComposedMachinePhase), ComposedMachineMarker>,
    calls: BTreeMap<ComposedMachineSite, ComposedMachineCall>,
    returns: BTreeMap<ComposedMachineSite, u16>,
    reserves: BTreeMap<ComposedMachineSite, u64>,
    reads: BTreeMap<ComposedMachineSite, Range<u64>>,
    mutations: BTreeMap<ComposedMachineSite, ComposedMutationSite>,
    // Per-block local event cost excluding nested call expansions.
    costs: Vec<usize>,
    emission_order: Vec<usize>,
}
impl ComposedMachineFrame {
    /// Topological emission order excludes only structurally unreachable
    /// blocks and a statically impossible Some edge (literal range cannot fit
    /// the sealed 64-byte width). All stored sites remain validated and
    /// receive metadata before this reachability restriction.
    pub fn emission_order(&self) -> &[usize] {
        &self.emission_order
    }
    pub fn function(&self) -> u16 {
        self.function
    }
    pub fn abi(&self) -> ComposedMachineAbi {
        self.abi
    }
    /// Indexed by source local ID. All offsets are relative to the single
    /// explicit role area of THIS activation, never to a suspended frame.
    pub fn slots(&self) -> &[TypedMachineSlot] {
        &self.slots
    }
    pub fn marker_offset(&self) -> u32 {
        self.marker_offset
    }
    /// Includes the separate 8-byte marker cell, excludes compiler-generated
    /// prologues, spills, saved registers and call stack transfer areas.
    pub fn explicit_frame_bytes(&self) -> u32 {
        self.marker_offset + 8
    }
    pub fn markers(&self) -> impl Iterator<Item = &ComposedMachineMarker> {
        self.markers.values()
    }
    pub fn marker(
        &self,
        site: ComposedMachineSite,
        phase: ComposedMachinePhase,
    ) -> Option<&ComposedMachineMarker> {
        self.markers.get(&(site, phase))
    }
    pub fn calls(&self) -> impl Iterator<Item = &ComposedMachineCall> {
        self.calls.values()
    }
    pub fn call(&self, site: ComposedMachineSite) -> Option<&ComposedMachineCall> {
        self.calls.get(&site)
    }
    /// Exact returned owner role for this source terminator (not a token).
    pub fn return_owner_local(&self, site: ComposedMachineSite) -> Option<u16> {
        self.returns.get(&site).copied()
    }
    /// A stricter consumer may require one returned local across ALL stored
    /// exits. None must never be treated as a synthetic common role.
    pub fn unique_return_owner_local(&self) -> Option<u16> {
        let local = *self.returns.values().next()?;
        self.returns.values().all(|v| *v == local).then_some(local)
    }
    pub fn reserve_byte_target(&self, site: ComposedMachineSite) -> Option<u64> {
        self.reserves.get(&site).copied()
    }
    pub fn mutations(&self) -> impl Iterator<Item = &ComposedMutationSite> {
        self.mutations.values()
    }
    pub fn mutation(&self, site: ComposedMachineSite) -> Option<&ComposedMutationSite> {
        self.mutations.get(&site)
    }
    pub fn read_byte_range(&self, site: ComposedMachineSite) -> Option<Range<u64>> {
        self.reads.get(&site).cloned()
    }
}

/// Sealed read-only metadata tied to the exact composed byte graph. Cannot
/// construct it from caller tables, convert to the one-frame native token,
/// or infer decoded frame geometry from these relative slot offsets.
#[derive(Debug)]
pub struct PreparedComposedTypedMachineLayout<'a> {
    graph: &'a PreparedComposedByteGraph<'a>,
    frames: Vec<ComposedMachineFrame>,
    explicit_stack_bound: u32,
    event_bound: usize,
    max_depth: usize,
    max_activations: usize,
}
impl PreparedComposedTypedMachineLayout<'_> {
    pub fn graph(&self) -> &PreparedComposedByteGraph<'_> {
        self.graph
    }
    pub fn frames(&self) -> &[ComposedMachineFrame] {
        &self.frames
    }
    pub fn entry(&self) -> u16 {
        self.graph.entry() as u16
    }
    pub fn capacity_limit(&self) -> u64 {
        MAX_BYTES
    }
    pub fn max_growth_responses(&self) -> usize {
        self.graph.max_growth_responses()
    }
    pub fn live_owner_limit(&self) -> usize {
        ir::MAX_LIVE_OWNERS
    }
    /// Conservative sum of all explicit role areas (including marker cells),
    /// not a bound on the actual compiled machine stack frame.
    pub fn explicit_stack_bound(&self) -> u32 {
        self.explicit_stack_bound
    }
    /// Conservative expanded event budget for the specified primitive grouping
    /// and phase markers, not an instruction fuel or actual decoded evidence.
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

/// Evidence-only composed mutation machine metadata. Distinct from the old
/// typed native plan and from the one-frame mutation layout.
#[derive(Debug)]
pub struct PreparedComposedMutationMachineLayout<'a> {
    graph: &'a PreparedComposedMutationGraph<'a>,
    frames: Vec<ComposedMachineFrame>,
    explicit_stack_bound: u32,
    bound: Bound,
}
impl PreparedComposedMutationMachineLayout<'_> {
    pub fn graph(&self) -> &PreparedComposedMutationGraph<'_> {
        self.graph
    }
    pub fn frames(&self) -> &[ComposedMachineFrame] {
        &self.frames
    }
    pub fn entry(&self) -> u16 {
        self.graph.entry() as u16
    }
    pub fn max_growth_responses(&self) -> usize {
        self.graph.max_growth_responses()
    }
    pub fn explicit_stack_bound(&self) -> u32 {
        self.explicit_stack_bound
    }
    pub fn event_bound(&self) -> usize {
        self.bound.events
    }
    pub fn max_depth(&self) -> usize {
        self.bound.depth
    }
    pub fn max_activations(&self) -> usize {
        self.bound.activations
    }
    pub fn capacity_limit(&self) -> u64 {
        MAX_BYTES
    }
}

#[derive(Clone, Copy)]
enum Graph<'a> {
    Vector(&'a PreparedComposedByteGraph<'a>),
    Mutation(&'a PreparedComposedMutationGraph<'a>),
}
macro_rules! graph_access {
    ($name:ident, $ty:ty) => {
        fn $name(self) -> $ty {
            match self {
                Self::Vector(g) => g.$name(),
                Self::Mutation(g) => g.$name(),
            }
        }
    };
}
impl<'a> Graph<'a> {
    graph_access!(verified_module, &'a crate::VerifiedSequenceModule);
    graph_access!(frames, &'a [crate::ComposedByteFrame]);
    graph_access!(entry, usize);
    graph_access!(max_growth_responses, usize);
    graph_access!(trace_bound, usize);
    fn layout(self, shape: usize) -> Option<&'a crate::NativeSequenceLayout<'a>> {
        match self {
            Self::Vector(g) => g.layout(shape),
            Self::Mutation(g) => g.layout(shape),
        }
    }
    fn evaluate(self, responses: &[R]) -> crate::ComposedByteReport {
        match self {
            Self::Vector(g) => evaluate_composed_byte_graph(g, responses),
            Self::Mutation(g) => evaluate_composed_mutation_graph(g, responses),
        }
    }
    fn allows_mutation(self) -> bool {
        matches!(self, Self::Mutation(_))
    }
}

fn narrow(n: usize) -> Result<u16> {
    u16::try_from(n).map_err(|_| E::Bounds)
}
fn site(function: usize, block: usize, op: Option<usize>) -> Result<ComposedMachineSite> {
    Ok(ComposedMachineSite {
        function: narrow(function)?,
        block: narrow(block)?,
        op: op.map(narrow).transpose()?,
    })
}
fn dynamic_site(s: SequenceModuleSite) -> Result<ComposedMachineSite> {
    site(s.function, s.site.block, s.site.op)
}
fn abi(graph: Graph<'_>, function: usize) -> Result<ComposedMachineAbi> {
    let f = &graph.verified_module().module().functions[function];
    let bad = E::BadFrame(narrow(function)?);
    if function == graph.entry() {
        if f.params.is_empty()
            && matches!(f.result, FunctionResult::Copy(s) if graph.layout(s).is_some_and(|l| l.ty()==&Ty::U8))
        {
            return Ok(ComposedMachineAbi::EntryU8);
        }
        return Err(bad);
    }
    let (FunctionResult::Owner(owner), ReturnRelation::Owner(relation)) = (f.result, &f.returns)
    else {
        return Err(bad);
    };
    if owner.flavor != ir::OwnerFlavor::Vector {
        return Err(bad);
    }
    let shape = owner.shape;
    match (f.params.as_slice(), relation.origin) {
        ([], OwnerOrigin::Fresh) => Ok(ComposedMachineAbi::FreshOwner {
            shape: narrow(shape)?,
        }),
        ([param], OwnerOrigin::TransferParam(origin))
            if *param == origin
                && f.locals.get(*param).is_some_and(|local| {
                    local.kind == LocalKind::Owner(ir::OwnerType::vector(shape)) && !local.mutable
                }) =>
        {
            Ok(ComposedMachineAbi::TakeReturnOwner {
                shape: narrow(shape)?,
                param: narrow(*param)?,
            })
        }
        _ => Err(bad),
    }
}
fn owner_shape(frame: &ComposedMachineFrame, local: usize) -> Option<usize> {
    match frame.slots.get(local)?.role() {
        TypedMachineRole::Owner { shape, .. } => Some(shape),
        _ => None,
    }
}
fn add_marker(
    frame: &mut ComposedMachineFrame,
    site: ComposedMachineSite,
    phase: ComposedMachinePhase,
    next: &mut usize,
) -> Result<()> {
    let value = next_tag(next)?;
    if frame
        .markers
        .insert((site, phase), ComposedMachineMarker { site, phase, value })
        .is_some()
    {
        return Err(E::Bounds);
    }
    Ok(())
}
fn next_tag(next: &mut usize) -> Result<u16> {
    *next = next.checked_add(1).ok_or(E::Bounds)?;
    if *next > MAX_EVENTS {
        return Err(E::Bounds);
    }
    narrow(*next)
}
fn literal(graph: Graph<'_>, value: &ByteSequenceOperand, at: ComposedMachineSite) -> Result<u64> {
    let ByteSequenceOperand::Literal(value) = value else {
        return Err(E::BadSite(at));
    };
    if graph.layout(value.shape).is_none_or(|l| l.ty() != &Ty::U64) {
        return Err(E::BadSite(at));
    }
    Ok(u64::from_le_bytes(
        value
            .bytes
            .as_slice()
            .try_into()
            .map_err(|_| E::BadSite(at))?,
    ))
}
fn bytes(
    graph: Graph<'_>,
    frame: &ComposedMachineFrame,
    owner: usize,
    at: ComposedMachineSite,
) -> Result<u64> {
    let shape = owner_shape(frame, owner).ok_or(E::BadSite(at))?;
    let width = graph.layout(shape).ok_or(E::BadSite(at))?.stride();
    if !(1..=MAX_BYTES).contains(&width) {
        return Err(E::BadSite(at));
    }
    Ok(width)
}
// Check the local static grouping the decoder must later establish. At most
// one marker plus two observer edges per primitive invocation. No actual
// runtime operation is called; these are finite structural bounds only.
fn local_cost(
    graph: Graph<'_>,
    frame: &mut ComposedMachineFrame,
    op: &Op,
    at: ComposedMachineSite,
) -> Result<usize> {
    let calls = match op {
        Op::Copy { .. } | Op::Project { .. } | Op::Move { .. } => 0,
        Op::Empty { .. } | Op::Drop { .. } | Op::Len { .. } => 1,
        Op::Reserve { owner, target, .. } => {
            let stride = bytes(graph, frame, *owner, at)?;
            let extent = literal(graph, target, at)?
                .checked_mul(stride)
                .filter(|n| *n <= MAX_BYTES)
                .ok_or(E::BadSite(at))?;
            frame.reserves.insert(at, extent);
            if extent == 0 { 1 } else { 2 }
        }
        Op::Push { owner, .. } => 2 + bytes(graph, frame, *owner, at)? as usize,
        Op::At { owner, index, .. } => {
            let stride = bytes(graph, frame, *owner, at)?;
            let start = literal(graph, index, at)?
                .checked_mul(stride)
                .ok_or(E::BadSite(at))?;
            let end = start
                .checked_add(stride)
                .filter(|n| *n <= MAX_BYTES)
                .ok_or(E::BadSite(at))?;
            frame.reads.insert(at, start..end);
            1 + stride as usize
        }
    };
    Ok(1 + 2 * calls)
}
fn mutation_site(
    graph: Graph<'_>,
    frame: &ComposedMachineFrame,
    at: ComposedMachineSite,
    exit: &ByteMutationExit,
    next: &mut usize,
) -> Result<ComposedMutationSite> {
    if !graph.allows_mutation() || at.op.is_some() {
        return Err(E::BadSite(at));
    }
    let (owner, dest, some_block, none_block, operation) = match exit {
        ByteMutationExit::TryPop {
            owner,
            dest,
            some_block,
            none_block,
        } => (
            *owner,
            *dest,
            *some_block,
            *none_block,
            TypedMutationExitOperation::Pop,
        ),
        ByteMutationExit::TryReplace {
            owner,
            index,
            value,
            dest,
            some_block,
            none_block,
        } => {
            let shape = owner_shape(frame, *owner).ok_or(E::BadSite(at))?;
            let stride = bytes(graph, frame, *owner, at)?;
            match value {
                ByteSequenceOperand::Local(l) => {
                    if !matches!(frame.slots.get(*l).map(TypedMachineSlot::role), Some(TypedMachineRole::Copy{shape:s,..}) if s==shape)
                    {
                        return Err(E::BadSite(at));
                    }
                }
                ByteSequenceOperand::Literal(v) => {
                    if v.shape != shape
                        || graph
                            .layout(shape)
                            .is_none_or(|l| l.decode_copy_bytes(&v.bytes).is_none())
                    {
                        return Err(E::BadSite(at));
                    }
                }
            }
            let index = literal(graph, index, at)?;
            let range = if index >= MAX_BYTES / stride {
                None
            } else {
                let start = index.checked_mul(stride).ok_or(E::BadSite(at))?;
                let end = start
                    .checked_add(stride)
                    .filter(|n| *n <= MAX_BYTES)
                    .ok_or(E::BadSite(at))?;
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
        ByteMutationExit::Ordinary(_) => return Err(E::BadSite(at)),
    };
    let Some(TypedMachineRole::Owner {
        shape,
        mutable: true,
    }) = frame.slots.get(owner).map(TypedMachineSlot::role)
    else {
        return Err(E::BadSite(at));
    };
    if !matches!(frame.slots.get(dest).map(TypedMachineSlot::role),Some(TypedMachineRole::Copy{shape:s,mutable:false}) if s==shape)
        || some_block == none_block
    {
        return Err(E::BadSite(at));
    }
    let exit = TypedMutationExitSite {
        block: at.block,
        owner: narrow(owner)?,
        dest: narrow(dest)?,
        shape: narrow(shape)?,
        stride: narrow(bytes(graph, frame, owner, at)? as usize)?,
        some_block: narrow(some_block)?,
        none_block: narrow(none_block)?,
        operation,
    };
    let calls = mutation_exit_call_specs(exit)
        .into_iter()
        .enumerate()
        .map(|(i, (primitive, lane, guard))| {
            Ok(TypedMutationCallSite {
                site: exit.site(),
                owner: exit.owner,
                primitive,
                lane,
                guard,
                ordinal: narrow(i)?,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let some_marker = exit
        .operation
        .some_possible()
        .then(|| next_tag(next))
        .transpose()?;
    Ok(ComposedMutationSite {
        site: at,
        exit,
        calls,
        some_marker,
        none_marker: next_tag(next)?,
    })
}
fn prepare_frame(
    graph: Graph<'_>,
    abis: &[ComposedMachineAbi],
    function: usize,
    next: &mut usize,
) -> Result<ComposedMachineFrame> {
    let id = narrow(function)?;
    let source = &graph.verified_module().module().functions[function];
    let body = &graph.frames()[function];
    let mut offset = 0u32;
    let mut slots = Vec::new();
    for (local, decl) in source.locals.iter().enumerate() {
        narrow(local)?;
        let (role, width) = match decl.kind {
            LocalKind::Shared(_) | LocalKind::Exclusive(_) => return Err(E::BadFrame(id)),
            LocalKind::Value(shape) => (
                TypedMachineRole::Copy {
                    shape,
                    mutable: decl.mutable,
                },
                graph.layout(shape).ok_or(E::BadFrame(id))?.stride(),
            ),
            LocalKind::Owner(owner) if owner.flavor == ir::OwnerFlavor::Vector => (
                TypedMachineRole::Owner {
                    shape: owner.shape,
                    mutable: decl.mutable,
                },
                8,
            ),
            LocalKind::Owner(_) => return Err(E::BadFrame(id)),
        };
        if !(1..=MAX_BYTES).contains(&width) {
            return Err(E::BadFrame(id));
        }
        let slot = TypedMachineSlot::at(role, offset, width as u32).ok_or(E::BadFrame(id))?;
        offset = offset.checked_add(slot.reserved_width()).ok_or(E::Bounds)?;
        slots.push(slot);
    }
    if offset as usize != body.frame_bytes || offset.checked_add(8).is_none_or(|n| n > MAX_FRAME) {
        return Err(E::BadFrame(id));
    }
    let mut frame = ComposedMachineFrame {
        function: id,
        abi: abis[function],
        slots,
        marker_offset: offset,
        markers: BTreeMap::new(),
        calls: BTreeMap::new(),
        returns: BTreeMap::new(),
        reserves: BTreeMap::new(),
        reads: BTreeMap::new(),
        mutations: BTreeMap::new(),
        costs: Vec::new(),
        emission_order: Vec::new(),
    };
    add_marker(
        &mut frame,
        site(function, body.entry, None)?,
        ComposedMachinePhase::Enter,
        next,
    )?;
    // Every stored operation, including dead sites, receives a unique numeric
    // role. Only the original reachable schedule can later be emitted.
    for (block, b) in body.blocks.iter().enumerate() {
        let mut cost = 2usize;
        for (op, instruction) in b.instructions.iter().enumerate() {
            let at = site(function, block, Some(op))?;
            match instruction {
                ComposedByteInstruction::Local(op) => {
                    add_marker(&mut frame, at, ComposedMachinePhase::Local, next)?;
                    cost = cost
                        .checked_add(local_cost(graph, &mut frame, op, at)?)
                        .ok_or(E::Bounds)?;
                }
                ComposedByteInstruction::OwnerCall { callee, take, dest } => {
                    let callee_abi = *abis.get(*callee).ok_or(E::BadSite(at))?;
                    let shape = owner_shape(&frame, *dest).ok_or(E::BadSite(at))?;
                    match (callee_abi, take) {
                        (ComposedMachineAbi::FreshOwner { shape: s }, None)
                            if usize::from(s) == shape => {}
                        (ComposedMachineAbi::TakeReturnOwner { shape: s, .. }, Some(source))
                            if usize::from(s) == shape
                                && *source != *dest
                                && owner_shape(&frame, *source) == Some(shape) => {}
                        _ => return Err(E::BadSite(at)),
                    }
                    frame.calls.insert(
                        at,
                        ComposedMachineCall {
                            site: at,
                            callee: narrow(*callee)?,
                            take: take.map(narrow).transpose()?,
                            dest: narrow(*dest)?,
                            abi: callee_abi,
                        },
                    );
                    add_marker(&mut frame, at, ComposedMachinePhase::Call, next)?;
                    add_marker(&mut frame, at, ComposedMachinePhase::Resume, next)?;
                    cost = cost.checked_add(4).ok_or(E::Bounds)?;
                }
                ComposedByteInstruction::TextLen { .. }
                | ComposedByteInstruction::TextAt { .. }
                | ComposedByteInstruction::TextAppend { .. }
                | ComposedByteInstruction::IntoBytes { .. }
                | ComposedByteInstruction::TextMove { .. }
                | ComposedByteInstruction::TextDrop { .. }
                | ComposedByteInstruction::ScopedCall { .. } => return Err(E::BadSite(at)),
            }
        }
        let at = site(function, block, None)?;
        match &b.exit {
            ComposedByteExit::ReturnOwner(local) => {
                let shape = owner_shape(&frame, *local).ok_or(E::BadSite(at))?;
                match frame.abi {
                    ComposedMachineAbi::FreshOwner { shape: s }
                    | ComposedMachineAbi::TakeReturnOwner { shape: s, .. }
                        if usize::from(s) == shape => {}
                    _ => return Err(E::BadSite(at)),
                }
                frame.returns.insert(at, narrow(*local)?);
                add_marker(&mut frame, at, ComposedMachinePhase::Return, next)?;
            }
            ComposedByteExit::ReturnScalar(_) => {
                if frame.abi != ComposedMachineAbi::EntryU8 {
                    return Err(E::BadSite(at));
                }
                add_marker(&mut frame, at, ComposedMachinePhase::Return, next)?;
            }
            ComposedByteExit::Mutation(exit) => {
                let m = mutation_site(graph, &frame, at, exit, next)?;
                cost = cost.checked_add(1 + 2 * m.calls.len()).ok_or(E::Bounds)?;
                frame.mutations.insert(at, m);
            }
            ComposedByteExit::TryFromUtf8 { .. } | ComposedByteExit::ReturnUnit => {
                return Err(E::BadSite(at));
            }
            ComposedByteExit::Goto(_) | ComposedByteExit::Branch { .. } => (),
        }
        if cost > MAX_EVENTS {
            return Err(E::Bounds);
        }
        frame.costs.push(cost);
    }
    let mut reachable = BTreeSet::from([body.entry]);
    for &block in &body.schedule {
        if !reachable.contains(&block) {
            continue;
        }
        frame.emission_order.push(block);
        let at = site(function, block, None)?;
        let next = match &body.blocks[block].exit {
            ComposedByteExit::Goto(n) => [Some(*n), None],
            ComposedByteExit::Branch {
                then_block,
                else_block,
                ..
            } => [Some(*then_block), Some(*else_block)],
            ComposedByteExit::Mutation(_) => {
                let m = frame.mutation(at).ok_or(E::BadSite(at))?;
                [
                    m.some_marker.map(|_| usize::from(m.exit.some_block)),
                    Some(usize::from(m.exit.none_block)),
                ]
            }
            ComposedByteExit::ReturnScalar(_) | ComposedByteExit::ReturnOwner(_) => [None, None],
            ComposedByteExit::TryFromUtf8 { .. } | ComposedByteExit::ReturnUnit => {
                return Err(E::BadSite(at));
            }
        };
        reachable.extend(next.into_iter().flatten());
    }
    if frame.emission_order.first() != Some(&body.entry)
        || frame.emission_order.len() != reachable.len()
    {
        return Err(E::BadFrame(id));
    }
    Ok(frame)
}

#[derive(Clone, Copy, Default, Debug)]
struct Bound {
    events: usize,
    depth: usize,
    activations: usize,
}
fn checked_bound(b: Bound) -> Result<Bound> {
    if b.events > MAX_EVENTS || b.depth > ir::MAX_CALL_DEPTH || b.activations > MAX_EVENTS {
        return Err(E::Bounds);
    }
    Ok(b)
}
fn expanded_bound(
    graph: Graph<'_>,
    frames: &[ComposedMachineFrame],
    function: usize,
    memo: &mut [Option<Bound>],
    active: &mut BTreeSet<usize>,
) -> Result<Bound> {
    if let Some(b) = memo[function] {
        return Ok(b);
    }
    if !active.insert(function) || active.len() > ir::MAX_CALL_DEPTH {
        return Err(E::Bounds);
    }
    let body = &graph.frames()[function];
    let meta = &frames[function];
    let mut bounds = vec![None::<Bound>; body.blocks.len()];
    for &block in body.schedule.iter().rev() {
        let b = &body.blocks[block];
        let mut bound = Bound {
            events: meta.costs[block],
            depth: 1,
            activations: 0,
        };
        for op in &b.instructions {
            if let ComposedByteInstruction::OwnerCall { callee, .. } = op {
                let child = expanded_bound(graph, frames, *callee, memo, active)?;
                bound.events = bound.events.checked_add(child.events).ok_or(E::Bounds)?;
                bound.activations = bound
                    .activations
                    .checked_add(child.activations)
                    .ok_or(E::Bounds)?;
                bound.depth = bound
                    .depth
                    .max(child.depth.checked_add(1).ok_or(E::Bounds)?);
            }
        }
        let next = match &b.exit {
            ComposedByteExit::Goto(n) => [Some(*n), None],
            ComposedByteExit::Branch {
                then_block,
                else_block,
                ..
            } => [Some(*then_block), Some(*else_block)],
            ComposedByteExit::ReturnScalar(_) | ComposedByteExit::ReturnOwner(_) => [None, None],
            ComposedByteExit::Mutation(
                ByteMutationExit::TryPop {
                    some_block,
                    none_block,
                    ..
                }
                | ByteMutationExit::TryReplace {
                    some_block,
                    none_block,
                    ..
                },
            ) if graph.allows_mutation() => [Some(*some_block), Some(*none_block)],
            ComposedByteExit::TryFromUtf8 { .. }
            | ComposedByteExit::ReturnUnit
            | ComposedByteExit::Mutation(_) => {
                return Err(E::BadSite(site(function, block, None)?));
            }
        };
        let mut suffix = Bound::default();
        for n in next.into_iter().flatten() {
            let b = bounds[n].ok_or(E::Bounds)?;
            suffix.events = suffix.events.max(b.events);
            suffix.activations = suffix.activations.max(b.activations);
            suffix.depth = suffix.depth.max(b.depth);
        }
        bound.events = bound.events.checked_add(suffix.events).ok_or(E::Bounds)?;
        bound.activations = bound
            .activations
            .checked_add(suffix.activations)
            .ok_or(E::Bounds)?;
        bound.depth = bound.depth.max(suffix.depth);
        bounds[block] = Some(checked_bound(bound)?);
    }
    let mut bound = bounds[body.entry].ok_or(E::Bounds)?;
    bound.events = bound.events.checked_add(2).ok_or(E::Bounds)?;
    bound.activations = bound.activations.checked_add(1).ok_or(E::Bounds)?;
    active.remove(&function);
    let b = checked_bound(bound)?;
    memo[function] = Some(b);
    Ok(b)
}

struct Activation {
    function: usize,
    id: usize,
    caller: Option<SequenceModuleSite>,
    arguments: Vec<TypedByteOwnerSnapshot>,
}
#[derive(Debug)]
enum Pending {
    Enter {
        site: SequenceModuleSite,
        activation: usize,
        call: ComposedMachineCall,
        arguments: Vec<TypedByteOwnerSnapshot>,
    },
    Resume {
        site: SequenceModuleSite,
        activation: usize,
        dest: u16,
        value: TypedByteOwnerSnapshot,
    },
}
fn same_value(a: &TypedByteOwnerSnapshot, b: &TypedByteOwnerSnapshot) -> bool {
    a.flavor == ir::OwnerFlavor::Vector
        && b.flavor == ir::OwnerFlavor::Vector
        && a.identity == b.identity
        && a.shape == b.shape
        && a.byte_capacity == b.byte_capacity
        && a.initialized == b.initialized
}
fn valid_snapshot(graph: Graph<'_>, snapshot: &TypedByteOwnerSnapshot) -> bool {
    let Some(layout) = graph.layout(snapshot.shape) else {
        return false;
    };
    let stride = layout.stride();
    snapshot.flavor == ir::OwnerFlavor::Vector
        && snapshot.byte_capacity <= MAX_BYTES
        && snapshot.byte_capacity.is_multiple_of(stride)
        && snapshot.initialized.len() as u64 <= snapshot.byte_capacity
        && (snapshot.initialized.len() as u64).is_multiple_of(stride)
        && snapshot
            .initialized
            .chunks_exact(stride as usize)
            .all(|b| layout.decode_copy_bytes(b).is_some())
}
// Check the interpretation's actual sequence against the static frame
// descriptors. It was independently evaluated from source-bound byte ops;
// neither this check nor the proof's set of histories drives execution.
fn reaches_next_marker(
    graph: Graph<'_>,
    function: usize,
    start: usize,
    target: usize,
    op: Option<usize>,
) -> bool {
    let Some(frame) = graph.frames().get(function) else {
        return false;
    };
    let mut todo = vec![start];
    let mut seen = BTreeSet::new();
    while let Some(b) = todo.pop() {
        let Some(block) = frame.blocks.get(b) else {
            return false;
        };
        if b == target {
            return if block.instructions.is_empty() {
                op.is_none()
            } else {
                op == Some(0)
            };
        }
        if !seen.insert(b) || !block.instructions.is_empty() {
            continue;
        }
        match &block.exit {
            ComposedByteExit::Goto(n) => todo.push(*n),
            ComposedByteExit::Branch {
                then_block,
                else_block,
                ..
            } => todo.extend([*then_block, *else_block]),
            _ => (),
        }
    }
    false
}

fn validate_mutation(
    graph: Graph<'_>,
    meta: &ComposedMutationSite,
    event: &ByteMutationEvent,
    site: SequenceModuleSite,
    prior: &[crate::ComposedByteOwner],
    live: &[crate::ComposedByteOwner],
) -> Option<usize> {
    let exit = meta.exit;
    if live.len() != prior.len() || site.site.op.is_some() {
        return None;
    }
    let old_owner = prior.iter().find(|o| {
        o.activation == site.activation
            && o.function == site.function
            && o.owner.local == usize::from(exit.owner)
    })?;
    let new_owner = live.iter().find(|o| {
        o.activation == site.activation
            && o.function == site.function
            && o.owner.local == usize::from(exit.owner)
    })?;
    if old_owner.owner.identity != new_owner.owner.identity
        || old_owner.owner.byte_capacity != new_owner.owner.byte_capacity
        || old_owner.owner.shape != usize::from(exit.shape)
        || new_owner.owner.shape != usize::from(exit.shape)
        || prior
            .iter()
            .filter(|o| *o != old_owner)
            .any(|o| !live.contains(o))
    {
        return None;
    }
    let bytes = &old_owner.owner.initialized;
    let width = usize::from(exit.stride);
    let layout = graph.layout(usize::from(exit.shape))?;
    if width == 0 || !bytes.len().is_multiple_of(width) || layout.stride() != u64::from(exit.stride)
    {
        return None;
    }
    let (old, range, replacement) = match (event, exit.operation) {
        (ByteMutationEvent::TryPop { owner, dest, old }, TypedMutationExitOperation::Pop)
            if (*owner, *dest) == (usize::from(exit.owner), usize::from(exit.dest)) =>
        {
            (
                old,
                bytes
                    .len()
                    .checked_sub(width)
                    .map(|start| start..bytes.len()),
                None,
            )
        }
        (
            ByteMutationEvent::TryReplace {
                owner,
                dest,
                index,
                value,
                old,
            },
            TypedMutationExitOperation::Replace { index: i, range },
        ) if (*owner, *dest, *index) == (usize::from(exit.owner), usize::from(exit.dest), i)
            && value.shape == usize::from(exit.shape)
            && layout.decode_copy_bytes(&value.bytes).is_some() =>
        {
            (
                old,
                range.and_then(|(a, b)| {
                    let a = usize::try_from(a).ok()?;
                    let b = usize::try_from(b).ok()?;
                    (b <= bytes.len()).then_some(a..b)
                }),
                Some(value),
            )
        }
        _ => return None,
    };
    let mut expected = bytes.clone();
    if let Some(range) = range {
        let before = bytes.get(range.clone())?;
        let old = old.as_ref()?;
        if meta.some_marker.is_none()
            || old.shape != usize::from(exit.shape)
            || old.bytes.as_slice() != before
        {
            return None;
        }
        if let Some(v) = replacement {
            expected.get_mut(range)?.copy_from_slice(&v.bytes);
        } else {
            expected.truncate(range.start);
        }
        (new_owner.owner.initialized == expected).then_some(usize::from(exit.some_block))
    } else {
        (old.is_none() && new_owner.owner.initialized == expected)
            .then_some(usize::from(exit.none_block))
    }
}

fn validate_history(
    graph: Graph<'_>,
    frames: &[ComposedMachineFrame],
    bound: Bound,
    mask: usize,
    responses: &[R],
) -> Result<()> {
    let bad = || E::BadHistory(mask);
    let report = graph.evaluate(responses);
    let ComposedByteCompletion::Returned(status) = report.completion else {
        return Err(bad());
    };
    if !report.live.is_empty()
        || report.steps.len() > bound.events
        || report.responses_consumed + report.unused_responses != responses.len()
    {
        return Err(bad());
    }
    let mut stack = Vec::<Activation>::new();
    let mut pending = None;
    let mut next = 0usize;
    let mut consumed = 0usize;
    let mut prior = &[][..];
    let mut mutation_path = None;
    for step in &report.steps {
        let at = dynamic_site(step.site)?;
        let meta = frames.get(step.site.function).ok_or_else(bad)?;
        let expected = pending.take();
        if let Some((function, activation, block)) = mutation_path.take()
            && (step.site.function != function
                || step.site.activation != activation
                || !reaches_next_marker(
                    graph,
                    function,
                    block,
                    step.site.site.block,
                    step.site.site.op,
                ))
        {
            return Err(bad());
        }
        let mut pop = false;
        let mut mutation_marker = false;
        let phase = match &step.event {
            ComposedByteEvent::Enter { caller, arguments } => {
                if arguments.iter().any(|a| !valid_snapshot(graph, a)) {
                    return Err(bad());
                }
                if step.site.activation != next
                    || stack.iter().any(|a| a.function == step.site.function)
                {
                    return Err(bad());
                }
                match expected {
                    None if next == 0
                        && step.site.function == graph.entry()
                        && caller.is_none()
                        && arguments.is_empty() => {}
                    Some(Pending::Enter {
                        site,
                        activation,
                        call,
                        arguments: args,
                    }) if *caller == Some(site)
                        && activation == next
                        && usize::from(call.callee) == step.site.function
                        && *arguments == args =>
                    {
                        if let ComposedMachineAbi::TakeReturnOwner { param, .. } = meta.abi {
                            let [v] = arguments.as_slice() else {
                                return Err(bad());
                            };
                            if step.live.iter().any(|s| {
                                s.activation == site.activation && s.owner.local == v.local
                            }) || !step.live.iter().any(|s| {
                                s.activation == next
                                    && s.function == step.site.function
                                    && s.owner.local == usize::from(param)
                                    && same_value(&s.owner, v)
                            }) {
                                return Err(bad());
                            }
                        }
                    }
                    _ => return Err(bad()),
                }
                next = next.checked_add(1).ok_or(E::Bounds)?;
                stack.push(Activation {
                    function: step.site.function,
                    id: step.site.activation,
                    caller: *caller,
                    arguments: arguments.clone(),
                });
                if next > bound.activations || stack.len() > bound.depth {
                    return Err(bad());
                }
                ComposedMachinePhase::Enter
            }
            ComposedByteEvent::Call {
                callee,
                callee_activation,
                arguments,
                dest,
            } => {
                if expected.is_some() || arguments.iter().any(|a| !valid_snapshot(graph, a)) {
                    return Err(bad());
                }
                let call = *meta.call(at).ok_or_else(bad)?;
                if *callee != usize::from(call.callee)
                    || *dest != usize::from(call.dest)
                    || *callee_activation != next
                {
                    return Err(bad());
                }
                match (call.take, arguments.as_slice()) {
                    (None, []) => (),
                    (Some(local), [value])
                        if value.local == usize::from(local)
                            && owner_shape(meta, value.local) == Some(value.shape)
                            && step.live.iter().any(|s| {
                                s.activation == step.site.activation && s.owner == *value
                            }) => {}
                    _ => return Err(bad()),
                }
                if step
                    .live
                    .iter()
                    .any(|s| s.activation == step.site.activation && s.owner.local == *dest)
                {
                    return Err(bad());
                }
                pending = Some(Pending::Enter {
                    site: step.site,
                    activation: next,
                    call,
                    arguments: arguments.clone(),
                });
                ComposedMachinePhase::Call
            }
            ComposedByteEvent::Operation(event) => {
                if expected.is_some() {
                    return Err(bad());
                }
                if let crate::ByteSequenceEvent::Reserve {
                    response: Some(r), ..
                } = event
                {
                    if responses.get(consumed) != Some(r) {
                        return Err(bad());
                    }
                    consumed += 1;
                }
                ComposedMachinePhase::Local
            }
            ComposedByteEvent::Return {
                caller,
                arguments,
                value,
            } => {
                if expected.is_some() {
                    return Err(bad());
                }
                let a = stack.last().ok_or_else(bad)?;
                if *caller != a.caller
                    || *arguments != a.arguments
                    || arguments.iter().any(|a| !valid_snapshot(graph, a))
                {
                    return Err(bad());
                }
                match (meta.abi, value, caller) {
                    (ComposedMachineAbi::EntryU8, ComposedByteReturn::Copy(v), None)
                        if stack.len() == 1
                            && step.live.is_empty()
                            && graph.layout(v.shape).is_some_and(|l| l.ty() == &Ty::U8)
                            && v.bytes == [status] => {}
                    (
                        ComposedMachineAbi::FreshOwner { shape }
                        | ComposedMachineAbi::TakeReturnOwner { shape, .. },
                        ComposedByteReturn::Owner(v),
                        Some(caller),
                    ) => {
                        if !valid_snapshot(graph, v)
                            || usize::from(shape) != v.shape
                            || meta.return_owner_local(at).map(usize::from) != Some(v.local)
                            || !step
                                .live
                                .iter()
                                .any(|s| s.activation == a.id && s.owner == *v)
                        {
                            return Err(bad());
                        }
                        if matches!(meta.abi, ComposedMachineAbi::TakeReturnOwner { .. })
                            && !matches!(arguments.as_slice(),[arg] if arg.identity==v.identity && arg.shape==v.shape)
                        {
                            return Err(bad());
                        }
                        let parent = frames
                            .get(caller.function)
                            .and_then(|f| f.call(dynamic_site(*caller).ok()?))
                            .ok_or_else(bad)?;
                        pending = Some(Pending::Resume {
                            site: *caller,
                            activation: a.id,
                            dest: parent.dest,
                            value: v.clone(),
                        });
                    }
                    _ => return Err(bad()),
                }
                pop = true;
                ComposedMachinePhase::Return
            }
            ComposedByteEvent::Resume {
                callee_activation,
                dest,
                owner,
            } => {
                let Some(Pending::Resume {
                    site,
                    activation,
                    dest: d,
                    value,
                }) = expected
                else {
                    return Err(bad());
                };
                if site != step.site
                    || activation != *callee_activation
                    || usize::from(d) != *dest
                    || owner.local != *dest
                    || !same_value(owner, &value)
                    || !step
                        .live
                        .iter()
                        .any(|s| s.activation == site.activation && s.owner == *owner)
                {
                    return Err(bad());
                }
                ComposedMachinePhase::Resume
            }
            ComposedByteEvent::TextLen { .. }
            | ComposedByteEvent::TextAt { .. }
            | ComposedByteEvent::TextAppend { .. }
            | ComposedByteEvent::TextConversion { .. }
            | ComposedByteEvent::TextDrop { .. }
            | ComposedByteEvent::ScopedEnter { .. }
            | ComposedByteEvent::ScopedCall { .. }
            | ComposedByteEvent::ScopedReturn { .. }
            | ComposedByteEvent::ScopedResume { .. }
            | ComposedByteEvent::LoanStart { .. }
            | ComposedByteEvent::LoanEnd { .. } => return Err(bad()),
            ComposedByteEvent::Mutation(event) => {
                if expected.is_some() || !graph.allows_mutation() {
                    return Err(bad());
                }
                let m = meta.mutation(at).ok_or_else(bad)?;
                let target = validate_mutation(graph, m, event, step.site, prior, &step.live)
                    .ok_or_else(bad)?;
                mutation_path = Some((step.site.function, step.site.activation, target));
                mutation_marker = true;
                // Mutation has its own outcome-qualified marker value, not
                // an ordinary Local marker, and never grants native admission.
                ComposedMachinePhase::Local
            }
        };
        let a = stack.last().ok_or_else(bad)?;
        if a.function != step.site.function
            || a.id != step.site.activation
            || (!mutation_marker && meta.marker(at, phase).is_none())
            || step.live.len() > ir::MAX_LIVE_OWNERS
        {
            return Err(bad());
        }
        let mut ids = BTreeSet::new();
        let mut roles = BTreeSet::new();
        for live in &step.live {
            if !stack
                .iter()
                .any(|a| a.id == live.activation && a.function == live.function)
                || !ids.insert(live.owner.identity)
                || !roles.insert((live.activation, live.owner.local))
                || owner_shape(&frames[live.function], live.owner.local) != Some(live.owner.shape)
                || !valid_snapshot(graph, &live.owner)
            {
                return Err(bad());
            }
        }
        prior = &step.live;
        if pop {
            stack.pop();
        }
    }
    if !stack.is_empty()
        || pending.is_some()
        || mutation_path.is_some()
        || next == 0
        || consumed != report.responses_consumed
    {
        return Err(bad());
    }
    Ok(())
}

fn prepare_metadata(graph: Graph<'_>) -> Result<(Vec<ComposedMachineFrame>, u32, Bound)> {
    if graph.max_growth_responses() > MAX_GROWTH || graph.trace_bound() > MAX_EVENTS {
        return Err(E::Bounds);
    }
    let module = graph.verified_module().module();
    narrow(module.shapes.len())?;
    narrow(module.functions.len())?;
    let abis = (0..module.functions.len())
        .map(|function| abi(graph, function))
        .collect::<Result<Vec<_>>>()?;
    let mut next = 0;
    let frames = (0..module.functions.len())
        .map(|f| prepare_frame(graph, &abis, f, &mut next))
        .collect::<Result<Vec<_>>>()?;
    let explicit_stack_bound = frames
        .iter()
        .try_fold(0u32, |sum, f| sum.checked_add(f.explicit_frame_bytes()))
        .filter(|n| *n <= MAX_FRAME)
        .ok_or(E::Bounds)?;
    // Bound all stored metadata independently of the expanded reachable trace;
    // neither unreachable data nor mutually exclusive branches bypass it.
    let static_events = frames
        .iter()
        .try_fold(0usize, |sum, f| {
            f.costs
                .iter()
                .try_fold(sum.checked_add(2)?, |s, c| s.checked_add(*c))
        })
        .ok_or(E::Bounds)?;
    if static_events > MAX_EVENTS {
        return Err(E::Bounds);
    }
    let mut memo = vec![None; frames.len()];
    for function in 0..frames.len() {
        expanded_bound(graph, &frames, function, &mut memo, &mut BTreeSet::new())?;
    }
    let bound = memo[graph.entry()].ok_or(E::Bounds)?;
    // All complete binary schedules, including the sole [] history if K=0.
    for mask in 0..(1usize << graph.max_growth_responses()) {
        let responses = (0..graph.max_growth_responses())
            .map(|i| {
                if mask & (1 << i) == 0 {
                    R::Denied
                } else {
                    R::Available
                }
            })
            .collect::<Vec<_>>();
        validate_history(graph, &frames, bound, mask, &responses)?;
    }
    Ok((frames, explicit_stack_bound, bound))
}

pub fn prepare_composed_typed_machine_layout<'a>(
    graph: &'a PreparedComposedByteGraph<'a>,
) -> Result<PreparedComposedTypedMachineLayout<'a>> {
    let (frames, explicit_stack_bound, bound) = prepare_metadata(Graph::Vector(graph))?;
    Ok(PreparedComposedTypedMachineLayout {
        graph,
        frames,
        explicit_stack_bound,
        event_bound: bound.events,
        max_depth: bound.depth,
        max_activations: bound.activations,
    })
}

pub fn prepare_composed_mutation_machine_layout<'a>(
    graph: &'a PreparedComposedMutationGraph<'a>,
) -> Result<PreparedComposedMutationMachineLayout<'a>> {
    let (frames, explicit_stack_bound, bound) = prepare_metadata(Graph::Mutation(graph))?;
    Ok(PreparedComposedMutationMachineLayout {
        graph,
        frames,
        explicit_stack_bound,
        bound,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn composed_mutation_history_rejects_forged_old_payload_peer_and_role() {
        let source = include_str!("../tests/fixtures/composed_mixed_mutation.rb");
        let module = ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
        let checked = crate::verify_sequence_module(&module).unwrap();
        let graph = crate::prepare_composed_mutation_graph(&checked).unwrap();
        let plan = prepare_composed_mutation_machine_layout(&graph).unwrap();
        let report = evaluate_composed_mutation_graph(&graph, &[R::Available; 3]);
        let i = report
            .steps
            .iter()
            .position(|s| {
                matches!(
                    s.event,
                    ComposedByteEvent::Mutation(ByteMutationEvent::TryReplace { old: Some(_), .. })
                )
            })
            .unwrap();
        let original = &report.steps[i];
        let prior = &report.steps[i - 1].live;
        let meta = plan.frames()[original.site.function]
            .mutation(dynamic_site(original.site).unwrap())
            .unwrap();
        assert_eq!(
            validate_mutation(
                Graph::Mutation(&graph),
                meta,
                &match &original.event {
                    ComposedByteEvent::Mutation(e) => e.clone(),
                    _ => unreachable!(),
                },
                original.site,
                prior,
                &original.live
            ),
            Some(usize::from(meta.exit.some_block))
        );
        let ComposedByteEvent::Mutation(ref event) = original.event else {
            unreachable!()
        };
        let mut bad = event.clone();
        let ByteMutationEvent::TryReplace {
            old: Some(payload), ..
        } = &mut bad
        else {
            unreachable!()
        };
        payload.bytes[0] ^= 1;
        assert!(
            validate_mutation(
                Graph::Mutation(&graph),
                meta,
                &bad,
                original.site,
                prior,
                &original.live
            )
            .is_none()
        );
        let mut changed = original.live.clone();
        let peer = changed
            .iter_mut()
            .find(|o| o.activation != original.site.activation)
            .unwrap();
        peer.owner.initialized[0] ^= 1;
        assert!(
            validate_mutation(
                Graph::Mutation(&graph),
                meta,
                event,
                original.site,
                prior,
                &changed
            )
            .is_none()
        );
        let mut forged = event.clone();
        let ByteMutationEvent::TryReplace { dest, .. } = &mut forged else {
            unreachable!()
        };
        *dest += 1;
        assert!(
            validate_mutation(
                Graph::Mutation(&graph),
                meta,
                &forged,
                original.site,
                prior,
                &original.live
            )
            .is_none()
        );
    }

    #[test]
    fn expanded_metadata_rejects_each_exceeded_bound() {
        let full = Bound {
            events: 4096,
            depth: 8,
            activations: 4096,
        };
        assert!(checked_bound(full).is_ok());
        assert!(
            checked_bound(Bound {
                events: 4097,
                ..full
            })
            .is_err()
        );
        assert!(checked_bound(Bound { depth: 9, ..full }).is_err());
        assert!(
            checked_bound(Bound {
                activations: 4097,
                ..full
            })
            .is_err()
        );
        assert!(
            TypedMachineSlot::at(
                TypedMachineRole::Owner {
                    shape: 0,
                    mutable: false
                },
                1,
                8
            )
            .is_none()
        );
        assert!(
            TypedMachineSlot::at(
                TypedMachineRole::Owner {
                    shape: 0,
                    mutable: false
                },
                u32::MAX - 7,
                8
            )
            .is_none()
        );
    }
}
