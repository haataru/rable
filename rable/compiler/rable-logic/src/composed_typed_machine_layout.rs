//! Evidence-only machine preparation for the closed composed owner graph.
//! No addresses, symbols, machine instructions, code emission or executable
//! admission. Relative role cells and phase markers describe obligations for
//! an independent future decoder, not evidence that any actual frame exists.
use crate::{
    ByteSequenceInstruction as Op, ByteSequenceOperand, ComposedByteCompletion, ComposedByteEvent,
    ComposedByteExit, ComposedByteInstruction, ComposedByteReturn, PreparedComposedByteGraph,
    SequenceModuleSite, TypedByteOwnerSnapshot, TypedMachineRole, TypedMachineSlot,
    evaluate_composed_byte_graph,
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
    // Per-block local event cost excluding nested call expansions.
    costs: Vec<usize>,
}
impl ComposedMachineFrame {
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
fn abi(graph: &PreparedComposedByteGraph<'_>, function: usize) -> Result<ComposedMachineAbi> {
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
    *next = next.checked_add(1).ok_or(E::Bounds)?;
    if *next > MAX_EVENTS
        || frame
            .markers
            .insert(
                (site, phase),
                ComposedMachineMarker {
                    site,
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
fn literal(
    graph: &PreparedComposedByteGraph<'_>,
    value: &ByteSequenceOperand,
    at: ComposedMachineSite,
) -> Result<u64> {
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
    graph: &PreparedComposedByteGraph<'_>,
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
    graph: &PreparedComposedByteGraph<'_>,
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
fn prepare_frame(
    graph: &PreparedComposedByteGraph<'_>,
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
        costs: Vec::new(),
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
        match b.exit {
            ComposedByteExit::ReturnOwner(local) => {
                let shape = owner_shape(&frame, local).ok_or(E::BadSite(at))?;
                match frame.abi {
                    ComposedMachineAbi::FreshOwner { shape: s }
                    | ComposedMachineAbi::TakeReturnOwner { shape: s, .. }
                        if usize::from(s) == shape => {}
                    _ => return Err(E::BadSite(at)),
                }
                frame.returns.insert(at, narrow(local)?);
                add_marker(&mut frame, at, ComposedMachinePhase::Return, next)?;
            }
            ComposedByteExit::ReturnScalar(_) => {
                if frame.abi != ComposedMachineAbi::EntryU8 {
                    return Err(E::BadSite(at));
                }
                add_marker(&mut frame, at, ComposedMachinePhase::Return, next)?;
            }
            ComposedByteExit::TryFromUtf8 { .. }
            | ComposedByteExit::ReturnUnit
            | ComposedByteExit::Mutation(_) => {
                return Err(E::BadSite(at));
            }
            ComposedByteExit::Goto(_) | ComposedByteExit::Branch { .. } => (),
        }
        if cost > MAX_EVENTS {
            return Err(E::Bounds);
        }
        frame.costs.push(cost);
    }
    Ok(frame)
}

#[derive(Clone, Copy, Default)]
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
    graph: &PreparedComposedByteGraph<'_>,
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
        let next = match b.exit {
            ComposedByteExit::Goto(n) => [Some(n), None],
            ComposedByteExit::Branch {
                then_block,
                else_block,
                ..
            } => [Some(then_block), Some(else_block)],
            ComposedByteExit::ReturnScalar(_) | ComposedByteExit::ReturnOwner(_) => [None, None],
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
fn valid_snapshot(
    plan: &PreparedComposedTypedMachineLayout<'_>,
    snapshot: &TypedByteOwnerSnapshot,
) -> bool {
    let Some(layout) = plan.graph.layout(snapshot.shape) else {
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
fn validate_history(
    plan: &PreparedComposedTypedMachineLayout<'_>,
    mask: usize,
    responses: &[R],
) -> Result<()> {
    let bad = || E::BadHistory(mask);
    let report = evaluate_composed_byte_graph(plan.graph, responses);
    let ComposedByteCompletion::Returned(status) = report.completion else {
        return Err(bad());
    };
    if !report.live.is_empty()
        || report.steps.len() > plan.event_bound
        || report.responses_consumed + report.unused_responses != responses.len()
    {
        return Err(bad());
    }
    let mut stack = Vec::<Activation>::new();
    let mut pending = None;
    let mut next = 0usize;
    let mut consumed = 0usize;
    for step in &report.steps {
        let at = dynamic_site(step.site)?;
        let meta = plan.frames.get(step.site.function).ok_or_else(bad)?;
        let expected = pending.take();
        let mut pop = false;
        let phase = match &step.event {
            ComposedByteEvent::Enter { caller, arguments } => {
                if arguments.iter().any(|a| !valid_snapshot(plan, a)) {
                    return Err(bad());
                }
                if step.site.activation != next
                    || stack.iter().any(|a| a.function == step.site.function)
                {
                    return Err(bad());
                }
                match expected {
                    None if next == 0
                        && step.site.function == plan.graph.entry()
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
                if next > plan.max_activations || stack.len() > plan.max_depth {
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
                if expected.is_some() || arguments.iter().any(|a| !valid_snapshot(plan, a)) {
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
                    || arguments.iter().any(|a| !valid_snapshot(plan, a))
                {
                    return Err(bad());
                }
                match (meta.abi, value, caller) {
                    (ComposedMachineAbi::EntryU8, ComposedByteReturn::Copy(v), None)
                        if stack.len() == 1
                            && step.live.is_empty()
                            && plan
                                .graph
                                .layout(v.shape)
                                .is_some_and(|l| l.ty() == &Ty::U8)
                            && v.bytes == [status] => {}
                    (
                        ComposedMachineAbi::FreshOwner { shape }
                        | ComposedMachineAbi::TakeReturnOwner { shape, .. },
                        ComposedByteReturn::Owner(v),
                        Some(caller),
                    ) => {
                        if !valid_snapshot(plan, v)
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
                        let parent = plan
                            .frames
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
            | ComposedByteEvent::LoanEnd { .. }
            | ComposedByteEvent::Mutation(_) => return Err(bad()),
        };
        let a = stack.last().ok_or_else(bad)?;
        if a.function != step.site.function
            || a.id != step.site.activation
            || meta.marker(at, phase).is_none()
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
                || owner_shape(&plan.frames[live.function], live.owner.local)
                    != Some(live.owner.shape)
                || !valid_snapshot(plan, &live.owner)
            {
                return Err(bad());
            }
        }
        if pop {
            stack.pop();
        }
    }
    if !stack.is_empty() || pending.is_some() || next == 0 || consumed != report.responses_consumed
    {
        return Err(bad());
    }
    Ok(())
}

pub fn prepare_composed_typed_machine_layout<'a>(
    graph: &'a PreparedComposedByteGraph<'a>,
) -> Result<PreparedComposedTypedMachineLayout<'a>> {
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
    let plan = PreparedComposedTypedMachineLayout {
        graph,
        frames,
        explicit_stack_bound,
        event_bound: bound.events,
        max_depth: bound.depth,
        max_activations: bound.activations,
    };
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
        validate_history(&plan, mask, &responses)?;
    }
    Ok(plan)
}

#[cfg(test)]
mod tests {
    use super::*;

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
