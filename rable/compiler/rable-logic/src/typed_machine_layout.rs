//! Evidence-only preflight for a future private, test-only typed-byte
//! machine consumer. This does not emit code, allocate machine memory,
//! certify a native result or grant public executable admission.
use crate::{
    ByteSequenceCompletion, ByteSequenceEvent, ByteSequenceExit, ByteSequenceInstruction,
    ByteSequenceOperand, PreparedByteSequenceGraph, SequenceByteSnapshot, SequenceSite,
    evaluate_byte_sequence_graph,
};
use rable_mir::owned_sequence::{LocalKind, ShapeId};
use rable_mir::{BlockId, Ty};
use rable_semantics::resource_reference::ReserveResponse;
use std::{collections::BTreeSet, ops::Range};

const CAPACITY_LIMIT: u64 = 64;
const OWNER_LIMIT: usize = 4;
const GROWTH_LIMIT: usize = 3;
const FRAME_LIMIT: u32 = 4096;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TypedMachineRole {
    Copy { shape: ShapeId, mutable: bool },
    Owner { shape: ShapeId, mutable: bool },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TypedMachineSlot {
    role: TypedMachineRole,
    offset: u32,
    width: u32,
    reserved_width: u32,
}

/// Common relative role geometry. This is not a machine address/ABI and
/// cannot grant owner authority or erase flavor from a consumer's role.
pub(crate) fn aligned_role_geometry(offset: u32, width: u32) -> Option<(u32, u32)> {
    if width == 0 || !offset.is_multiple_of(8) {
        return None;
    }
    let reserved = width.checked_add(7)? & !7;
    Some((reserved, offset.checked_add(reserved)?))
}

impl TypedMachineSlot {
    pub(crate) fn at(role: TypedMachineRole, offset: u32, width: u32) -> Option<Self> {
        let reserved_width = width.checked_add(7)? & !7;
        if width == 0 || !offset.is_multiple_of(8) {
            return None;
        }
        offset.checked_add(reserved_width)?;
        Some(Self {
            role,
            offset,
            width,
            reserved_width,
        })
    }
    pub fn role(&self) -> TypedMachineRole {
        self.role
    }
    /// Offset relative to the single explicit stack slot, not a raw address.
    pub fn offset(&self) -> u32 {
        self.offset
    }
    /// Active value bytes; an owner occupies one 8-byte private role cell.
    pub fn width(&self) -> u32 {
        self.width
    }
    /// Stack alignment padding is not an initialized source value.
    pub fn reserved_width(&self) -> u32 {
        self.reserved_width
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TypedMachineLayoutError {
    UnsupportedShape(ShapeId),
    UnsupportedLoan,
    UnsupportedText,
    FrameLimit,
    InvalidSchedule,
    UnsupportedOperand(SequenceSite),
    OutsideByteProfile(SequenceSite),
    IncompleteSchedule(u8),
    InvalidObservation(u8),
}

/// Immutable role and site metadata, tied to the exact already prepared
/// graph. Consumers must still check any actual compiled frame/observations.
#[derive(Debug)]
pub struct PreparedTypedMachineLayout<'a> {
    graph: &'a PreparedByteSequenceGraph<'a>,
    slots: Vec<TypedMachineSlot>,
    frame_bytes: u32,
    schedule: Vec<BlockId>,
    reserves: Vec<Vec<Option<u64>>>,
    reads: Vec<Vec<Option<Range<u64>>>>,
    max_growth_responses: usize,
}

impl PreparedTypedMachineLayout<'_> {
    pub fn graph(&self) -> &PreparedByteSequenceGraph<'_> {
        self.graph
    }
    /// Indexed by the exact source LocalId. Every slot starts 8-aligned;
    /// the semantic active bytes need not equal the reserved stack extent.
    pub fn slots(&self) -> &[TypedMachineSlot] {
        &self.slots
    }
    pub fn frame_bytes(&self) -> u32 {
        self.frame_bytes
    }
    /// Canonical entry-reachable topological order, with all dead stored
    /// instructions checked separately before any future emission.
    pub fn schedule(&self) -> &[BlockId] {
        &self.schedule
    }
    pub fn reserve_byte_target(&self, block: BlockId, op: usize) -> Option<u64> {
        self.reserves.get(block)?.get(op).copied().flatten()
    }
    /// Checked extent within the storage profile, not an initialization
    /// proof for an arbitrary machine state. Actual reads must check length.
    pub fn read_byte_range(&self, block: BlockId, op: usize) -> Option<Range<u64>> {
        self.reads.get(block)?.get(op)?.clone()
    }
    pub fn max_growth_responses(&self) -> usize {
        self.max_growth_responses
    }
    pub fn capacity_limit(&self) -> u64 {
        CAPACITY_LIMIT
    }
}

type R<T> = Result<T, TypedMachineLayoutError>;

fn successors(exit: &ByteSequenceExit) -> [Option<BlockId>; 2] {
    match exit {
        ByteSequenceExit::Goto(next) => [Some(*next), None],
        ByteSequenceExit::Branch {
            then_block,
            else_block,
            ..
        } => [Some(*then_block), Some(*else_block)],
        ByteSequenceExit::Return(_) => [None, None],
    }
}

fn schedule(graph: &PreparedByteSequenceGraph<'_>) -> R<Vec<BlockId>> {
    let mut incoming = vec![0usize; graph.blocks().len()];
    let mut reachable = vec![false; incoming.len()];
    *reachable
        .get_mut(graph.entry())
        .ok_or(TypedMachineLayoutError::InvalidSchedule)? = true;
    for block in graph.blocks() {
        for successor in successors(&block.exit).into_iter().flatten() {
            let count = incoming
                .get_mut(successor)
                .ok_or(TypedMachineLayoutError::InvalidSchedule)?;
            *count = count
                .checked_add(1)
                .ok_or(TypedMachineLayoutError::InvalidSchedule)?;
        }
    }
    let mut ready: BTreeSet<_> = incoming
        .iter()
        .enumerate()
        .filter_map(|(id, count)| (*count == 0).then_some(id))
        .collect();
    let mut ordered = Vec::new();
    let mut visited = 0;
    while let Some(id) = ready.pop_first() {
        visited += 1;
        if reachable[id] {
            ordered.push(id);
        }
        for next in successors(&graph.blocks()[id].exit).into_iter().flatten() {
            if reachable[id] {
                reachable[next] = true;
            }
            incoming[next] = incoming[next]
                .checked_sub(1)
                .ok_or(TypedMachineLayoutError::InvalidSchedule)?;
            if incoming[next] == 0 {
                ready.insert(next);
            }
        }
    }
    if visited != graph.blocks().len() || ordered.first() != Some(&graph.entry()) {
        return Err(TypedMachineLayoutError::InvalidSchedule);
    }
    Ok(ordered)
}

fn literal_u64(
    graph: &PreparedByteSequenceGraph<'_>,
    operand: &ByteSequenceOperand,
    site: SequenceSite,
) -> R<u64> {
    let ByteSequenceOperand::Literal(value) = operand else {
        return Err(TypedMachineLayoutError::UnsupportedOperand(site));
    };
    if graph
        .prepared()
        .layout(value.shape)
        .map(|layout| layout.ty())
        != Some(&Ty::U64)
    {
        return Err(TypedMachineLayoutError::UnsupportedOperand(site));
    }
    Ok(u64::from_le_bytes(
        value
            .bytes
            .as_slice()
            .try_into()
            .map_err(|_| TypedMachineLayoutError::UnsupportedOperand(site))?,
    ))
}

fn bounded_snapshot(snapshot: &SequenceByteSnapshot) -> bool {
    snapshot.byte_capacity <= CAPACITY_LIMIT
        && snapshot.initialized.len() as u64 <= snapshot.byte_capacity
}

pub fn prepare_typed_machine_layout<'a>(
    graph: &'a PreparedByteSequenceGraph<'a>,
) -> R<PreparedTypedMachineLayout<'a>> {
    use TypedMachineLayoutError as E;
    let module = graph.prepared().verified_module().module();
    let mut frame_bytes = 0u32;
    let mut slots = Vec::new();
    // Validate the entire catalog, including otherwise unused shapes, so
    // the stack and observer bounds cannot be bypassed by dead metadata.
    for shape in 0..module.shapes.len() {
        let layout = graph
            .prepared()
            .layout(shape)
            .ok_or(E::UnsupportedShape(shape))?;
        if layout.stride() == 0 || layout.stride() > CAPACITY_LIMIT {
            return Err(E::UnsupportedShape(shape));
        }
    }
    for local in &module.functions[module.entry].locals {
        let (role, width) = match local.kind {
            LocalKind::Value(shape) => (
                TypedMachineRole::Copy {
                    shape,
                    mutable: local.mutable,
                },
                graph
                    .prepared()
                    .layout(shape)
                    .ok_or(E::UnsupportedShape(shape))?
                    .stride() as u32,
            ),
            LocalKind::Shared(_) | LocalKind::Exclusive(_) => return Err(E::UnsupportedLoan),
            LocalKind::Owner(owner)
                if owner.flavor == rable_mir::owned_sequence::OwnerFlavor::Vector =>
            {
                (
                    TypedMachineRole::Owner {
                        shape: owner.shape,
                        mutable: local.mutable,
                    },
                    8,
                )
            }
            LocalKind::Owner(_) => return Err(E::UnsupportedText),
        };
        let offset = frame_bytes;
        let (reserved_width, end) = aligned_role_geometry(offset, width).ok_or(E::FrameLimit)?;
        frame_bytes = end;
        if frame_bytes > FRAME_LIMIT {
            return Err(E::FrameLimit);
        }
        slots.push(TypedMachineSlot {
            role,
            offset,
            width,
            reserved_width,
        });
    }
    if frame_bytes == 0 {
        return Err(E::FrameLimit);
    }

    let order = schedule(graph)?;
    let mut reserves = Vec::with_capacity(graph.blocks().len());
    let mut reads = Vec::with_capacity(graph.blocks().len());
    // This profile deliberately supports constant element counts and indices
    // only. A capacity/layout check does not imply an initialized read.
    for (block, body) in graph.blocks().iter().enumerate() {
        let mut reserve_sites = vec![None; body.instructions.len()];
        let mut read_sites = vec![None; body.instructions.len()];
        for (op, instruction) in body.instructions.iter().enumerate() {
            let site = SequenceSite {
                block,
                op: Some(op),
            };
            let (owner, operand, read) = match instruction {
                ByteSequenceInstruction::Reserve { owner, target, .. } => (*owner, target, false),
                ByteSequenceInstruction::At { owner, index, .. } => (*owner, index, true),
                ByteSequenceInstruction::Copy { .. }
                | ByteSequenceInstruction::Project { .. }
                | ByteSequenceInstruction::Empty { .. }
                | ByteSequenceInstruction::Push { .. }
                | ByteSequenceInstruction::Len { .. }
                | ByteSequenceInstruction::Move { .. }
                | ByteSequenceInstruction::Drop { .. } => continue,
            };
            let Some(TypedMachineRole::Owner { shape, .. }) =
                slots.get(owner).map(TypedMachineSlot::role)
            else {
                return Err(E::UnsupportedOperand(site));
            };
            let layout = graph
                .prepared()
                .layout(shape)
                .ok_or(E::UnsupportedShape(shape))?;
            let count = literal_u64(graph, operand, site)?;
            let start = layout
                .byte_count(count)
                .filter(|bytes| *bytes <= CAPACITY_LIMIT)
                .ok_or(E::OutsideByteProfile(site))?;
            if read {
                let end = count
                    .checked_add(1)
                    .and_then(|n| layout.byte_count(n))
                    .filter(|end| *end <= CAPACITY_LIMIT)
                    .ok_or(E::OutsideByteProfile(site))?;
                read_sites[op] = Some(start..end);
            } else {
                reserve_sites[op] = Some(start);
            }
        }
        reserves.push(reserve_sites);
        reads.push(read_sites);
    }

    // Independent byte evaluation, exhaustive over every binary response
    // history of length <=3 (supplied as full length-three schedules).
    // Requiring ordinary completion on every schedule rules out a fourth
    // positive growth request; no-op reserve does not consume any response.
    let mut max_growth_responses = 0;
    for mask in 0u8..8 {
        let responses = std::array::from_fn::<_, GROWTH_LIMIT, _>(|i| {
            if mask & (1 << i) == 0 {
                ReserveResponse::Denied
            } else {
                ReserveResponse::Available
            }
        });
        let observation = evaluate_byte_sequence_graph(graph, &responses);
        if !matches!(observation.completion, ByteSequenceCompletion::Returned(_)) {
            return Err(E::IncompleteSchedule(mask));
        }
        if !observation.live.is_empty()
            || observation.responses_consumed > GROWTH_LIMIT
            || observation.responses_consumed + observation.unused_responses != GROWTH_LIMIT
        {
            return Err(E::InvalidObservation(mask));
        }
        let observed_responses: Vec<_> = observation
            .steps
            .iter()
            .filter_map(|step| match &step.event {
                ByteSequenceEvent::Reserve { response, .. } => *response,
                _ => None,
            })
            .collect();
        let observed_growth = observed_responses.len();
        if observed_growth != observation.responses_consumed || responses.get(..observed_growth) != Some(observed_responses.as_slice()) || observation.steps.iter().any(|step| {
            step.live.len() > OWNER_LIMIT || !step.live.iter().all(bounded_snapshot)
                || matches!(&step.event, ByteSequenceEvent::Drop { retired } if !bounded_snapshot(retired))
        }) {
            return Err(E::InvalidObservation(mask));
        }
        max_growth_responses = max_growth_responses.max(observed_growth);
    }
    Ok(PreparedTypedMachineLayout {
        graph,
        slots,
        frame_bytes,
        schedule: order,
        reserves,
        reads,
        max_growth_responses,
    })
}
