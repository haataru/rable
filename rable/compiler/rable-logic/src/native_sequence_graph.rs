//! Closed, proof-bound structural byte plan and independent mathematical
//! execution. No native instructions, host calls, or executable admission.
use crate::{
    NativeSequenceLayout, NativeSequenceLayoutError, PreparedNativeSequence,
    SequenceByteError as Error, SequenceByteSnapshot, SequenceByteTransactions, SequenceSite,
    VerifiedSequenceModule,
};
use rable_mir::owned_sequence::{self as ir, Exit, LocalKind, Op, Operand, ShapeId};
use rable_mir::{BlockId, LocalId, Ty};
use rable_semantics::resource_reference::ReserveResponse;

const MAX_TRACE_BYTE_WORK: usize = 1_048_576;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackedSequenceCopy {
    pub shape: ShapeId,
    pub bytes: Vec<u8>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ByteSequenceOperand {
    Local(LocalId),
    Literal(PackedSequenceCopy),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ByteSequenceInstruction {
    Copy {
        dest: LocalId,
        value: ByteSequenceOperand,
    },
    Project {
        source: LocalId,
        field: usize,
        dest: LocalId,
        start: usize,
        end: usize,
    },
    Empty {
        owner: LocalId,
    },
    Reserve {
        owner: LocalId,
        target: ByteSequenceOperand,
        success: LocalId,
    },
    Push {
        owner: LocalId,
        value: ByteSequenceOperand,
        success: LocalId,
    },
    At {
        owner: LocalId,
        index: ByteSequenceOperand,
        dest: LocalId,
    },
    Len {
        owner: LocalId,
        dest: LocalId,
    },
    Move {
        source: LocalId,
        dest: LocalId,
    },
    Drop {
        owner: LocalId,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ByteSequenceExit {
    Goto(BlockId),
    Branch {
        condition: ByteSequenceOperand,
        then_block: BlockId,
        else_block: BlockId,
    },
    Return(ByteSequenceOperand),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ByteSequenceBlock {
    pub instructions: Vec<ByteSequenceInstruction>,
    pub exit: ByteSequenceExit,
}

/// No constructor takes external instructions or a supplied proof result.
/// Block and instruction indices retain exact source sites, including dead
/// blocks (which are checked but never made reachable by the evaluator).
#[derive(Debug)]
pub struct PreparedByteSequenceGraph<'a> {
    prepared: &'a PreparedNativeSequence<'a>,
    blocks: Vec<ByteSequenceBlock>,
    entry: BlockId,
}

impl PreparedByteSequenceGraph<'_> {
    pub fn prepared(&self) -> &PreparedNativeSequence<'_> {
        self.prepared
    }
    pub fn blocks(&self) -> &[ByteSequenceBlock] {
        &self.blocks
    }
    pub fn entry(&self) -> BlockId {
        self.entry
    }
}

type R<T> = Result<T, Error>;

pub(crate) fn lower_byte_operand(
    prepared: &impl crate::native_sequence_transactions::ByteOwnerLayouts,
    operand: &Operand,
) -> R<ByteSequenceOperand> {
    Ok(match operand {
        Operand::Local(local) => ByteSequenceOperand::Local(*local),
        Operand::Literal { shape, value } => ByteSequenceOperand::Literal(PackedSequenceCopy {
            shape: *shape,
            bytes: prepared
                .layout(*shape)
                .ok_or(Error::WrongType)?
                .encode_copy_bytes(value)
                .ok_or(Error::WrongType)?,
        }),
    })
}

pub(crate) fn lower_byte_local_instruction(
    prepared: &impl crate::native_sequence_transactions::ByteOwnerLayouts,
    locals: &[ir::LocalDecl],
    op: &Op,
) -> R<ByteSequenceInstruction> {
    let owner_role = |local: LocalId, write: bool| -> R<ShapeId> {
        let local = locals.get(local).ok_or(Error::WrongRole)?;
        if write && !local.mutable {
            return Err(Error::WrongRole);
        }
        crate::native_sequence_layout::vector_owner_shape(local.kind).ok_or(Error::WrongRole)
    };
    let access_role = |id: LocalId, write: bool| -> R<ShapeId> {
        if prepared.allows_loans()
            && let Some((mode, shape)) = locals.get(id).ok_or(Error::WrongRole)?.kind.loan()
        {
            if write && mode != ir::LoanMode::Exclusive {
                return Err(Error::WrongRole);
            }
            return Ok(shape);
        }
        owner_role(id, write)
    };
    Ok(match *op {
        Op::Copy { dest, ref value } => ByteSequenceInstruction::Copy {
            dest,
            value: lower_byte_operand(prepared, value)?,
        },
        Op::Project {
            source,
            field,
            dest,
        } => {
            let LocalKind::Value(shape) = locals.get(source).ok_or(Error::WrongRole)?.kind else {
                return Err(Error::WrongRole);
            };
            let LocalKind::Value(target) = locals.get(dest).ok_or(Error::WrongRole)?.kind else {
                return Err(Error::WrongRole);
            };
            let layout = prepared.layout(shape).ok_or(Error::WrongType)?;
            let leaf = layout
                .leaves()
                .get(field)
                .filter(|leaf| leaf.field() == Some(field))
                .ok_or(Error::WrongType)?;
            if prepared.layout(target).ok_or(Error::WrongType)?.ty() != leaf.ty() {
                return Err(Error::WrongType);
            }
            let end = leaf
                .offset()
                .checked_add(leaf.width())
                .ok_or(Error::Limit)?;
            if end > layout.stride() {
                return Err(Error::Invariant);
            }
            ByteSequenceInstruction::Project {
                source,
                field,
                dest,
                start: leaf.offset() as usize,
                end: end as usize,
            }
        }
        Op::Empty { owner } => {
            owner_role(owner, false)?;
            ByteSequenceInstruction::Empty { owner }
        }
        Op::ReserveTo {
            owner,
            ref target,
            success,
        } => {
            access_role(owner, true)?;
            ByteSequenceInstruction::Reserve {
                owner,
                target: lower_byte_operand(prepared, target)?,
                success,
            }
        }
        Op::Push {
            owner,
            ref value,
            success,
        } => {
            access_role(owner, true)?;
            ByteSequenceInstruction::Push {
                owner,
                value: lower_byte_operand(prepared, value)?,
                success,
            }
        }
        Op::At {
            owner,
            ref index,
            dest,
        } => {
            access_role(owner, false)?;
            ByteSequenceInstruction::At {
                owner,
                index: lower_byte_operand(prepared, index)?,
                dest,
            }
        }
        Op::Len { owner, dest } => {
            access_role(owner, false)?;
            ByteSequenceInstruction::Len { owner, dest }
        }
        Op::Move { source, dest } => {
            if owner_role(source, false)? != owner_role(dest, false)? {
                return Err(Error::WrongType);
            }
            ByteSequenceInstruction::Move { source, dest }
        }
        Op::Drop { owner } => {
            owner_role(owner, false)?;
            ByteSequenceInstruction::Drop { owner }
        }
        Op::Call { .. }
        | Op::TextLen { .. }
        | Op::TextAt { .. }
        | Op::TextAppend { .. }
        | Op::IntoBytes { .. } => {
            return Err(Error::WrongRole);
        }
    })
}

pub fn lower_byte_sequence_graph<'a>(
    prepared: &'a PreparedNativeSequence<'a>,
) -> R<PreparedByteSequenceGraph<'a>> {
    let main = &prepared.verified_module().module().functions[0];
    if main.locals.iter().any(|local| {
        !matches!(local.kind, LocalKind::Value(_))
            && crate::native_sequence_layout::vector_owner_shape(local.kind).is_none()
    }) {
        return Err(Error::WrongRole);
    }
    let mut blocks = Vec::with_capacity(main.blocks.len());
    for block in &main.blocks {
        let mut instructions = Vec::with_capacity(block.ops.len());
        for op in &block.ops {
            instructions.push(lower_byte_local_instruction(prepared, &main.locals, op)?);
        }
        let exit = lower_ordinary_exit(prepared, &block.exit)?;
        blocks.push(ByteSequenceBlock { instructions, exit });
    }
    Ok(PreparedByteSequenceGraph {
        prepared,
        blocks,
        entry: main.entry,
    })
}

fn lower_ordinary_exit(prepared: &PreparedNativeSequence<'_>, exit: &Exit) -> R<ByteSequenceExit> {
    Ok(match exit {
        Exit::Goto(next) => ByteSequenceExit::Goto(*next),
        Exit::Branch {
            condition,
            then_block,
            else_block,
        } => ByteSequenceExit::Branch {
            condition: lower_byte_operand(prepared, condition)?,
            then_block: *then_block,
            else_block: *else_block,
        },
        Exit::Return(Some(value)) => ByteSequenceExit::Return(lower_byte_operand(prepared, value)?),
        Exit::Return(None)
        | Exit::ReturnOwner(_)
        | Exit::TryPop { .. }
        | Exit::TryReplace { .. }
        | Exit::TryFromUtf8 { .. } => return Err(Error::WrongRole),
    })
}

/// Separate, model-only mutation terminator. It is not a legacy return
/// marker: a future decoder must bind an explicit mutation exit site and
/// observe the complete Some/None transaction before selecting the branch.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ByteMutationExit {
    Ordinary(ByteSequenceExit),
    TryPop {
        owner: LocalId,
        dest: LocalId,
        some_block: BlockId,
        none_block: BlockId,
    },
    TryReplace {
        owner: LocalId,
        index: ByteSequenceOperand,
        value: ByteSequenceOperand,
        dest: LocalId,
        some_block: BlockId,
        none_block: BlockId,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ByteMutationBlock {
    pub instructions: Vec<ByteSequenceInstruction>,
    pub exit: ByteMutationExit,
}

#[derive(Debug, Eq, PartialEq)]
pub enum ByteMutationPreparationError {
    Layout(NativeSequenceLayoutError),
    Lowering { site: SequenceSite, error: Error },
    Bounds,
    IncompleteHistory(u8),
}

/// Internal shared representation. No public accessor produces this plan
/// or its native-shaped layout token. Each sealed wrapper fixes which
/// conditional operation was checked; neither widens legacy admission.
#[derive(Debug)]
struct PreparedByteMutationGraph<'a> {
    prepared: PreparedNativeSequence<'a>,
    blocks: Vec<ByteMutationBlock>,
    entry: BlockId,
    max_growth_responses: usize,
}

#[derive(Debug)]
pub struct PreparedByteReplaceGraph<'a> {
    inner: PreparedByteMutationGraph<'a>,
}
#[derive(Debug)]
pub struct PreparedBytePopGraph<'a> {
    inner: PreparedByteMutationGraph<'a>,
}
#[derive(Debug)]
pub struct PreparedByteMixedGraph<'a> {
    inner: PreparedByteMutationGraph<'a>,
}
macro_rules! mutation_plan_accessors {
    ($plan:ident) => {
        impl $plan<'_> {
            pub fn verified_module(&self) -> &VerifiedSequenceModule {
                self.inner.prepared.verified_module()
            }
            pub fn layout(&self, shape: ShapeId) -> Option<&NativeSequenceLayout<'_>> {
                self.inner.prepared.layout(shape)
            }
            pub fn blocks(&self) -> &[ByteMutationBlock] {
                &self.inner.blocks
            }
            pub fn entry(&self) -> BlockId {
                self.inner.entry
            }
            pub fn max_growth_responses(&self) -> usize {
                self.inner.max_growth_responses
            }
        }
    };
}
mutation_plan_accessors!(PreparedByteReplaceGraph);
mutation_plan_accessors!(PreparedBytePopGraph);
mutation_plan_accessors!(PreparedByteMixedGraph);

/// Check the same closed, flat nominal Copy layout with bounded mathematical
/// replacement. All stored sites, including dead sites, are checked. Only
/// constant reserve/ordinary read/replacement index operands are supported;
/// for replacement, the index is never scaled before checking membership in
/// the initialized prefix (including u64::MAX). All eight three-response
/// allocation schedules must complete; no recorded proof result is used to
/// fabricate a byte observation. No runtime, ABI, or native admission.
pub fn prepare_byte_replace_graph(
    verified: &VerifiedSequenceModule,
) -> Result<PreparedByteReplaceGraph<'_>, ByteMutationPreparationError> {
    prepare_mutation_graph(
        verified,
        crate::native_sequence_layout::OneFrameProfile::ReplaceModel,
    )
    .map(|inner| PreparedByteReplaceGraph { inner })
}

/// Independent one-frame Pop-only mathematical preparation. It preserves
/// the same bounded Copy layout, literal reserve/read limits and all-eight
/// growth histories, but still rejects TryReplace, calls, and all effects
/// beyond the existing mathematical allocation profile.
pub fn prepare_byte_pop_graph(
    verified: &VerifiedSequenceModule,
) -> Result<PreparedBytePopGraph<'_>, ByteMutationPreparationError> {
    prepare_mutation_graph(
        verified,
        crate::native_sequence_layout::OneFrameProfile::PopModel,
    )
    .map(|inner| PreparedBytePopGraph { inner })
}

/// Combined one-frame mathematical mutation profile, still isolated from native admission.
/// Require both stored operation kinds; keep the two historical one-kind profiles strict.
pub fn prepare_byte_mixed_graph(
    verified: &VerifiedSequenceModule,
) -> Result<PreparedByteMixedGraph<'_>, ByteMutationPreparationError> {
    let inner = prepare_mutation_graph(
        verified,
        crate::native_sequence_layout::OneFrameProfile::MixedModel,
    )?;
    if !inner
        .blocks
        .iter()
        .any(|b| matches!(b.exit, ByteMutationExit::TryPop { .. }))
        || !inner
            .blocks
            .iter()
            .any(|b| matches!(b.exit, ByteMutationExit::TryReplace { .. }))
    {
        return Err(ByteMutationPreparationError::Bounds);
    }
    Ok(PreparedByteMixedGraph { inner })
}

fn prepare_mutation_graph(
    verified: &VerifiedSequenceModule,
    profile: crate::native_sequence_layout::OneFrameProfile,
) -> Result<PreparedByteMutationGraph<'_>, ByteMutationPreparationError> {
    use ByteMutationPreparationError as E;
    const CAP: u64 = 64;
    const FRAME: usize = 4096;
    const GROWTH: usize = 3;
    let prepared = crate::native_sequence_layout::prepare_one_frame_layout(verified, profile)
        .map_err(E::Layout)?;
    let module = verified.module();
    let main = &module.functions[0];
    if main.effects != [ir::Effect::Alloc] {
        return Err(E::Bounds);
    }
    for shape in 0..module.shapes.len() {
        if !prepared
            .layout(shape)
            .is_some_and(|layout| (1..=CAP).contains(&layout.stride()))
        {
            return Err(E::Bounds);
        }
    }
    let mut frame = 0usize;
    for local in &main.locals {
        let width = match local.kind {
            LocalKind::Shared(_) | LocalKind::Exclusive(_) => {
                return Err(E::Layout(NativeSequenceLayoutError::UnsupportedModule));
            }
            LocalKind::Owner(owner) if owner.flavor == ir::OwnerFlavor::Vector => 8,
            LocalKind::Owner(_) => {
                return Err(E::Layout(NativeSequenceLayoutError::UnsupportedModule));
            }
            LocalKind::Value(shape) => prepared.layout(shape).ok_or(E::Bounds)?.stride() as usize,
        };
        frame = frame
            .checked_add(width.checked_add(7).ok_or(E::Bounds)? & !7)
            .ok_or(E::Bounds)?;
    }
    if frame == 0 || frame > FRAME {
        return Err(E::Bounds);
    }
    let literal = |operand: &ByteSequenceOperand| -> Option<u64> {
        let ByteSequenceOperand::Literal(value) = operand else {
            return None;
        };
        if prepared.layout(value.shape)?.ty() != &Ty::U64 {
            return None;
        }
        Some(u64::from_le_bytes(value.bytes.as_slice().try_into().ok()?))
    };
    let mut blocks = Vec::with_capacity(main.blocks.len());
    for (block, body) in main.blocks.iter().enumerate() {
        let mut instructions = Vec::with_capacity(body.ops.len());
        for (op, instruction) in body.ops.iter().enumerate() {
            let site = SequenceSite {
                block,
                op: Some(op),
            };
            let lowered = lower_byte_local_instruction(&prepared, &main.locals, instruction)
                .map_err(|error| E::Lowering { site, error })?;
            let range = match &lowered {
                ByteSequenceInstruction::Reserve { owner, target, .. } => {
                    Some((*owner, target, false))
                }
                ByteSequenceInstruction::At { owner, index, .. } => Some((*owner, index, true)),
                _ => None,
            };
            if let Some((owner, operand, read)) = range {
                let Some(shape) = main
                    .locals
                    .get(owner)
                    .and_then(|decl| crate::native_sequence_layout::vector_owner_shape(decl.kind))
                else {
                    return Err(E::Lowering {
                        site,
                        error: Error::WrongRole,
                    });
                };
                let extent = literal(operand)
                    .and_then(|n| n.checked_add(u64::from(read)))
                    .and_then(|n| prepared.layout(shape)?.byte_count(n));
                if !extent.is_some_and(|extent| extent <= CAP) {
                    return Err(E::Lowering {
                        site,
                        error: Error::OutsideProfile,
                    });
                }
            }
            instructions.push(lowered);
        }
        let site = SequenceSite { block, op: None };
        let lower = |operand| {
            lower_byte_operand(&prepared, operand).map_err(|error| E::Lowering { site, error })
        };
        let exit = match &body.exit {
            Exit::TryPop {
                owner,
                dest,
                some_block,
                none_block,
            } if matches!(
                profile,
                crate::native_sequence_layout::OneFrameProfile::PopModel
                    | crate::native_sequence_layout::OneFrameProfile::MixedModel
            ) =>
            {
                ByteMutationExit::TryPop {
                    owner: *owner,
                    dest: *dest,
                    some_block: *some_block,
                    none_block: *none_block,
                }
            }
            Exit::TryReplace {
                owner,
                index,
                value,
                dest,
                some_block,
                none_block,
            } if matches!(
                profile,
                crate::native_sequence_layout::OneFrameProfile::ReplaceModel
                    | crate::native_sequence_layout::OneFrameProfile::MixedModel
            ) =>
            {
                let index = lower(index)?;
                if literal(&index).is_none() {
                    return Err(E::Lowering {
                        site,
                        error: Error::OutsideProfile,
                    });
                }
                ByteMutationExit::TryReplace {
                    owner: *owner,
                    index,
                    value: lower(value)?,
                    dest: *dest,
                    some_block: *some_block,
                    none_block: *none_block,
                }
            }
            ordinary => ByteMutationExit::Ordinary(
                lower_ordinary_exit(&prepared, ordinary)
                    .map_err(|error| E::Lowering { site, error })?,
            ),
        };
        blocks.push(ByteMutationBlock { instructions, exit });
    }
    let mut graph = PreparedByteMutationGraph {
        prepared,
        blocks,
        entry: main.entry,
        max_growth_responses: 0,
    };
    for mask in 0u8..8 {
        let responses = std::array::from_fn::<_, GROWTH, _>(|i| {
            if mask & (1 << i) == 0 {
                ReserveResponse::Denied
            } else {
                ReserveResponse::Available
            }
        });
        let report = evaluate_mutation_graph(&graph, &responses);
        if !matches!(report.completion, ByteSequenceCompletion::Returned(_))
            || !report.live.is_empty()
            || report.responses_consumed > GROWTH
            || report.responses_consumed + report.unused_responses != GROWTH
        {
            return Err(E::IncompleteHistory(mask));
        }
        graph.max_growth_responses = graph.max_growth_responses.max(report.responses_consumed);
    }
    Ok(graph)
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ByteSequenceEvent {
    Copy {
        dest: LocalId,
        value: PackedSequenceCopy,
    },
    Project {
        source: LocalId,
        field: usize,
        dest: LocalId,
        value: PackedSequenceCopy,
    },
    Empty {
        owner: LocalId,
    },
    Reserve {
        owner: LocalId,
        target: u64,
        response: Option<ReserveResponse>,
        success: bool,
    },
    Push {
        owner: LocalId,
        value: PackedSequenceCopy,
        success: bool,
    },
    At {
        owner: LocalId,
        index: u64,
        dest: LocalId,
        value: PackedSequenceCopy,
    },
    Len {
        owner: LocalId,
        dest: LocalId,
        length: u64,
    },
    Move {
        source: LocalId,
        dest: LocalId,
        identity: u64,
    },
    Drop {
        retired: SequenceByteSnapshot,
    },
    Return(PackedSequenceCopy),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ByteSequenceStep {
    pub site: SequenceSite,
    pub event: ByteSequenceEvent,
    pub live: Vec<SequenceByteSnapshot>,
}

/// Mutation-specific observation, intentionally not accepted by legacy
/// native graph comparators. No native return marker is reused for this event.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ByteMutationEvent {
    Ordinary(ByteSequenceEvent),
    TryPop {
        owner: LocalId,
        dest: LocalId,
        old: Option<PackedSequenceCopy>,
    },
    TryReplace {
        owner: LocalId,
        index: u64,
        value: PackedSequenceCopy,
        dest: LocalId,
        old: Option<PackedSequenceCopy>,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ByteMutationStep {
    pub site: SequenceSite,
    pub event: ByteMutationEvent,
    pub live: Vec<SequenceByteSnapshot>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ByteSequenceCompletion {
    Returned(u8),
    /// MissingResponse is incomplete, not denial. Every other error is
    /// non-admission; none is silently interpreted as an ordinary result.
    Stopped {
        site: SequenceSite,
        error: Error,
    },
}

#[derive(Debug, Eq, PartialEq)]
pub struct ByteSequenceReport {
    pub completion: ByteSequenceCompletion,
    pub steps: Vec<ByteSequenceStep>,
    pub live: Vec<SequenceByteSnapshot>,
    pub responses_consumed: usize,
    pub unused_responses: usize,
}

#[derive(Debug, Eq, PartialEq)]
pub struct ByteMutationReport {
    pub completion: ByteSequenceCompletion,
    pub steps: Vec<ByteMutationStep>,
    pub live: Vec<SequenceByteSnapshot>,
    pub responses_consumed: usize,
    pub unused_responses: usize,
}

#[derive(Clone, Copy)]
enum MachineGraph<'a> {
    Ordinary(&'a PreparedByteSequenceGraph<'a>),
    Mutation(&'a PreparedByteMutationGraph<'a>),
}
enum ModelExit<'a> {
    Ordinary(&'a ByteSequenceExit),
    Mutation(&'a ByteMutationExit),
}
impl<'a> MachineGraph<'a> {
    fn prepared(self) -> &'a PreparedNativeSequence<'a> {
        match self {
            Self::Ordinary(g) => g.prepared,
            Self::Mutation(g) => &g.prepared,
        }
    }
    fn entry(self) -> BlockId {
        match self {
            Self::Ordinary(g) => g.entry,
            Self::Mutation(g) => g.entry,
        }
    }
    fn block(self, id: BlockId) -> Option<(&'a [ByteSequenceInstruction], ModelExit<'a>)> {
        match self {
            Self::Ordinary(g) => g
                .blocks
                .get(id)
                .map(|b| (b.instructions.as_slice(), ModelExit::Ordinary(&b.exit))),
            Self::Mutation(g) => g.blocks.get(id).map(|b| {
                (
                    b.instructions.as_slice(),
                    match &b.exit {
                        ByteMutationExit::Ordinary(exit) => ModelExit::Ordinary(exit),
                        exit @ (ByteMutationExit::TryReplace { .. }
                        | ByteMutationExit::TryPop { .. }) => ModelExit::Mutation(exit),
                    },
                )
            }),
        }
    }
}
enum ModelTrace {
    Ordinary(Vec<ByteSequenceStep>),
    Mutation(Vec<ByteMutationStep>),
}
struct ModelEvaluation {
    completion: ByteSequenceCompletion,
    steps: ModelTrace,
    live: Vec<SequenceByteSnapshot>,
    responses_consumed: usize,
    unused_responses: usize,
}
struct Machine<'a> {
    graph: MachineGraph<'a>,
    storage: SequenceByteTransactions<'a>,
    copies: Vec<Option<PackedSequenceCopy>>,
    responses: &'a [ReserveResponse],
    consumed: usize,
    remaining: usize,
    steps: ModelTrace,
}

impl Machine<'_> {
    fn charge(&mut self, n: usize) -> R<()> {
        self.remaining = self.remaining.checked_sub(n.max(1)).ok_or(Error::Limit)?;
        Ok(())
    }
    fn declaration(&self, local: LocalId) -> R<ir::LocalDecl> {
        self.graph.prepared().verified_module().module().functions[0]
            .locals
            .get(local)
            .copied()
            .ok_or(Error::WrongRole)
    }
    fn copy_shape(&self, local: LocalId) -> R<ShapeId> {
        match self.declaration(local)?.kind {
            LocalKind::Value(shape) => Ok(shape),
            _ => Err(Error::WrongRole),
        }
    }
    fn operand(&mut self, operand: &ByteSequenceOperand) -> R<PackedSequenceCopy> {
        let value = match operand {
            ByteSequenceOperand::Local(local) => self
                .copies
                .get(*local)
                .and_then(Option::as_ref)
                .ok_or(Error::Uninitialized)?
                .clone(),
            ByteSequenceOperand::Literal(value) => value.clone(),
        };
        self.charge(value.bytes.len())?;
        Ok(value)
    }
    fn write(&mut self, local: LocalId, value: PackedSequenceCopy) -> R<()> {
        if self.copy_shape(local)? != value.shape {
            return Err(Error::WrongType);
        }
        if !self.declaration(local)?.mutable && self.copies[local].is_some() {
            return Err(Error::Occupied);
        }
        self.graph
            .prepared()
            .layout(value.shape)
            .ok_or(Error::WrongType)?
            .decode_copy_bytes(&value.bytes)
            .ok_or(Error::WrongType)?;
        self.charge(value.bytes.len())?;
        self.copies[local] = Some(value);
        Ok(())
    }
    fn write_scalar(&mut self, local: LocalId, ty: Ty, bytes: Vec<u8>) -> R<()> {
        let shape = self.copy_shape(local)?;
        if self
            .graph
            .prepared()
            .layout(shape)
            .ok_or(Error::WrongType)?
            .ty()
            != &ty
        {
            return Err(Error::WrongType);
        }
        self.write(local, PackedSequenceCopy { shape, bytes })
    }
    fn number(&mut self, operand: &ByteSequenceOperand) -> R<u64> {
        let value = self.operand(operand)?;
        if self
            .graph
            .prepared()
            .layout(value.shape)
            .ok_or(Error::WrongType)?
            .ty()
            != &Ty::U64
        {
            return Err(Error::WrongType);
        }
        Ok(u64::from_le_bytes(
            value.bytes.try_into().map_err(|_| Error::WrongType)?,
        ))
    }
    fn boolean(&mut self, operand: &ByteSequenceOperand) -> R<bool> {
        let value = self.operand(operand)?;
        if self
            .graph
            .prepared()
            .layout(value.shape)
            .ok_or(Error::WrongType)?
            .ty()
            != &Ty::Bool
        {
            return Err(Error::WrongType);
        }
        match value.bytes.as_slice() {
            [0] => Ok(false),
            [1] => Ok(true),
            _ => Err(Error::WrongType),
        }
    }
    fn execute(&mut self, instruction: &ByteSequenceInstruction) -> R<ByteSequenceEvent> {
        use ByteSequenceEvent as E;
        use ByteSequenceInstruction as I;
        self.charge(1)?;
        Ok(match *instruction {
            I::Copy { dest, ref value } => {
                let value = self.operand(value)?;
                self.write(dest, value.clone())?;
                E::Copy { dest, value }
            }
            I::Project {
                source,
                field,
                dest,
                start,
                end,
            } => {
                let source_value = self.operand(&ByteSequenceOperand::Local(source))?;
                let value = PackedSequenceCopy {
                    shape: self.copy_shape(dest)?,
                    bytes: source_value
                        .bytes
                        .get(start..end)
                        .ok_or(Error::Invariant)?
                        .to_vec(),
                };
                self.write(dest, value.clone())?;
                E::Project {
                    source,
                    field,
                    dest,
                    value,
                }
            }
            I::Empty { owner } => {
                self.storage.create(owner)?;
                E::Empty { owner }
            }
            I::Reserve {
                owner,
                ref target,
                success,
            } => {
                let target = self.number(target)?;
                let response = self.responses.get(self.consumed).copied();
                let result = self.storage.reserve_to(owner, target, response)?;
                if result.consumed {
                    self.consumed += 1;
                }
                self.write_scalar(success, Ty::Bool, vec![u8::from(result.success)])?;
                E::Reserve {
                    owner,
                    target,
                    response: if result.consumed { response } else { None },
                    success: result.success,
                }
            }
            I::Push {
                owner,
                ref value,
                success,
            } => {
                let value = self.operand(value)?;
                let result = self.storage.push_packed(owner, value.shape, &value.bytes)?;
                self.write_scalar(success, Ty::Bool, vec![u8::from(result)])?;
                E::Push {
                    owner,
                    value,
                    success: result,
                }
            }
            I::At {
                owner,
                ref index,
                dest,
            } => {
                let index = self.number(index)?;
                let (shape, bytes) = self.storage.read_packed(owner, index)?;
                let value = PackedSequenceCopy { shape, bytes };
                self.write(dest, value.clone())?;
                E::At {
                    owner,
                    index,
                    dest,
                    value,
                }
            }
            I::Len { owner, dest } => {
                let length = self.storage.len(owner)?;
                self.write_scalar(dest, Ty::U64, length.to_le_bytes().to_vec())?;
                E::Len {
                    owner,
                    dest,
                    length,
                }
            }
            I::Move { source, dest } => {
                self.storage.transfer(source, dest)?;
                let identity = self
                    .storage
                    .snapshots()
                    .iter()
                    .find(|s| s.local == dest)
                    .ok_or(Error::Invariant)?
                    .identity;
                E::Move {
                    source,
                    dest,
                    identity,
                }
            }
            I::Drop { owner } => E::Drop {
                retired: self.storage.retire(owner)?,
            },
        })
    }
    fn replace(&mut self, site: SequenceSite, exit: &ByteMutationExit) -> R<BlockId> {
        let ByteMutationExit::TryReplace {
            owner,
            index,
            value,
            dest,
            some_block,
            none_block,
        } = exit
        else {
            return Err(Error::Invariant);
        };
        if !matches!(&self.steps, ModelTrace::Mutation(_)) {
            return Err(Error::Invariant);
        }
        let (owner, dest) = (*owner, *dest);
        let index = self.number(index)?;
        let value = self.operand(value)?;
        let decl = self.declaration(owner)?;
        if decl.kind != LocalKind::Owner(ir::OwnerType::vector(value.shape)) || !decl.mutable {
            return Err(Error::WrongRole);
        }
        if self.copy_shape(dest)? != value.shape {
            return Err(Error::WrongType);
        }
        if self.copies.get(dest).ok_or(Error::WrongRole)?.is_some() {
            return Err(Error::Occupied);
        }
        let layout = self
            .graph
            .prepared()
            .layout(value.shape)
            .ok_or(Error::WrongType)?;
        layout
            .decode_copy_bytes(&value.bytes)
            .ok_or(Error::WrongType)?;
        if !self.storage.well_formed() {
            return Err(Error::Invariant);
        }
        let some = index < self.storage.len(owner)?;
        // Preflight the destination, exact trace work, and representation
        // before any mutation. Replacement preserves every live extent, so
        // the observation's byte cost is known before the transaction.
        let live_bytes = self
            .storage
            .snapshots()
            .iter()
            .map(|s| s.initialized.len() + 1)
            .sum::<usize>();
        let old_bytes = if some { value.bytes.len() } else { 0 };
        self.charge(live_bytes + value.bytes.len() + old_bytes + 1)?;
        if some {
            self.charge(old_bytes)?;
        }
        let old = self
            .storage
            .replace_packed(owner, index, value.shape, &value.bytes)?
            .map(|bytes| PackedSequenceCopy {
                shape: value.shape,
                bytes,
            });
        if old.is_some() != some {
            return Err(Error::Invariant);
        }
        // No fallible copy write remains: Some's vacant exact-shape slot
        // and complete canonical old encoding were validated before mutation.
        if let Some(old) = &old {
            self.copies[dest] = Some(old.clone());
        }
        if !self.storage.well_formed() {
            return Err(Error::Invariant);
        }
        let ModelTrace::Mutation(steps) = &mut self.steps else {
            return Err(Error::Invariant);
        };
        steps.push(ByteMutationStep {
            site,
            event: ByteMutationEvent::TryReplace {
                owner,
                index,
                value,
                dest,
                old,
            },
            live: self.storage.snapshots(),
        });
        Ok(if some { *some_block } else { *none_block })
    }

    fn pop(&mut self, site: SequenceSite, exit: &ByteMutationExit) -> R<BlockId> {
        let ByteMutationExit::TryPop {
            owner,
            dest,
            some_block,
            none_block,
        } = exit
        else {
            return Err(Error::Invariant);
        };
        if !matches!(&self.steps, ModelTrace::Mutation(_)) {
            return Err(Error::Invariant);
        }
        let (owner, dest) = (*owner, *dest);
        let decl = self.declaration(owner)?;
        let Some(shape) = crate::native_sequence_layout::vector_owner_shape(decl.kind) else {
            return Err(Error::WrongRole);
        };
        if !decl.mutable || self.declaration(dest)?.mutable {
            return Err(Error::WrongRole);
        }
        if self.copy_shape(dest)? != shape {
            return Err(Error::WrongType);
        }
        if self.copies.get(dest).ok_or(Error::WrongRole)?.is_some() {
            return Err(Error::Occupied);
        }
        if !self.storage.well_formed() {
            return Err(Error::Invariant);
        }
        let width = usize::try_from(
            self.graph
                .prepared()
                .layout(shape)
                .ok_or(Error::WrongType)?
                .stride(),
        )
        .map_err(|_| Error::Limit)?;
        let some = self.storage.len(owner)? > 0;
        let removed = if some { width } else { 0 };
        let live_bytes = self
            .storage
            .snapshots()
            .iter()
            .try_fold(0usize, |sum, s| sum.checked_add(s.initialized.len() + 1))
            .ok_or(Error::Limit)?;
        let post_bytes = live_bytes.checked_sub(removed).ok_or(Error::Invariant)?;
        // Preflight exact post-trace cost, old Copy destination work, and
        // complete storage tail before any decrement. None never writes.
        self.charge(
            post_bytes
                .checked_add(removed)
                .and_then(|n| n.checked_add(1))
                .ok_or(Error::Limit)?,
        )?;
        if some {
            self.charge(removed)?;
        }
        let old = self
            .storage
            .pop_packed(owner, shape)?
            .map(|bytes| PackedSequenceCopy { shape, bytes });
        if old.is_some() != some {
            return Err(Error::Invariant);
        }
        if let Some(old) = &old {
            self.copies[dest] = Some(old.clone());
        }
        if !self.storage.well_formed() {
            return Err(Error::Invariant);
        }
        let ModelTrace::Mutation(steps) = &mut self.steps else {
            return Err(Error::Invariant);
        };
        steps.push(ByteMutationStep {
            site,
            event: ByteMutationEvent::TryPop { owner, dest, old },
            live: self.storage.snapshots(),
        });
        Ok(if some { *some_block } else { *none_block })
    }

    fn observe(&mut self, site: SequenceSite, event: ByteSequenceEvent) -> R<()> {
        if !self.storage.well_formed() {
            return Err(Error::Invariant);
        }
        let live = self.storage.snapshots();
        let bytes = live.iter().map(|s| s.initialized.len() + 1).sum::<usize>();
        let event_bytes = match &event {
            ByteSequenceEvent::Copy { value, .. }
            | ByteSequenceEvent::Project { value, .. }
            | ByteSequenceEvent::Push { value, .. }
            | ByteSequenceEvent::At { value, .. }
            | ByteSequenceEvent::Return(value) => value.bytes.len(),
            ByteSequenceEvent::Drop { retired } => retired.initialized.len(),
            _ => 1,
        };
        self.charge(bytes + event_bytes + 1)?;
        match &mut self.steps {
            ModelTrace::Ordinary(steps) => steps.push(ByteSequenceStep { site, event, live }),
            ModelTrace::Mutation(steps) => steps.push(ByteMutationStep {
                site,
                event: ByteMutationEvent::Ordinary(event),
                live,
            }),
        }
        Ok(())
    }

    fn run(&mut self) -> ByteSequenceCompletion {
        let graph = self.graph;
        let mut block = graph.entry();
        loop {
            let site = SequenceSite { block, op: None };
            let stopped = |site, error| ByteSequenceCompletion::Stopped { site, error };
            if let Err(error) = self.charge(1) {
                return stopped(site, error);
            }
            let Some((instructions, exit)) = graph.block(block) else {
                return stopped(site, Error::Invariant);
            };
            // Graph storage is immutable and independent of copy/owner state.
            for (op, instruction) in instructions.iter().enumerate() {
                let site = SequenceSite {
                    block,
                    op: Some(op),
                };
                if let Err(error) = self
                    .execute(instruction)
                    .and_then(|event| self.observe(site, event))
                {
                    return stopped(site, error);
                }
            }
            let exit = match exit {
                ModelExit::Ordinary(exit) => exit,
                ModelExit::Mutation(exit) => {
                    let result = match exit {
                        ByteMutationExit::TryPop { .. } => self.pop(site, exit),
                        ByteMutationExit::TryReplace { .. } => self.replace(site, exit),
                        ByteMutationExit::Ordinary(_) => Err(Error::Invariant),
                    };
                    match result {
                        Ok(next) => {
                            block = next;
                            continue;
                        }
                        Err(error) => return stopped(site, error),
                    }
                }
            };
            match exit {
                ByteSequenceExit::Goto(next) => block = *next,
                ByteSequenceExit::Branch {
                    condition,
                    then_block,
                    else_block,
                } => match self.boolean(condition) {
                    Ok(true) => block = *then_block,
                    Ok(false) => block = *else_block,
                    Err(error) => return stopped(site, error),
                },
                ByteSequenceExit::Return(operand) => {
                    let result = (|| {
                        if !self.storage.snapshots().is_empty() {
                            return Err(Error::Invariant);
                        }
                        let value = self.operand(operand)?;
                        if self
                            .graph
                            .prepared()
                            .layout(value.shape)
                            .ok_or(Error::WrongType)?
                            .ty()
                            != &Ty::U8
                        {
                            return Err(Error::WrongType);
                        }
                        let [result] = value.bytes.as_slice() else {
                            return Err(Error::WrongType);
                        };
                        let result = *result;
                        self.observe(site, ByteSequenceEvent::Return(value))?;
                        Ok(result)
                    })();
                    return match result {
                        Ok(value) => ByteSequenceCompletion::Returned(value),
                        Err(error) => stopped(site, error),
                    };
                }
            }
        }
    }
}

/// Execute only the sealed mathematical graph. Explicit responses describe
/// allocator choices, not physical allocation observations. No source
/// interpreter or proof's recorded outcomes are used by this machine.
pub fn evaluate_byte_sequence_graph(
    graph: &PreparedByteSequenceGraph<'_>,
    responses: &[ReserveResponse],
) -> ByteSequenceReport {
    let report = evaluate_model(MachineGraph::Ordinary(graph), responses);
    let (completion, steps) = match report.steps {
        ModelTrace::Ordinary(steps) => (report.completion, steps),
        ModelTrace::Mutation(_) => (
            ByteSequenceCompletion::Stopped {
                site: SequenceSite {
                    block: graph.entry,
                    op: None,
                },
                error: Error::Invariant,
            },
            Vec::new(),
        ),
    };
    ByteSequenceReport {
        completion,
        steps,
        live: report.live,
        responses_consumed: report.responses_consumed,
        unused_responses: report.unused_responses,
    }
}

/// Execute the isolated mathematical replacement plan, never the source
/// interpreter or a host runtime. Short schedules remain incomplete.
pub fn evaluate_byte_replace_graph(
    graph: &PreparedByteReplaceGraph<'_>,
    responses: &[ReserveResponse],
) -> ByteMutationReport {
    evaluate_mutation_graph(&graph.inner, responses)
}

/// Execute the isolated mathematical Pop profile. The exact popped old
/// value is returned only through Some's fresh destination and trace.
pub fn evaluate_byte_pop_graph(
    graph: &PreparedBytePopGraph<'_>,
    responses: &[ReserveResponse],
) -> ByteMutationReport {
    evaluate_mutation_graph(&graph.inner, responses)
}

/// Execute the combined mutation plan, retaining one exact chronological byte history.
pub fn evaluate_byte_mixed_graph(
    graph: &PreparedByteMixedGraph<'_>,
    responses: &[ReserveResponse],
) -> ByteMutationReport {
    evaluate_mutation_graph(&graph.inner, responses)
}

fn evaluate_mutation_graph(
    graph: &PreparedByteMutationGraph<'_>,
    responses: &[ReserveResponse],
) -> ByteMutationReport {
    let report = evaluate_model(MachineGraph::Mutation(graph), responses);
    let (completion, steps) = match report.steps {
        ModelTrace::Mutation(steps) => (report.completion, steps),
        ModelTrace::Ordinary(_) => (
            ByteSequenceCompletion::Stopped {
                site: SequenceSite {
                    block: graph.entry,
                    op: None,
                },
                error: Error::Invariant,
            },
            Vec::new(),
        ),
    };
    ByteMutationReport {
        completion,
        steps,
        live: report.live,
        responses_consumed: report.responses_consumed,
        unused_responses: report.unused_responses,
    }
}

fn evaluate_model(graph: MachineGraph<'_>, responses: &[ReserveResponse]) -> ModelEvaluation {
    let mut machine = Machine {
        graph,
        storage: SequenceByteTransactions::new(graph.prepared()),
        copies: vec![
            None;
            graph.prepared().verified_module().module().functions[0]
                .locals
                .len()
        ],
        responses,
        consumed: 0,
        remaining: MAX_TRACE_BYTE_WORK,
        steps: match graph {
            MachineGraph::Ordinary(_) => ModelTrace::Ordinary(Vec::new()),
            MachineGraph::Mutation(_) => ModelTrace::Mutation(Vec::new()),
        },
    };
    let completion = if responses.len() > ir::MAX_OPS {
        ByteSequenceCompletion::Stopped {
            site: SequenceSite {
                block: graph.entry(),
                op: None,
            },
            error: Error::Limit,
        }
    } else {
        machine.run()
    };
    ModelEvaluation {
        completion,
        steps: machine.steps,
        live: machine.storage.snapshots(),
        responses_consumed: machine.consumed,
        unused_responses: responses.len() - machine.consumed,
    }
}

#[cfg(test)]
mod text_denial_tests {
    use super::*;
    #[test]
    fn byte_local_lowering_rejects_text_operations_and_forged_equal_width_role() {
        let source = include_str!("../tests/fixtures/native_sequence_sample.rb");
        let module = ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
        let proof = crate::verify_sequence_module(&module).unwrap();
        let prepared = crate::prepare_native_sequence_layout(&proof).unwrap();
        let mut locals = module.functions[0].locals.clone();
        let byte = module.shapes.iter().position(|ty| *ty == Ty::U8).unwrap();
        let size = module.shapes.iter().position(|ty| *ty == Ty::U64).unwrap();
        let owner = locals.len();
        locals.push(ir::LocalDecl {
            kind: LocalKind::Owner(ir::OwnerType::text(byte)),
            mutable: true,
        });
        let dest = locals.len();
        locals.push(ir::LocalDecl {
            kind: LocalKind::Value(size),
            mutable: false,
        });
        let index = Operand::Literal {
            shape: size,
            value: ir::Value::U64(0),
        };
        for op in [
            Op::TextLen { owner, dest },
            Op::TextAt {
                owner,
                index: index.clone(),
                dest,
            },
            Op::IntoBytes {
                source: owner,
                dest,
            },
            Op::Empty { owner },
            Op::Len { owner, dest },
            Op::At { owner, index, dest },
            Op::Drop { owner },
        ] {
            assert_eq!(
                lower_byte_local_instruction(&prepared, &locals, &op),
                Err(Error::WrongRole)
            );
        }
        // A text conversion is never an ordinary or mutation-profile exit.
        assert_eq!(
            lower_ordinary_exit(
                &prepared,
                &Exit::TryFromUtf8 {
                    source: owner,
                    ok_dest: dest,
                    err_dest: owner,
                    ok_block: 0,
                    err_block: 0,
                }
            ),
            Err(Error::WrongRole)
        );
        let owner = module.functions[0]
            .locals
            .iter()
            .position(|local| {
                crate::native_sequence_layout::vector_owner_shape(local.kind).is_some()
            })
            .unwrap();
        // The original fixture has a U64 shape but no standalone U64 local.
        // Use the explicitly declared copy destination above as for the
        // negative local-lowering controls, without changing the owner.
        assert_eq!(
            lower_byte_local_instruction(&prepared, &locals, &Op::Len { owner, dest }),
            Ok(ByteSequenceInstruction::Len { owner, dest })
        );
    }
}
