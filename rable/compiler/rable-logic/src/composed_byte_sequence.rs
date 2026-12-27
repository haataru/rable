//! Model-only byte interpretation of a closed typed owner-call module.
//! Existing source proofs remain authoritative; this checks a deliberately
//! smaller representation, not a second verifier or executable admission.
use crate::{
    ByteMutationEvent, ByteMutationExit, ByteSequenceEvent, ByteSequenceInstruction,
    ByteSequenceOperand, LoanBinding, LoanPlace, NativeSequenceLayout, NativeSequenceLayoutError,
    PackedSequenceCopy, SequenceByteError as Error, SequenceGrowthOutcome, SequenceModuleArgument,
    SequenceModuleEvent, SequenceModuleObservation, SequenceModuleResult, SequenceModuleSite,
    SequenceOwnerSnapshot, SequenceSite, TextConversionKind, TypedByteOwnerSnapshot,
    VerifiedSequenceModule,
    native_sequence_graph::{lower_byte_local_instruction, lower_byte_operand},
    native_sequence_transactions::{ByteOwnerLayouts, ByteOwnerPlace, ByteOwnerStorage},
};
use rable_mir::owned_sequence::{
    self as ir, CallArg, CallDest, Exit, FunctionId, FunctionResult, LoanMode, LocalKind, Op,
    OwnerFlavor, OwnerOrigin, OwnerType, ReturnRelation, ShapeId, Value,
};
use rable_mir::{BlockId, LocalId, Ty};
use rable_semantics::resource_reference::ReserveResponse as R;
use std::collections::BTreeSet;
mod evaluate;

const MAX_FRAME_BYTES: usize = 4096;
const MAX_EVENTS: usize = 4096;
const MAX_BYTE_CAPACITY: u64 = 64;
const MAX_GROWTH: usize = 3;
const MAX_TRACE_BYTE_WORK: usize = 1_048_576;
type Result<T> = std::result::Result<T, Error>;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ScopedByteCallArg {
    Copy(ByteSequenceOperand),
    Take(LocalId),
    Share(LocalId),
    Mut(LocalId),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ComposedByteInstruction {
    Local(ByteSequenceInstruction),
    TextLen {
        owner: LocalId,
        dest: LocalId,
    },
    TextAt {
        owner: LocalId,
        index: ByteSequenceOperand,
        dest: LocalId,
    },
    TextAppend {
        dst: LocalId,
        src: LocalId,
        success: LocalId,
    },
    IntoBytes {
        source: LocalId,
        dest: LocalId,
    },
    TextMove {
        source: LocalId,
        dest: LocalId,
    },
    TextDrop {
        owner: LocalId,
    },
    ScopedCall {
        callee: FunctionId,
        args: Vec<ScopedByteCallArg>,
        dest: CallDest,
    },
    OwnerCall {
        callee: FunctionId,
        take: Option<LocalId>,
        dest: LocalId,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ComposedByteExit {
    Goto(BlockId),
    Branch {
        condition: ByteSequenceOperand,
        then_block: BlockId,
        else_block: BlockId,
    },
    TryFromUtf8 {
        source: LocalId,
        ok_dest: LocalId,
        err_dest: LocalId,
        ok_block: BlockId,
        err_block: BlockId,
    },
    ReturnUnit,
    Mutation(ByteMutationExit),
    ReturnScalar(ByteSequenceOperand),
    ReturnOwner(LocalId),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComposedByteBlock {
    pub instructions: Vec<ComposedByteInstruction>,
    pub exit: ComposedByteExit,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComposedByteFrame {
    pub entry: BlockId,
    pub blocks: Vec<ComposedByteBlock>,
    pub frame_bytes: usize,
    pub schedule: Vec<BlockId>,
}
#[derive(Debug, Eq, PartialEq)]
pub enum ComposedBytePreparationError {
    InvalidProofBinding,
    Layout(NativeSequenceLayoutError),
    Entry,
    UnsupportedFrame(FunctionId),
    UnsupportedSite(SequenceModuleSite),
    Lowering(SequenceModuleSite, Error),
    Bounds,
    History {
        mask: u8,
        site: SequenceModuleSite,
        error: Error,
    },
    ProofHistory,
}
use ComposedBytePreparationError as E;
type Prep<T> = std::result::Result<T, E>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ModelProfile {
    VectorOnly,
    TextExtension,
    ScopedLoans,
    VectorMutation,
}

#[derive(Debug)]
struct Layouts<'a> {
    verified: &'a VerifiedSequenceModule,
    layouts: Vec<NativeSequenceLayout<'a>>,
    profile: ModelProfile,
}
impl Layouts<'_> {
    fn allows_mutation(&self) -> bool {
        self.profile == ModelProfile::VectorMutation
    }
}
impl ByteOwnerLayouts for Layouts<'_> {
    fn module(&self) -> &ir::SequenceModule {
        self.verified.module()
    }
    fn layout(&self, shape: ShapeId) -> Option<&NativeSequenceLayout<'_>> {
        self.layouts.get(shape)
    }
    fn allows_text(&self) -> bool {
        self.profile == ModelProfile::TextExtension
    }
    fn allows_loans(&self) -> bool {
        self.profile == ModelProfile::ScopedLoans
    }
}
/// Immutable separate model plan; it cannot be converted to the current
/// one-frame PreparedNativeSequence or consumed by a native route.
#[derive(Debug)]
struct PreparedComposedCore<'a> {
    layouts: Layouts<'a>,
    frames: Vec<ComposedByteFrame>,
    max_growth: usize,
    trace_bound: usize,
}
#[derive(Debug)]
pub struct PreparedComposedByteGraph<'a> {
    core: PreparedComposedCore<'a>,
}
/// Text-aware mathematical model only. No conversion to a vector or
/// native preparation, and no ABI or executable admission.
#[derive(Debug)]
pub struct PreparedComposedTextGraph<'a> {
    core: PreparedComposedCore<'a>,
}
/// Distinct sealed scoped whole-owner loan mathematical plan. No native
/// token, text authority, or conversion to the old vector plans.
#[derive(Debug)]
pub struct PreparedScopedLoanByteGraph<'a> {
    core: PreparedComposedCore<'a>,
}
/// Model-only composed Vector mutation. This separate sealed graph cannot
/// enter existing native Vector/Text or one-frame mutation preparations.
#[derive(Debug)]
pub struct PreparedComposedMutationGraph<'a> {
    core: PreparedComposedCore<'a>,
}
impl PreparedComposedCore<'_> {
    pub fn verified_module(&self) -> &VerifiedSequenceModule {
        self.layouts.verified
    }
    pub fn frames(&self) -> &[ComposedByteFrame] {
        &self.frames
    }
    pub fn entry(&self) -> FunctionId {
        self.layouts.module().entry
    }
    pub fn max_growth_responses(&self) -> usize {
        self.max_growth
    }
    pub fn trace_bound(&self) -> usize {
        self.trace_bound
    }
    pub fn layout(&self, shape: ShapeId) -> Option<&NativeSequenceLayout<'_>> {
        self.layouts.layout(shape)
    }
}
macro_rules! graph_accessors {
    ($graph:ident) => {
        impl $graph<'_> {
            pub fn verified_module(&self) -> &VerifiedSequenceModule {
                self.core.verified_module()
            }
            pub fn frames(&self) -> &[ComposedByteFrame] {
                self.core.frames()
            }
            pub fn entry(&self) -> FunctionId {
                self.core.entry()
            }
            pub fn max_growth_responses(&self) -> usize {
                self.core.max_growth_responses()
            }
            pub fn trace_bound(&self) -> usize {
                self.core.trace_bound()
            }
            pub fn layout(&self, shape: ShapeId) -> Option<&NativeSequenceLayout<'_>> {
                self.core.layout(shape)
            }
        }
    };
}
graph_accessors!(PreparedComposedByteGraph);
graph_accessors!(PreparedComposedTextGraph);
graph_accessors!(PreparedScopedLoanByteGraph);
graph_accessors!(PreparedComposedMutationGraph);
fn site(function: FunctionId, block: BlockId, op: Option<usize>) -> SequenceModuleSite {
    SequenceModuleSite {
        function,
        activation: 0,
        site: SequenceSite { block, op },
    }
}
fn owner_type(f: &ir::SequenceFunction, local: LocalId) -> Option<OwnerType> {
    f.locals.get(local)?.kind.owner_type()
}
fn owner_shape(f: &ir::SequenceFunction, local: LocalId) -> Option<ShapeId> {
    owner_type(f, local)
        .filter(|o| o.flavor == OwnerFlavor::Vector)
        .map(|o| o.shape)
}
fn text_role(layouts: &Layouts<'_>, f: &ir::SequenceFunction, local: LocalId) -> bool {
    layouts.allows_text()
        && owner_type(f, local).is_some_and(|o| {
            o.flavor == OwnerFlavor::Utf8Text
                && layouts
                    .layout(o.shape)
                    .is_some_and(|l| l.ty() == &Ty::U8 && l.stride() == 1)
        })
}
fn literal_u64(layouts: &Layouts<'_>, value: &ByteSequenceOperand) -> Option<u64> {
    let ByteSequenceOperand::Literal(value) = value else {
        return None;
    };
    if layouts.layout(value.shape)?.ty() != &Ty::U64 {
        return None;
    };
    Some(u64::from_le_bytes(value.bytes.as_slice().try_into().ok()?))
}
pub(crate) fn successors(exit: &ComposedByteExit) -> [Option<BlockId>; 2] {
    match exit {
        ComposedByteExit::Goto(next) => [Some(*next), None],
        ComposedByteExit::Branch {
            then_block,
            else_block,
            ..
        } => [Some(*then_block), Some(*else_block)],
        ComposedByteExit::TryFromUtf8 {
            ok_block,
            err_block,
            ..
        } => [Some(*ok_block), Some(*err_block)],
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
        ) => [Some(*some_block), Some(*none_block)],
        _ => [None, None],
    }
}
// Topological cover of every block, then canonical entry-reachable schedule.
// A dead block does not become executable, but unsupported stored operations
// or cycles cannot be hidden behind a syntactically dead edge.
fn schedule(blocks: &[ComposedByteBlock], entry: BlockId) -> Prep<(Vec<BlockId>, Vec<BlockId>)> {
    let mut incoming = vec![0usize; blocks.len()];
    let mut reachable = vec![false; blocks.len()];
    *reachable.get_mut(entry).ok_or(E::Bounds)? = true;
    for b in blocks {
        for next in successors(&b.exit).into_iter().flatten() {
            let n = incoming.get_mut(next).ok_or(E::Bounds)?;
            *n = n.checked_add(1).ok_or(E::Bounds)?;
        }
    }
    let mut ready: BTreeSet<_> = incoming
        .iter()
        .enumerate()
        .filter_map(|(id, &n)| (n == 0).then_some(id))
        .collect();
    let mut all = Vec::new();
    let mut live = Vec::new();
    while let Some(block) = ready.pop_first() {
        all.push(block);
        if reachable[block] {
            live.push(block);
        }
        for next in successors(&blocks[block].exit).into_iter().flatten() {
            if reachable[block] {
                reachable[next] = true;
            }
            incoming[next] = incoming[next].checked_sub(1).ok_or(E::Bounds)?;
            if incoming[next] == 0 {
                ready.insert(next);
            }
        }
    }
    if all.len() != blocks.len() || live.first() != Some(&entry) {
        return Err(E::Bounds);
    }
    Ok((all, live))
}
fn lower_frame(layouts: &Layouts<'_>, function: FunctionId) -> Prep<ComposedByteFrame> {
    let module = layouts.module();
    let f = &module.functions[function];
    let main = function == module.entry;
    if main {
        if f.name != "main"
            || !f.params.is_empty()
            || !matches!(f.result,FunctionResult::Copy(shape) if module.shapes.get(shape)==Some(&Ty::U8))
        {
            return Err(E::Entry);
        }
    } else if !layouts.allows_loans() {
        let FunctionResult::Owner(owner) = f.result else {
            return Err(E::UnsupportedFrame(function));
        };
        if owner.flavor != OwnerFlavor::Vector && !layouts.allows_text() {
            return Err(E::UnsupportedFrame(function));
        }
        let ReturnRelation::Owner(relation) = &f.returns else {
            return Err(E::UnsupportedFrame(function));
        };
        match (f.params.as_slice(), relation.origin) {
            ([], OwnerOrigin::Fresh) => (),
            ([param], OwnerOrigin::TransferParam(origin))
                if *param == origin
                    && owner_type(f, *param) == Some(owner)
                    && !f.locals[*param].mutable => {}
            _ => return Err(E::UnsupportedFrame(function)),
        }
    }
    if layouts.allows_loans()
        && matches!(f.result,FunctionResult::Owner(o) if o.flavor!=OwnerFlavor::Vector)
    {
        return Err(E::UnsupportedFrame(function));
    }
    if f.effects != [ir::Effect::Alloc] {
        return Err(E::UnsupportedFrame(function));
    }
    let mut frame_bytes = 0usize;
    for (id, local) in f.locals.iter().enumerate() {
        let width = match local.kind {
            LocalKind::Owner(owner)
                if owner.flavor == OwnerFlavor::Vector
                    || (layouts.allows_text()
                        && layouts
                            .layout(owner.shape)
                            .is_some_and(|l| l.ty() == &Ty::U8 && l.stride() == 1)) =>
            {
                8
            }
            LocalKind::Shared(_) | LocalKind::Exclusive(_)
                if layouts.allows_loans() && f.params.contains(&id) && !local.mutable =>
            {
                8
            }
            LocalKind::Owner(_) | LocalKind::Shared(_) | LocalKind::Exclusive(_) => {
                return Err(E::UnsupportedFrame(function));
            }
            LocalKind::Value(shape) => {
                usize::try_from(layouts.layout(shape).ok_or(E::Bounds)?.stride())
                    .map_err(|_| E::Bounds)?
            }
        };
        frame_bytes = frame_bytes
            .checked_add(width.checked_add(7).ok_or(E::Bounds)? & !7)
            .ok_or(E::Bounds)?;
    }
    if frame_bytes == 0 || frame_bytes > MAX_FRAME_BYTES {
        return Err(E::Bounds);
    }
    let mut blocks = Vec::new();
    for (block, source) in f.blocks.iter().enumerate() {
        let mut instructions = Vec::new();
        for (index, op) in source.ops.iter().enumerate() {
            let at = site(function, block, Some(index));
            let lowered = match op {
                Op::Call { callee, args, dest } if layouts.allows_loans() => {
                    let target = module
                        .functions
                        .get(*callee)
                        .ok_or(E::UnsupportedSite(at))?;
                    if *callee == module.entry || args.len() != target.params.len() {
                        return Err(E::UnsupportedSite(at));
                    }
                    let mut owners = BTreeSet::new();
                    let args = args
                        .iter()
                        .zip(&target.params)
                        .map(|(arg, &param)| {
                            let formal = target.locals.get(param).ok_or(E::UnsupportedSite(at))?;
                            let role = |id: LocalId, kind: LocalKind, write: bool| -> Prep<()> {
                                let local = f.locals.get(id).ok_or(E::UnsupportedSite(at))?;
                                if local.kind != kind || (write && !local.mutable) {
                                    return Err(E::UnsupportedSite(at));
                                }
                                Ok(())
                            };
                            Ok(match arg {
                                CallArg::Copy(v) if matches!(formal.kind, LocalKind::Value(_)) => {
                                    ScopedByteCallArg::Copy(
                                        lower_byte_operand(layouts, v)
                                            .map_err(|e| E::Lowering(at, e))?,
                                    )
                                }
                                CallArg::Take(id)
                                    if formal
                                        .kind
                                        .owner_type()
                                        .is_some_and(|o| o.flavor == OwnerFlavor::Vector)
                                        && owners.insert(*id) =>
                                {
                                    role(*id, formal.kind, false)?;
                                    ScopedByteCallArg::Take(*id)
                                }
                                CallArg::Share(id)
                                    if matches!(formal.kind, LocalKind::Shared(_))
                                        && owners.insert(*id) =>
                                {
                                    role(
                                        *id,
                                        LocalKind::Owner(
                                            formal
                                                .kind
                                                .storage_type()
                                                .ok_or(E::UnsupportedSite(at))?,
                                        ),
                                        false,
                                    )?;
                                    ScopedByteCallArg::Share(*id)
                                }
                                CallArg::Mut(id)
                                    if matches!(formal.kind, LocalKind::Exclusive(_))
                                        && owners.insert(*id) =>
                                {
                                    role(
                                        *id,
                                        LocalKind::Owner(
                                            formal
                                                .kind
                                                .storage_type()
                                                .ok_or(E::UnsupportedSite(at))?,
                                        ),
                                        true,
                                    )?;
                                    ScopedByteCallArg::Mut(*id)
                                }
                                _ => return Err(E::UnsupportedSite(at)),
                            })
                        })
                        .collect::<Prep<Vec<_>>>()?;
                    match (*dest, target.result) {
                        (CallDest::Unit, FunctionResult::Unit) => (),
                        (CallDest::Copy(id), FunctionResult::Copy(shape))
                            if f.locals
                                .get(id)
                                .is_some_and(|d| d.kind == LocalKind::Value(shape)) => {}
                        (CallDest::Owner(id), FunctionResult::Owner(owner))
                            if !owners.contains(&id)
                                && owner.flavor == OwnerFlavor::Vector
                                && owner_type(f, id) == Some(owner) => {}
                        _ => return Err(E::UnsupportedSite(at)),
                    }
                    ComposedByteInstruction::ScopedCall {
                        callee: *callee,
                        args,
                        dest: *dest,
                    }
                }
                Op::Call {
                    callee,
                    args,
                    dest: CallDest::Owner(dest),
                } => {
                    let target = module
                        .functions
                        .get(*callee)
                        .ok_or(E::UnsupportedSite(at))?;
                    if *callee == module.entry
                        || target.result
                            != FunctionResult::Owner(
                                owner_type(f, *dest).ok_or(E::UnsupportedSite(at))?,
                            )
                    {
                        return Err(E::UnsupportedSite(at));
                    }
                    let take = match (target.params.as_slice(), args.as_slice()) {
                        ([], []) => None,
                        ([param], [CallArg::Take(source)])
                            if source != dest
                                && owner_type(f, *source) == owner_type(target, *param)
                                && owner_type(f, *source).is_some() =>
                        {
                            Some(*source)
                        }
                        _ => return Err(E::UnsupportedSite(at)),
                    };
                    ComposedByteInstruction::OwnerCall {
                        callee: *callee,
                        take,
                        dest: *dest,
                    }
                }
                Op::TextLen { owner, dest } if text_role(layouts, f, *owner) => {
                    ComposedByteInstruction::TextLen {
                        owner: *owner,
                        dest: *dest,
                    }
                }
                Op::TextAt { owner, index, dest } if text_role(layouts, f, *owner) => {
                    let index =
                        lower_byte_operand(layouts, index).map_err(|e| E::Lowering(at, e))?;
                    if literal_u64(layouts, &index).is_none_or(|i| i >= MAX_BYTE_CAPACITY) {
                        return Err(E::UnsupportedSite(at));
                    }
                    ComposedByteInstruction::TextAt {
                        owner: *owner,
                        index,
                        dest: *dest,
                    }
                }
                Op::IntoBytes { source, dest }
                    if text_role(layouts, f, *source)
                        && owner_type(f, *source).is_some_and(|o| {
                            owner_type(f, *dest) == Some(OwnerType::vector(o.shape))
                        }) =>
                {
                    ComposedByteInstruction::IntoBytes {
                        source: *source,
                        dest: *dest,
                    }
                }
                Op::Move { source, dest }
                    if text_role(layouts, f, *source)
                        && owner_type(f, *source) == owner_type(f, *dest) =>
                {
                    ComposedByteInstruction::TextMove {
                        source: *source,
                        dest: *dest,
                    }
                }
                Op::Drop { owner } if text_role(layouts, f, *owner) => {
                    ComposedByteInstruction::TextDrop { owner: *owner }
                }
                Op::TextAppend { dst, src, success }
                    if text_role(layouts, f, *dst) && text_role(layouts, f, *src) && dst != src =>
                {
                    ComposedByteInstruction::TextAppend {
                        dst: *dst,
                        src: *src,
                        success: *success,
                    }
                }
                Op::Call { .. }
                | Op::TextLen { .. }
                | Op::TextAt { .. }
                | Op::TextAppend { .. }
                | Op::IntoBytes { .. } => {
                    return Err(E::UnsupportedSite(at));
                }
                _ => {
                    let local = lower_byte_local_instruction(layouts, &f.locals, op)
                        .map_err(|e| E::Lowering(at, e))?;
                    // Same literal-only machine bounds as the one-frame
                    // representation, checked even for stored dead sites.
                    let range = match &local {
                        ByteSequenceInstruction::Reserve { owner, target, .. } => {
                            (*owner, target, false)
                        }
                        ByteSequenceInstruction::At { owner, index, .. } => (*owner, index, true),
                        _ => {
                            instructions.push(ComposedByteInstruction::Local(local));
                            continue;
                        }
                    };
                    let (owner, value, read) = range;
                    let shape = if layouts.allows_loans() {
                        f.locals
                            .get(owner)
                            .and_then(|l| l.kind.storage_type())
                            .filter(|o| o.flavor == OwnerFlavor::Vector)
                            .map(|o| o.shape)
                    } else {
                        owner_shape(f, owner)
                    }
                    .ok_or(E::UnsupportedSite(at))?;
                    let width = layouts.layout(shape).ok_or(E::Bounds)?.stride();
                    let count = literal_u64(layouts, value).ok_or(E::UnsupportedSite(at))?;
                    let extent = count
                        .checked_add(u64::from(read))
                        .and_then(|n| n.checked_mul(width))
                        .ok_or(E::UnsupportedSite(at))?;
                    if extent > MAX_BYTE_CAPACITY {
                        return Err(E::UnsupportedSite(at));
                    }
                    ComposedByteInstruction::Local(local)
                }
            };
            instructions.push(lowered);
        }
        let at = site(function, block, None);
        let exit = match &source.exit {
            Exit::Goto(next) => ComposedByteExit::Goto(*next),
            Exit::Branch {
                condition,
                then_block,
                else_block,
            } => ComposedByteExit::Branch {
                condition: lower_byte_operand(layouts, condition)
                    .map_err(|e| E::Lowering(at, e))?,
                then_block: *then_block,
                else_block: *else_block,
            },
            Exit::TryFromUtf8 {
                source,
                ok_dest,
                err_dest,
                ok_block,
                err_block,
            } if text_role(layouts, f, *ok_dest)
                && owner_type(f, *ok_dest).is_some_and(|o| {
                    owner_type(f, *source) == Some(OwnerType::vector(o.shape))
                        && owner_type(f, *err_dest) == Some(OwnerType::vector(o.shape))
                }) =>
            {
                ComposedByteExit::TryFromUtf8 {
                    source: *source,
                    ok_dest: *ok_dest,
                    err_dest: *err_dest,
                    ok_block: *ok_block,
                    err_block: *err_block,
                }
            }
            Exit::TryPop {
                owner,
                dest,
                some_block,
                none_block,
            } if layouts.allows_mutation() && owner_shape(f, *owner).is_some() => {
                ComposedByteExit::Mutation(ByteMutationExit::TryPop {
                    owner: *owner,
                    dest: *dest,
                    some_block: *some_block,
                    none_block: *none_block,
                })
            }
            Exit::TryReplace {
                owner,
                index,
                value,
                dest,
                some_block,
                none_block,
            } if layouts.allows_mutation() && owner_shape(f, *owner).is_some() => {
                let index = lower_byte_operand(layouts, index).map_err(|e| E::Lowering(at, e))?;
                if literal_u64(layouts, &index).is_none() {
                    return Err(E::UnsupportedSite(at));
                }
                ComposedByteExit::Mutation(ByteMutationExit::TryReplace {
                    owner: *owner,
                    index,
                    value: lower_byte_operand(layouts, value).map_err(|e| E::Lowering(at, e))?,
                    dest: *dest,
                    some_block: *some_block,
                    none_block: *none_block,
                })
            }
            Exit::Return(None) if layouts.allows_loans() && !main => ComposedByteExit::ReturnUnit,
            Exit::Return(Some(value)) if main || layouts.allows_loans() => {
                ComposedByteExit::ReturnScalar(
                    lower_byte_operand(layouts, value).map_err(|e| E::Lowering(at, e))?,
                )
            }
            Exit::ReturnOwner(local) if !main => ComposedByteExit::ReturnOwner(*local),
            Exit::TryFromUtf8 { .. } => return Err(E::UnsupportedSite(at)),
            _ => return Err(E::UnsupportedSite(at)),
        };
        blocks.push(ComposedByteBlock { instructions, exit });
    }
    let (_, live) = schedule(&blocks, f.entry)?;
    Ok(ComposedByteFrame {
        entry: f.entry,
        blocks,
        frame_bytes,
        schedule: live,
    })
}
// Static DAG bound including structurally stored call edges. Sequential calls
// add complete child trace bounds; mutually exclusive branches take max.
fn frame_bound(
    frames: &[ComposedByteFrame],
    function: FunctionId,
    visiting: &mut BTreeSet<FunctionId>,
    memo: &mut [Option<(usize, usize)>],
) -> Prep<(usize, usize)> {
    if let Some(bound) = memo.get(function).ok_or(E::Bounds)?.as_ref() {
        return Ok(*bound);
    }
    if !visiting.insert(function) || visiting.len() > ir::MAX_CALL_DEPTH {
        return Err(E::Bounds);
    }
    let frame = frames.get(function).ok_or(E::Bounds)?;
    let (all, _) = schedule(&frame.blocks, frame.entry)?;
    let mut per_block = vec![0usize; frame.blocks.len()];
    let mut depth = 1usize;
    for block in all.into_iter().rev() {
        let body = &frame.blocks[block];
        let mut events = 1usize; // local terminator
        for op in &body.instructions {
            match op {
                ComposedByteInstruction::Local(_)
                | ComposedByteInstruction::TextLen { .. }
                | ComposedByteInstruction::TextAt { .. }
                | ComposedByteInstruction::TextAppend { .. }
                | ComposedByteInstruction::IntoBytes { .. }
                | ComposedByteInstruction::TextMove { .. }
                | ComposedByteInstruction::TextDrop { .. } => {
                    events = events.checked_add(1).ok_or(E::Bounds)?
                }
                ComposedByteInstruction::ScopedCall { callee, args, .. } => {
                    let (child, cd) = frame_bound(frames, *callee, visiting, memo)?;
                    events = events
                        .checked_add(child)
                        .and_then(|n| n.checked_add(2 + 2 * args.len()))
                        .ok_or(E::Bounds)?;
                    depth = depth.max(cd.checked_add(1).ok_or(E::Bounds)?);
                }
                ComposedByteInstruction::OwnerCall { callee, .. } => {
                    let (child, cd) = frame_bound(frames, *callee, visiting, memo)?;
                    events = events
                        .checked_add(child)
                        .and_then(|n| n.checked_add(2))
                        .ok_or(E::Bounds)?;
                    depth = depth.max(cd.checked_add(1).ok_or(E::Bounds)?);
                }
            }
        }
        let suffix = successors(&body.exit)
            .into_iter()
            .flatten()
            .map(|next| per_block[next])
            .max()
            .unwrap_or(0);
        per_block[block] = events.checked_add(suffix).ok_or(E::Bounds)?;
    }
    let total = per_block
        .into_iter()
        .max()
        .ok_or(E::Bounds)?
        .checked_add(1)
        .ok_or(E::Bounds)?; // Enter
    if total > MAX_EVENTS || depth > ir::MAX_CALL_DEPTH {
        return Err(E::Bounds);
    }
    visiting.remove(&function);
    memo[function] = Some((total, depth));
    Ok((total, depth))
}

/// Recheck the sealed module, derive a strict owner-only composition plan,
/// and compare actual complete modeled byte histories to the exact proof's
/// call/return/growth history relation. Every choice is consumed globally;
/// no path is selected from the proof observations. There is no native API.
pub fn prepare_composed_byte_graph(
    verified: &VerifiedSequenceModule,
) -> Prep<PreparedComposedByteGraph<'_>> {
    prepare_core(verified, ModelProfile::VectorOnly).map(|core| PreparedComposedByteGraph { core })
}
pub fn prepare_composed_text_graph(
    verified: &VerifiedSequenceModule,
) -> Prep<PreparedComposedTextGraph<'_>> {
    prepare_core(verified, ModelProfile::TextExtension)
        .map(|core| PreparedComposedTextGraph { core })
}
pub fn prepare_scoped_loan_byte_graph(
    verified: &VerifiedSequenceModule,
) -> Prep<PreparedScopedLoanByteGraph<'_>> {
    prepare_core(verified, ModelProfile::ScopedLoans)
        .map(|core| PreparedScopedLoanByteGraph { core })
}
pub fn prepare_composed_mutation_graph(
    verified: &VerifiedSequenceModule,
) -> Prep<PreparedComposedMutationGraph<'_>> {
    let exits = || {
        verified
            .module()
            .functions
            .iter()
            .flat_map(|f| f.blocks.iter().map(|b| &b.exit))
    };
    if !exits().any(|e| matches!(e, Exit::TryPop { .. }))
        || !exits().any(|e| matches!(e, Exit::TryReplace { .. }))
        || !verified.observations().iter().any(|r| {
            r.events
                .iter()
                .any(|e| matches!(e, SequenceModuleEvent::OwnerCall { .. }))
        })
    {
        return Err(E::UnsupportedFrame(verified.module().entry));
    }
    prepare_core(verified, ModelProfile::VectorMutation)
        .map(|core| PreparedComposedMutationGraph { core })
}
fn prepare_core(
    verified: &VerifiedSequenceModule,
    profile: ModelProfile,
) -> Prep<PreparedComposedCore<'_>> {
    let module = verified.module();
    let checked = ir::check_module(module).map_err(|_| E::InvalidProofBinding)?;
    if &checked != verified.bounds() || module.shapes.len() != checked.shapes.len() {
        return Err(E::InvalidProofBinding);
    }
    let contains_text = module.functions.iter().any(|f| {
        f.locals.iter().any(|l| {
            l.kind
                .owner_type()
                .is_some_and(|o| o.flavor == OwnerFlavor::Utf8Text)
        })
    });
    if profile == ModelProfile::ScopedLoans
        && (contains_text
            || !module
                .functions
                .iter()
                .any(|f| f.locals.iter().any(|l| l.kind.loan().is_some())))
    {
        return Err(E::UnsupportedFrame(module.entry));
    }
    if profile == ModelProfile::TextExtension && !contains_text {
        return Err(E::UnsupportedFrame(module.entry));
    }
    if (profile != ModelProfile::TextExtension && module.functions.len() < 2)
        || checked.peak_owners > ir::MAX_LIVE_OWNERS
        || checked.call_depth > ir::MAX_CALL_DEPTH
    {
        return Err(E::Bounds);
    }
    let layouts = module
        .shapes
        .iter()
        .zip(&checked.shapes)
        .enumerate()
        .map(|(index, (ty, info))| {
            crate::native_sequence_layout::layout(index, ty, info).map_err(E::Layout)
        })
        .collect::<Prep<Vec<_>>>()?;
    if layouts
        .iter()
        .any(|layout| layout.stride() == 0 || layout.stride() > MAX_BYTE_CAPACITY)
    {
        return Err(E::Bounds);
    }
    let layouts = Layouts {
        verified,
        layouts,
        profile,
    };
    let frames = (0..module.functions.len())
        .map(|function| lower_frame(&layouts, function))
        .collect::<Prep<Vec<_>>>()?;
    // Conservative global sum bounds every simultaneous active/suspended
    // frame stack without counting a moved owner twice.
    let bytes = frames
        .iter()
        .try_fold(0usize, |sum, f| sum.checked_add(f.frame_bytes))
        .ok_or(E::Bounds)?;
    if bytes > MAX_FRAME_BYTES {
        return Err(E::Bounds);
    }
    let mut memo = vec![None; frames.len()];
    for function in 0..frames.len() {
        frame_bound(&frames, function, &mut BTreeSet::new(), &mut memo)?;
    }
    let trace_bound = memo[module.entry].ok_or(E::Bounds)?.0;
    let mut plan = PreparedComposedCore {
        layouts,
        frames,
        max_growth: 0,
        trace_bound,
    };
    let mut covered = Vec::new();
    for mask in 0u8..8 {
        let responses = std::array::from_fn::<_, MAX_GROWTH, _>(|i| {
            if mask & (1 << i) == 0 {
                R::Denied
            } else {
                R::Available
            }
        });
        let report = evaluate::run(&plan, &responses);
        let status = match report.completion {
            ComposedByteCompletion::Returned(status) => status,
            ComposedByteCompletion::Stopped { site, error } => {
                return Err(E::History { mask, site, error });
            }
        };
        if !report.live.is_empty()
            || report.responses_consumed + report.unused_responses != MAX_GROWTH
            || report.responses_consumed > MAX_GROWTH
        {
            return Err(E::ProofHistory);
        }
        let history = proof_history(&plan, &report, status).map_err(|_| E::ProofHistory)?;
        if !verified.observations().contains(&history) {
            return Err(E::ProofHistory);
        }
        if !covered.contains(&history) {
            covered.push(history);
        }
        plan.max_growth = plan.max_growth.max(report.responses_consumed);
    }
    if !verified
        .observations()
        .iter()
        .all(|history| covered.contains(history))
    {
        return Err(E::ProofHistory);
    }
    Ok(plan)
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComposedByteOwner {
    pub function: FunctionId,
    pub activation: usize,
    pub owner: TypedByteOwnerSnapshot,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ScopedByteArgument {
    Copy(PackedSequenceCopy),
    Take(TypedByteOwnerSnapshot),
    Share(TypedByteOwnerSnapshot),
    Mut(TypedByteOwnerSnapshot),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ComposedByteReturn {
    Unit,
    Copy(PackedSequenceCopy),
    Owner(TypedByteOwnerSnapshot),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ComposedByteEvent {
    ScopedEnter {
        caller: Option<SequenceModuleSite>,
        arguments: Vec<ScopedByteArgument>,
    },
    ScopedCall {
        callee: FunctionId,
        callee_activation: usize,
        arguments: Vec<ScopedByteArgument>,
        dest: CallDest,
    },
    LoanStart {
        binding: LoanBinding,
        before: TypedByteOwnerSnapshot,
    },
    LoanEnd {
        binding: LoanBinding,
        after: TypedByteOwnerSnapshot,
    },
    ScopedReturn {
        caller: Option<SequenceModuleSite>,
        arguments: Vec<ScopedByteArgument>,
        value: ComposedByteReturn,
    },
    ScopedResume {
        callee_activation: usize,
        dest: CallDest,
        value: ComposedByteReturn,
    },

    Enter {
        caller: Option<SequenceModuleSite>,
        arguments: Vec<TypedByteOwnerSnapshot>,
    },
    Call {
        callee: FunctionId,
        callee_activation: usize,
        arguments: Vec<TypedByteOwnerSnapshot>,
        dest: LocalId,
    },
    Operation(ByteSequenceEvent),
    Mutation(ByteMutationEvent),
    TextLen {
        owner: LocalId,
        dest: LocalId,
        length: u64,
    },
    TextAt {
        owner: LocalId,
        index: u64,
        dest: LocalId,
        value: PackedSequenceCopy,
    },
    TextAppend {
        dst: LocalId,
        src: LocalId,
        before: TypedByteOwnerSnapshot,
        source: TypedByteOwnerSnapshot,
        after: TypedByteOwnerSnapshot,
        response: Option<R>,
        success: bool,
    },
    TextConversion {
        source: LocalId,
        before: TypedByteOwnerSnapshot,
        dest: LocalId,
        after: TypedByteOwnerSnapshot,
        kind: TextConversionKind,
    },
    TextDrop {
        retired: TypedByteOwnerSnapshot,
    },
    Return {
        caller: Option<SequenceModuleSite>,
        arguments: Vec<TypedByteOwnerSnapshot>,
        value: ComposedByteReturn,
    },
    Resume {
        callee_activation: usize,
        dest: LocalId,
        owner: TypedByteOwnerSnapshot,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComposedByteStep {
    pub site: SequenceModuleSite,
    pub event: ComposedByteEvent,
    pub live: Vec<ComposedByteOwner>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ComposedByteCompletion {
    Returned(u8),
    Stopped {
        site: SequenceModuleSite,
        error: Error,
    },
}
#[derive(Debug, Eq, PartialEq)]
pub struct ComposedByteReport {
    pub completion: ComposedByteCompletion,
    pub steps: Vec<ComposedByteStep>,
    pub live: Vec<ComposedByteOwner>,
    pub responses_consumed: usize,
    pub unused_responses: usize,
}

fn owner_proof(
    plan: &PreparedComposedCore<'_>,
    owner: &TypedByteOwnerSnapshot,
) -> Result<SequenceOwnerSnapshot> {
    let layout = plan.layout(owner.shape).ok_or(Error::WrongType)?;
    let stride = layout.stride();
    if !owner.byte_capacity.is_multiple_of(stride)
        || !(owner.initialized.len() as u64).is_multiple_of(stride)
        || owner.initialized.len() as u64 > owner.byte_capacity
    {
        return Err(Error::Invariant);
    }
    if owner.flavor == OwnerFlavor::Utf8Text
        && (!plan.layouts.allows_text()
            || layout.ty() != &Ty::U8
            || stride != 1
            || std::str::from_utf8(&owner.initialized).is_err())
    {
        return Err(Error::Invariant);
    }
    let prefix = owner
        .initialized
        .chunks_exact(stride as usize)
        .map(|bytes| layout.decode_copy_bytes(bytes).ok_or(Error::Invariant))
        .collect::<Result<Vec<_>>>()?;
    Ok(SequenceOwnerSnapshot {
        identity: owner.identity,
        shape: owner.shape,
        flavor: owner.flavor,
        capacity: owner.byte_capacity / stride,
        prefix,
    })
}
fn scoped_proof_args(
    plan: &PreparedComposedCore<'_>,
    args: &[ScopedByteArgument],
) -> Result<Vec<SequenceModuleArgument>> {
    args.iter()
        .map(|arg| {
            Ok(match arg {
                ScopedByteArgument::Copy(v) => SequenceModuleArgument::Copy {
                    shape: v.shape,
                    value: plan
                        .layout(v.shape)
                        .ok_or(Error::WrongType)?
                        .decode_copy_bytes(&v.bytes)
                        .ok_or(Error::WrongType)?,
                },
                ScopedByteArgument::Take(s) => SequenceModuleArgument::Take(owner_proof(plan, s)?),
                ScopedByteArgument::Share(s) => {
                    SequenceModuleArgument::Share(owner_proof(plan, s)?)
                }
                ScopedByteArgument::Mut(s) => SequenceModuleArgument::Mut(owner_proof(plan, s)?),
            })
        })
        .collect()
}
fn scoped_proof_return(
    plan: &PreparedComposedCore<'_>,
    value: &ComposedByteReturn,
) -> Result<SequenceModuleResult> {
    Ok(match value {
        ComposedByteReturn::Unit => SequenceModuleResult::Unit,
        ComposedByteReturn::Copy(v) => SequenceModuleResult::Copy {
            shape: v.shape,
            value: plan
                .layout(v.shape)
                .ok_or(Error::WrongType)?
                .decode_copy_bytes(&v.bytes)
                .ok_or(Error::WrongType)?,
        },
        ComposedByteReturn::Owner(s) => SequenceModuleResult::Owner(owner_proof(plan, s)?),
    })
}
fn proof_history(
    plan: &PreparedComposedCore<'_>,
    report: &ComposedByteReport,
    status: u8,
) -> Result<SequenceModuleObservation> {
    let arguments = |args: &[TypedByteOwnerSnapshot]| {
        args.iter()
            .map(|a| Ok(SequenceModuleArgument::Take(owner_proof(plan, a)?)))
            .collect::<Result<Vec<_>>>()
    };
    let mut events = Vec::new();
    for step in &report.steps {
        match &step.event {
            ComposedByteEvent::ScopedCall {
                callee,
                callee_activation,
                arguments: args,
                dest,
            } => {
                if matches!(dest, CallDest::Owner(_))
                    || args
                        .iter()
                        .any(|a| !matches!(a, ScopedByteArgument::Copy(_)))
                {
                    events.push(SequenceModuleEvent::OwnerCall {
                        site: step.site,
                        callee: *callee,
                        callee_activation: *callee_activation,
                        arguments: scoped_proof_args(plan, args)?,
                        dest: *dest,
                    });
                }
            }
            ComposedByteEvent::LoanStart { binding, before } => {
                events.push(SequenceModuleEvent::LoanStart {
                    site: step.site,
                    binding: *binding,
                    before: owner_proof(plan, before)?,
                })
            }
            ComposedByteEvent::LoanEnd { binding, after } => {
                events.push(SequenceModuleEvent::LoanEnd {
                    site: step.site,
                    binding: *binding,
                    after: owner_proof(plan, after)?,
                })
            }
            ComposedByteEvent::ScopedReturn {
                caller,
                arguments,
                value,
            } => events.push(SequenceModuleEvent::Return {
                site: step.site,
                caller: *caller,
                arguments: scoped_proof_args(plan, arguments)?,
                return_value: scoped_proof_return(plan, value)?,
            }),

            ComposedByteEvent::Call {
                callee,
                callee_activation,
                arguments: args,
                dest,
            } => events.push(SequenceModuleEvent::OwnerCall {
                site: step.site,
                callee: *callee,
                callee_activation: *callee_activation,
                arguments: arguments(args)?,
                dest: CallDest::Owner(*dest),
            }),
            ComposedByteEvent::Operation(ByteSequenceEvent::Reserve {
                response: Some(response),
                ..
            })
            | ComposedByteEvent::TextAppend {
                response: Some(response),
                ..
            } => events.push(SequenceModuleEvent::Growth {
                site: step.site,
                outcome: match response {
                    R::Available => SequenceGrowthOutcome::Available,
                    R::Denied => SequenceGrowthOutcome::Denied,
                },
            }),
            ComposedByteEvent::TextConversion {
                source,
                before,
                dest,
                after,
                kind,
            } => events.push(SequenceModuleEvent::TextConversion {
                site: step.site,
                source: *source,
                before: owner_proof(plan, before)?,
                dest: *dest,
                after: owner_proof(plan, after)?,
                kind: *kind,
            }),
            ComposedByteEvent::Return {
                caller,
                arguments: args,
                value,
            } => {
                let return_value = match value {
                    ComposedByteReturn::Unit => return Err(Error::WrongRole),
                    ComposedByteReturn::Copy(value) => SequenceModuleResult::Copy {
                        shape: value.shape,
                        value: plan
                            .layout(value.shape)
                            .ok_or(Error::WrongType)?
                            .decode_copy_bytes(&value.bytes)
                            .ok_or(Error::WrongType)?,
                    },
                    ComposedByteReturn::Owner(owner) => {
                        SequenceModuleResult::Owner(owner_proof(plan, owner)?)
                    }
                };
                events.push(SequenceModuleEvent::Return {
                    site: step.site,
                    caller: *caller,
                    arguments: arguments(args)?,
                    return_value,
                });
            }
            _ => (),
        }
    }
    Ok(SequenceModuleObservation {
        events,
        return_value: Some(Value::U8(status)),
    })
}

/// Execute one mathematical schedule only. Missing responses remain
/// incomplete; excess requests are outside this exact prepared model.
pub fn evaluate_composed_byte_graph(
    plan: &PreparedComposedByteGraph<'_>,
    responses: &[R],
) -> ComposedByteReport {
    evaluate_core(&plan.core, responses)
}
pub fn evaluate_composed_text_graph(
    plan: &PreparedComposedTextGraph<'_>,
    responses: &[R],
) -> ComposedByteReport {
    evaluate_core(&plan.core, responses)
}
pub fn evaluate_scoped_loan_byte_graph(
    plan: &PreparedScopedLoanByteGraph<'_>,
    responses: &[R],
) -> ComposedByteReport {
    evaluate_core(&plan.core, responses)
}
pub fn evaluate_composed_mutation_graph(
    plan: &PreparedComposedMutationGraph<'_>,
    responses: &[R],
) -> ComposedByteReport {
    evaluate_core(&plan.core, responses)
}
fn evaluate_core(plan: &PreparedComposedCore<'_>, responses: &[R]) -> ComposedByteReport {
    if responses.len() > plan.max_growth {
        return ComposedByteReport {
            completion: ComposedByteCompletion::Stopped {
                site: site(plan.entry(), plan.frames[plan.entry()].entry, None),
                error: Error::OutsideProfile,
            },
            steps: Vec::new(),
            live: Vec::new(),
            responses_consumed: 0,
            unused_responses: responses.len(),
        };
    }
    evaluate::run(plan, responses)
}

#[cfg(test)]
mod scoped_storage_tests {
    use super::*;
    #[test]
    fn exact_loan_packet_preflight_suspend_and_restore_has_no_alias() {
        let source = r#"
#[verified] fn inspect(v:&Vec<u8>) effects [Alloc] ensures{true}
{let n:u64=vec_len(v);return;}
#[verified] fn append(v:&mut Vec<u8>) effects [Alloc] ensures{true}
{let ready:bool=vec_try_reserve(v,2);if ready{let added:bool=vec_try_push(v,9);}else{}return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==42}
{let mut values:Vec<u8>=vec_empty::<u8>();let peer:Vec<u8>=vec_empty::<u8>();
let ready:bool=vec_try_reserve(&mut values,1);if ready{let added:bool=vec_try_push(&mut values,7);}else{}
inspect(&values);append(&mut values);vec_drop(values);vec_drop(peer);return 42;}
"#;
        let module = ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
        let verified = crate::verify_sequence_module(&module).unwrap();
        let plan = prepare_scoped_loan_byte_graph(&verified).unwrap();
        let main = &module.functions[module.entry];
        let calls = main
            .blocks
            .iter()
            .flat_map(|b| &b.ops)
            .filter_map(|op| {
                if let Op::Call { callee, args, .. } = op {
                    Some((*callee, args))
                } else {
                    None
                }
            })
            .collect::<Vec<_>>();
        let (shared_fn, shared_args) = calls
            .iter()
            .find(|(_, a)| matches!(a.as_slice(), [CallArg::Share(_)]))
            .copied()
            .unwrap();
        let (exclusive_fn, _) = calls
            .iter()
            .find(|(_, a)| matches!(a.as_slice(), [CallArg::Mut(_)]))
            .copied()
            .unwrap();
        let [CallArg::Share(local)] = shared_args.as_slice() else {
            panic!("actual source local");
        };
        let shape = main.locals[*local].kind.owner_type().unwrap().shape;
        let peer = main
            .locals
            .iter()
            .enumerate()
            .find(|(i, d)| *i != *local && d.kind == LocalKind::Owner(OwnerType::vector(shape)))
            .unwrap()
            .0;
        let lender = ByteOwnerPlace {
            function: module.entry,
            activation: 0,
            local: *local,
        };
        let peer = ByteOwnerPlace {
            local: peer,
            ..lender
        };
        let shared = ByteOwnerPlace {
            function: shared_fn,
            activation: 1,
            local: module.functions[shared_fn].params[0],
        };
        let exclusive = ByteOwnerPlace {
            function: exclusive_fn,
            activation: 2,
            local: module.functions[exclusive_fn].params[0],
        };
        let mut storage = ByteOwnerStorage::new(&plan.core.layouts);
        storage.create(lender).unwrap();
        storage.create(peer).unwrap();
        storage.reserve_to(lender, 1, Some(R::Available)).unwrap();
        assert!(storage.push(lender, &Value::U8(7)).unwrap());
        let initial = storage.snapshots();
        assert!(
            storage
                .begin_packet(&[(lender, shared, Some(LoanMode::Exclusive))])
                .is_err()
        );
        assert_eq!(storage.snapshots(), initial);
        assert!(
            storage
                .begin_packet(&[
                    (lender, shared, Some(LoanMode::Shared)),
                    (lender, exclusive, Some(LoanMode::Exclusive))
                ])
                .is_err()
        );
        assert_eq!(storage.snapshots(), initial);
        let bindings = storage
            .begin_packet(&[(lender, shared, Some(LoanMode::Shared))])
            .unwrap();
        assert!(storage.well_formed());
        assert!(!storage.fresh(lender));
        assert_eq!(storage.len(lender), Err(Error::NotLive));
        assert_eq!(storage.read_packed(shared, 0).unwrap().1, [7]);
        let suspended = storage.snapshots();
        assert!(storage.reserve_to(shared, 2, Some(R::Available)).is_err());
        assert!(storage.push(shared, &Value::U8(9)).is_err());
        assert!(storage.retire(shared).is_err());
        assert!(storage.transfer(shared, lender).is_err());
        assert!(
            storage
                .begin_packet(&[(shared, exclusive, Some(LoanMode::Exclusive))])
                .is_err()
        );
        assert!(storage.end_packet(1, &[], None).is_err());
        assert_eq!(storage.snapshots(), suspended);
        let after = storage.end_packet(1, &bindings, None).unwrap();
        assert_eq!(
            after,
            [initial
                .iter()
                .find(|(p, _)| *p == lender)
                .unwrap()
                .1
                .clone()]
        );
        assert_eq!(storage.snapshots(), initial);
        assert!(storage.end_packet(1, &bindings, None).is_err());
        let bindings = storage
            .begin_packet(&[(lender, exclusive, Some(LoanMode::Exclusive))])
            .unwrap();
        let withheld = storage.snapshots();
        assert!(
            !storage
                .reserve_to(exclusive, 2, Some(R::Denied))
                .unwrap()
                .success
        );
        assert!(!storage.push(exclusive, &Value::U8(9)).unwrap());
        assert_eq!(storage.snapshots(), withheld);
        assert!(
            storage
                .reserve_to(exclusive, 2, Some(R::Available))
                .unwrap()
                .success
        );
        assert!(storage.push(exclusive, &Value::U8(9)).unwrap());
        let after = storage.end_packet(2, &bindings, None).unwrap();
        assert_eq!(after[0].identity, 0);
        assert_eq!(after[0].byte_capacity, 2);
        assert_eq!(after[0].initialized, [7, 9]);
        assert_eq!(
            storage.snapshot(peer).unwrap(),
            initial.iter().find(|(p, _)| *p == peer).unwrap().1
        );
        assert!(storage.well_formed());
    }
}
