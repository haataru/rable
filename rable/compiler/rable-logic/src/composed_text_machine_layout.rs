//! Evidence-only relative frame metadata for the exact closed text byte model.
//! Marker identities/roles are obligations for a future independent consumer,
//! not evidence of machine addresses, actual UTF-8 helper execution or native
//! code. No conversion to existing Vector machine or native preparation.
use crate::{
    ByteSequenceEvent as ByteEvent, ByteSequenceInstruction as ByteOp, ByteSequenceOperand,
    ComposedByteCompletion, ComposedByteEvent, ComposedByteExit, ComposedByteInstruction,
    ComposedByteReturn, ComposedByteStep, PreparedComposedTextGraph, SequenceModuleSite,
    TextConversionKind, TypedByteOwnerSnapshot, composed_byte_sequence::successors,
    evaluate_composed_text_graph, typed_machine_layout::aligned_role_geometry,
};
use rable_mir::Ty;
use rable_mir::owned_sequence::{
    self as ir, FunctionResult, LocalKind, OwnerFlavor, OwnerOrigin, OwnerType, ReturnRelation,
    ShapeId,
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

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct TextMachineSite {
    pub function: u16,
    pub block: u16,
    pub op: Option<u16>,
}
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum TextMachinePhase {
    Enter,
    Local,
    Call,
    Return,
    Resume,
    Utf8Validate,
    Utf8Ok,
    Utf8Err,
    IntoBytes,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TextMachineMarker {
    pub site: TextMachineSite,
    pub phase: TextMachinePhase,
    pub value: u16,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TextMachineRole {
    Copy { shape: ShapeId, mutable: bool },
    Owner { owner: OwnerType, mutable: bool },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TextMachineSlot {
    role: TextMachineRole,
    offset: u32,
    width: u32,
    reserved_width: u32,
}
impl TextMachineSlot {
    pub fn role(&self) -> TextMachineRole {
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
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TextMachineAbi {
    EntryU8,
    FreshOwner { owner: OwnerType },
    TakeReturnOwner { owner: OwnerType, param: u16 },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TextMachineCall {
    pub site: TextMachineSite,
    pub callee: u16,
    pub take: Option<u16>,
    pub dest: u16,
    pub abi: TextMachineAbi,
}
/// Exact source transition obligations. `Utf8Validate` requires an actual
/// read-only validation of the initialized byte prefix (at most MAX_BYTES),
/// returning canonical 0/1 before the chosen retag marker. This metadata
/// alone neither calls nor proves any concrete runtime implementation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TextMachineConversion {
    TryFromUtf8 {
        source: u16,
        ok_dest: u16,
        err_dest: u16,
        ok_block: u16,
        err_block: u16,
    },
    IntoBytes {
        source: u16,
        dest: u16,
    },
}
/// Read-only validation-call obligation. No actual helper address or native
/// return is certified by this record; the future observer must establish it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TextMachineValidation {
    pub site: TextMachineSite,
    pub source: u16,
    pub max_initialized_bytes: u64,
    pub invalid_reply: u8,
    pub valid_reply: u8,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TextMachineLayoutError {
    Bounds,
    BadFrame(u16),
    BadSite(TextMachineSite),
    BadHistory(usize),
}
use TextMachineLayoutError as E;
type Result<T> = std::result::Result<T, E>;

#[derive(Debug)]
pub struct TextMachineFrame {
    function: u16,
    abi: TextMachineAbi,
    slots: Vec<TextMachineSlot>,
    marker_offset: u32,
    markers: BTreeMap<(TextMachineSite, TextMachinePhase), TextMachineMarker>,
    calls: BTreeMap<TextMachineSite, TextMachineCall>,
    returns: BTreeMap<TextMachineSite, u16>,
    conversions: BTreeMap<TextMachineSite, TextMachineConversion>,
    reserves: BTreeMap<TextMachineSite, u64>,
    reads: BTreeMap<TextMachineSite, Range<u64>>,
    costs: Vec<usize>,
}
impl TextMachineFrame {
    pub fn function(&self) -> u16 {
        self.function
    }
    pub fn abi(&self) -> TextMachineAbi {
        self.abi
    }
    pub fn slots(&self) -> &[TextMachineSlot] {
        &self.slots
    }
    pub fn marker_offset(&self) -> u32 {
        self.marker_offset
    }
    pub fn explicit_frame_bytes(&self) -> u32 {
        self.marker_offset + 8
    }
    pub fn markers(&self) -> impl Iterator<Item = &TextMachineMarker> {
        self.markers.values()
    }
    pub fn marker(
        &self,
        site: TextMachineSite,
        phase: TextMachinePhase,
    ) -> Option<&TextMachineMarker> {
        self.markers.get(&(site, phase))
    }
    pub fn calls(&self) -> impl Iterator<Item = &TextMachineCall> {
        self.calls.values()
    }
    pub fn call(&self, site: TextMachineSite) -> Option<&TextMachineCall> {
        self.calls.get(&site)
    }
    pub fn return_owner_local(&self, site: TextMachineSite) -> Option<u16> {
        self.returns.get(&site).copied()
    }
    pub fn unique_return_owner_local(&self) -> Option<u16> {
        let local = *self.returns.values().next()?;
        self.returns.values().all(|v| *v == local).then_some(local)
    }
    pub fn conversions(&self) -> impl Iterator<Item = (&TextMachineSite, &TextMachineConversion)> {
        self.conversions.iter()
    }
    pub fn conversion(&self, site: TextMachineSite) -> Option<TextMachineConversion> {
        self.conversions.get(&site).copied()
    }
    pub fn utf8_validation(&self, site: TextMachineSite) -> Option<TextMachineValidation> {
        let TextMachineConversion::TryFromUtf8 { source, .. } = self.conversion(site)? else {
            return None;
        };
        self.marker(site, TextMachinePhase::Utf8Validate)?;
        Some(TextMachineValidation {
            site,
            source,
            max_initialized_bytes: MAX_BYTES,
            invalid_reply: 0,
            valid_reply: 1,
        })
    }
    pub fn reserve_byte_target(&self, site: TextMachineSite) -> Option<u64> {
        self.reserves.get(&site).copied()
    }
    pub fn read_byte_range(&self, site: TextMachineSite) -> Option<Range<u64>> {
        self.reads.get(&site).cloned()
    }
    fn owner(&self, local: usize) -> Option<OwnerType> {
        match self.slots.get(local)?.role {
            TextMachineRole::Owner { owner, .. } => Some(owner),
            _ => None,
        }
    }
    fn immutable_owner(&self, local: usize, owner: OwnerType) -> bool {
        self.slots.get(local).is_some_and(|s| {
            s.role
                == TextMachineRole::Owner {
                    owner,
                    mutable: false,
                }
        })
    }
}
#[derive(Debug)]
pub struct PreparedComposedTextMachineLayout<'a> {
    graph: &'a PreparedComposedTextGraph<'a>,
    frames: Vec<TextMachineFrame>,
    explicit_stack_bound: u32,
    event_bound: usize,
    max_depth: usize,
    max_activations: usize,
}
impl<'a> PreparedComposedTextMachineLayout<'a> {
    pub fn graph(&self) -> &'a PreparedComposedTextGraph<'a> {
        self.graph
    }
    pub fn frames(&self) -> &[TextMachineFrame] {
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
    /// Sum of relative role areas, not actual compiled stack geometry.
    pub fn explicit_stack_bound(&self) -> u32 {
        self.explicit_stack_bound
    }
    /// Conservative event obligation count; no instruction fuel theorem.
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
fn site(function: usize, block: usize, op: Option<usize>) -> Result<TextMachineSite> {
    Ok(TextMachineSite {
        function: narrow(function)?,
        block: narrow(block)?,
        op: op.map(narrow).transpose()?,
    })
}
fn dynamic_site(s: SequenceModuleSite) -> Result<TextMachineSite> {
    site(s.function, s.site.block, s.site.op)
}
fn abi(graph: &PreparedComposedTextGraph<'_>, function: usize) -> Result<TextMachineAbi> {
    let f = &graph.verified_module().module().functions[function];
    let bad = E::BadFrame(narrow(function)?);
    if function == graph.entry() {
        return if f.params.is_empty()
            && matches!(f.result,FunctionResult::Copy(s) if graph.layout(s).is_some_and(|l|l.ty()==&Ty::U8))
        {
            Ok(TextMachineAbi::EntryU8)
        } else {
            Err(bad)
        };
    }
    let (FunctionResult::Owner(owner), ReturnRelation::Owner(rel)) = (f.result, &f.returns) else {
        return Err(bad);
    };
    match (f.params.as_slice(), rel.origin) {
        ([], OwnerOrigin::Fresh) => Ok(TextMachineAbi::FreshOwner { owner }),
        ([param], OwnerOrigin::TransferParam(p))
            if *param == p
                && f.locals
                    .get(*param)
                    .is_some_and(|d| d.kind == LocalKind::Owner(owner) && !d.mutable) =>
        {
            Ok(TextMachineAbi::TakeReturnOwner {
                owner,
                param: narrow(*param)?,
            })
        }
        _ => Err(bad),
    }
}
fn marker(
    f: &mut TextMachineFrame,
    at: TextMachineSite,
    phase: TextMachinePhase,
    next: &mut usize,
) -> Result<()> {
    *next = next.checked_add(1).ok_or(E::Bounds)?;
    if *next > MAX_EVENTS
        || f.markers
            .insert(
                (at, phase),
                TextMachineMarker {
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
fn literal(
    graph: &PreparedComposedTextGraph<'_>,
    value: &ByteSequenceOperand,
    at: TextMachineSite,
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
    graph: &PreparedComposedTextGraph<'_>,
    f: &TextMachineFrame,
    local: usize,
    flavor: OwnerFlavor,
    at: TextMachineSite,
) -> Result<u64> {
    let owner = f
        .owner(local)
        .filter(|o| o.flavor == flavor)
        .ok_or(E::BadSite(at))?;
    let layout = graph.layout(owner.shape).ok_or(E::BadSite(at))?;
    if !(1..=MAX_BYTES).contains(&layout.stride())
        || (flavor == OwnerFlavor::Utf8Text && (layout.ty() != &Ty::U8 || layout.stride() != 1))
    {
        return Err(E::BadSite(at));
    }
    Ok(layout.stride())
}
fn read_range(
    graph: &PreparedComposedTextGraph<'_>,
    f: &mut TextMachineFrame,
    local: usize,
    index: &ByteSequenceOperand,
    flavor: OwnerFlavor,
    at: TextMachineSite,
) -> Result<u64> {
    let stride = width(graph, f, local, flavor, at)?;
    let start = literal(graph, index, at)?
        .checked_mul(stride)
        .ok_or(E::BadSite(at))?;
    let end = start
        .checked_add(stride)
        .filter(|end| *end <= MAX_BYTES)
        .ok_or(E::BadSite(at))?;
    if f.reads.insert(at, start..end).is_some() {
        return Err(E::BadSite(at));
    }
    Ok(stride)
}
// Deliberately conservative marker + primitive observation cost, consistent
// with the existing vector-only evidence convention. No calls are emitted.
fn local_cost(
    graph: &PreparedComposedTextGraph<'_>,
    f: &mut TextMachineFrame,
    op: &ByteOp,
    at: TextMachineSite,
) -> Result<usize> {
    let calls = match op {
        ByteOp::Copy { .. } | ByteOp::Project { .. } => 0,
        ByteOp::Move { source, dest } => {
            width(graph, f, *source, OwnerFlavor::Vector, at)?;
            if f.owner(*source) != f.owner(*dest) {
                return Err(E::BadSite(at));
            }
            0
        }
        ByteOp::Empty { owner } | ByteOp::Drop { owner } | ByteOp::Len { owner, .. } => {
            width(graph, f, *owner, OwnerFlavor::Vector, at)?;
            1
        }
        ByteOp::Reserve { owner, target, .. } => {
            let stride = width(graph, f, *owner, OwnerFlavor::Vector, at)?;
            let extent = literal(graph, target, at)?
                .checked_mul(stride)
                .filter(|n| *n <= MAX_BYTES)
                .ok_or(E::BadSite(at))?;
            f.reserves.insert(at, extent);
            if extent == 0 { 1 } else { 2 }
        }
        ByteOp::Push { owner, .. } => {
            2 + width(graph, f, *owner, OwnerFlavor::Vector, at)? as usize
        }
        ByteOp::At { owner, index, .. } => {
            1 + read_range(graph, f, *owner, index, OwnerFlavor::Vector, at)? as usize
        }
    };
    Ok(1 + 2 * calls)
}
fn prepare_frame(
    graph: &PreparedComposedTextGraph<'_>,
    abis: &[TextMachineAbi],
    function: usize,
    next: &mut usize,
    append: Option<&crate::PreparedComposedTextAppendSites<'_>>,
) -> Result<TextMachineFrame> {
    let id = narrow(function)?;
    let source = &graph.verified_module().module().functions[function];
    let body = &graph.frames()[function];
    let mut offset = 0u32;
    let mut slots = Vec::new();
    for (local, d) in source.locals.iter().enumerate() {
        narrow(local)?;
        let (role, width) = match d.kind {
            LocalKind::Value(shape) => (
                TextMachineRole::Copy {
                    shape,
                    mutable: d.mutable,
                },
                graph.layout(shape).ok_or(E::BadFrame(id))?.stride(),
            ),
            LocalKind::Owner(owner) => {
                let layout = graph.layout(owner.shape).ok_or(E::BadFrame(id))?;
                if owner.flavor == OwnerFlavor::Utf8Text
                    && (layout.ty() != &Ty::U8 || layout.stride() != 1)
                {
                    return Err(E::BadFrame(id));
                }
                (
                    TextMachineRole::Owner {
                        owner,
                        mutable: d.mutable,
                    },
                    8,
                )
            }
            LocalKind::Shared(_) | LocalKind::Exclusive(_) => return Err(E::BadFrame(id)),
        };
        if !(1..=MAX_BYTES).contains(&width) {
            return Err(E::BadFrame(id));
        }
        let width = u32::try_from(width).map_err(|_| E::Bounds)?;
        let (reserved_width, end) = aligned_role_geometry(offset, width).ok_or(E::BadFrame(id))?;
        slots.push(TextMachineSlot {
            role,
            offset,
            width,
            reserved_width,
        });
        offset = end;
    }
    if offset as usize != body.frame_bytes || offset.checked_add(8).is_none_or(|v| v > MAX_FRAME) {
        return Err(E::BadFrame(id));
    }
    let mut frame = TextMachineFrame {
        function: id,
        abi: abis[function],
        slots,
        marker_offset: offset,
        markers: BTreeMap::new(),
        calls: BTreeMap::new(),
        returns: BTreeMap::new(),
        conversions: BTreeMap::new(),
        reserves: BTreeMap::new(),
        reads: BTreeMap::new(),
        costs: Vec::new(),
    };
    marker(
        &mut frame,
        site(function, body.entry, None)?,
        TextMachinePhase::Enter,
        next,
    )?;
    for (block, b) in body.blocks.iter().enumerate() {
        let mut cost = 2usize;
        for (i, op) in b.instructions.iter().enumerate() {
            let at = site(function, block, Some(i))?;
            let local = match op {
                ComposedByteInstruction::Local(op) => {
                    marker(&mut frame, at, TextMachinePhase::Local, next)?;
                    local_cost(graph, &mut frame, op, at)?
                }
                ComposedByteInstruction::TextLen { owner, .. }
                | ComposedByteInstruction::TextDrop { owner } => {
                    width(graph, &frame, *owner, OwnerFlavor::Utf8Text, at)?;
                    marker(&mut frame, at, TextMachinePhase::Local, next)?;
                    3
                }
                ComposedByteInstruction::TextAt { owner, index, .. } => {
                    let stride =
                        read_range(graph, &mut frame, *owner, index, OwnerFlavor::Utf8Text, at)?;
                    marker(&mut frame, at, TextMachinePhase::Local, next)?;
                    1 + 2 * (1 + stride as usize)
                }
                ComposedByteInstruction::TextAppend { dst, src, success } => {
                    let meta = append.and_then(|m| m.site(at)).ok_or(E::BadSite(at))?;
                    for (local, role) in [
                        (*dst, meta.destination),
                        (*src, meta.source),
                        (*success, meta.success),
                    ] {
                        let slot = frame.slots.get(local).ok_or(E::BadSite(at))?;
                        if role.local != narrow(local)?
                            || role.offset != slot.offset()
                            || role.width != slot.width()
                        {
                            return Err(E::BadSite(at));
                        }
                    }
                    marker(&mut frame, at, TextMachinePhase::Local, next)?;
                    8
                }
                ComposedByteInstruction::TextMove { source, dest } => {
                    width(graph, &frame, *source, OwnerFlavor::Utf8Text, at)?;
                    if frame.owner(*source) != frame.owner(*dest) || source == dest {
                        return Err(E::BadSite(at));
                    }
                    marker(&mut frame, at, TextMachinePhase::Local, next)?;
                    1
                }
                ComposedByteInstruction::IntoBytes { source, dest } => {
                    width(graph, &frame, *source, OwnerFlavor::Utf8Text, at)?;
                    let owner = frame.owner(*source).ok_or(E::BadSite(at))?;
                    if source == dest || frame.owner(*dest) != Some(OwnerType::vector(owner.shape))
                    {
                        return Err(E::BadSite(at));
                    }
                    frame.conversions.insert(
                        at,
                        TextMachineConversion::IntoBytes {
                            source: narrow(*source)?,
                            dest: narrow(*dest)?,
                        },
                    );
                    marker(&mut frame, at, TextMachinePhase::IntoBytes, next)?;
                    1
                }
                ComposedByteInstruction::OwnerCall { callee, take, dest } => {
                    let callee_abi = *abis.get(*callee).ok_or(E::BadSite(at))?;
                    let dest_owner = frame.owner(*dest).ok_or(E::BadSite(at))?;
                    match (callee_abi, take) {
                        (TextMachineAbi::FreshOwner { owner }, None) if owner == dest_owner => {}
                        (TextMachineAbi::TakeReturnOwner { owner, .. }, Some(source))
                            if owner == dest_owner
                                && source != dest
                                && frame.owner(*source) == Some(owner) => {}
                        _ => return Err(E::BadSite(at)),
                    }
                    frame.calls.insert(
                        at,
                        TextMachineCall {
                            site: at,
                            callee: narrow(*callee)?,
                            take: take.map(narrow).transpose()?,
                            dest: narrow(*dest)?,
                            abi: callee_abi,
                        },
                    );
                    marker(&mut frame, at, TextMachinePhase::Call, next)?;
                    marker(&mut frame, at, TextMachinePhase::Resume, next)?;
                    4
                }
                ComposedByteInstruction::ScopedCall { .. } => return Err(E::BadSite(at)),
            };
            cost = cost.checked_add(local).ok_or(E::Bounds)?;
        }
        let at = site(function, block, None)?;
        match b.exit {
            ComposedByteExit::TryFromUtf8 {
                source,
                ok_dest,
                err_dest,
                ok_block,
                err_block,
            } => {
                let owner = frame
                    .owner(source)
                    .filter(|o| {
                        o.flavor == OwnerFlavor::Vector
                            && graph
                                .layout(o.shape)
                                .is_some_and(|l| l.ty() == &Ty::U8 && l.stride() == 1)
                    })
                    .ok_or(E::BadSite(at))?;
                if source == ok_dest
                    || source == err_dest
                    || ok_dest == err_dest
                    || ok_block == err_block
                    || !frame.immutable_owner(ok_dest, OwnerType::text(owner.shape))
                    || !frame.immutable_owner(err_dest, owner)
                {
                    return Err(E::BadSite(at));
                }
                frame.conversions.insert(
                    at,
                    TextMachineConversion::TryFromUtf8 {
                        source: narrow(source)?,
                        ok_dest: narrow(ok_dest)?,
                        err_dest: narrow(err_dest)?,
                        ok_block: narrow(ok_block)?,
                        err_block: narrow(err_block)?,
                    },
                );
                // The validation marker precedes a read-only helper obligation;
                // exactly one distinct arm marker follows the retag operation.
                marker(&mut frame, at, TextMachinePhase::Utf8Validate, next)?;
                marker(&mut frame, at, TextMachinePhase::Utf8Ok, next)?;
                marker(&mut frame, at, TextMachinePhase::Utf8Err, next)?;
                cost = cost.checked_add(5).ok_or(E::Bounds)?;
            }
            ComposedByteExit::ReturnOwner(local) => {
                let owner = frame.owner(local).ok_or(E::BadSite(at))?;
                if !matches!(frame.abi,TextMachineAbi::FreshOwner{owner:o}|TextMachineAbi::TakeReturnOwner{owner:o,..} if o==owner)
                {
                    return Err(E::BadSite(at));
                }
                frame.returns.insert(at, narrow(local)?);
                marker(&mut frame, at, TextMachinePhase::Return, next)?;
            }
            ComposedByteExit::ReturnScalar(_) => {
                if frame.abi != TextMachineAbi::EntryU8 {
                    return Err(E::BadSite(at));
                }
                marker(&mut frame, at, TextMachinePhase::Return, next)?;
            }
            ComposedByteExit::Goto(_) | ComposedByteExit::Branch { .. } => {}
            ComposedByteExit::ReturnUnit | ComposedByteExit::Mutation(_) => {
                return Err(E::BadSite(at));
            }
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
        Err(E::Bounds)
    } else {
        Ok(b)
    }
}
fn expanded_bound(
    graph: &PreparedComposedTextGraph<'_>,
    frames: &[TextMachineFrame],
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
    let mut bounds = vec![None::<Bound>; body.blocks.len()];
    for &block in body.schedule.iter().rev() {
        let b = &body.blocks[block];
        let mut bound = Bound {
            events: frames[function].costs[block],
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
        let mut suffix = Bound::default();
        for n in successors(&b.exit).into_iter().flatten() {
            let b = bounds[n].ok_or(E::Bounds)?;
            suffix.events = suffix.events.max(b.events);
            suffix.depth = suffix.depth.max(b.depth);
            suffix.activations = suffix.activations.max(b.activations);
        }
        bound.events = bound.events.checked_add(suffix.events).ok_or(E::Bounds)?;
        bound.depth = bound.depth.max(suffix.depth);
        bound.activations = bound
            .activations
            .checked_add(suffix.activations)
            .ok_or(E::Bounds)?;
        bounds[block] = Some(checked_bound(bound)?);
    }
    let mut b = bounds[body.entry].ok_or(E::Bounds)?;
    b.events = b.events.checked_add(2).ok_or(E::Bounds)?;
    b.activations = b.activations.checked_add(1).ok_or(E::Bounds)?;
    active.remove(&function);
    let b = checked_bound(b)?;
    memo[function] = Some(b);
    Ok(b)
}

#[derive(Clone)]
struct Activation {
    function: usize,
    id: usize,
    caller: Option<SequenceModuleSite>,
    arguments: Vec<TypedByteOwnerSnapshot>,
}
enum Pending {
    Enter {
        site: SequenceModuleSite,
        activation: usize,
        call: TextMachineCall,
        arguments: Vec<TypedByteOwnerSnapshot>,
    },
    Resume {
        site: SequenceModuleSite,
        activation: usize,
        dest: u16,
        owner: TypedByteOwnerSnapshot,
    },
}
type Live = BTreeMap<(usize, usize, usize), TypedByteOwnerSnapshot>;
fn key(site: SequenceModuleSite, local: usize) -> (usize, usize, usize) {
    (site.activation, site.function, local)
}
fn same_owner(a: &TypedByteOwnerSnapshot, b: &TypedByteOwnerSnapshot) -> bool {
    a.identity == b.identity
        && a.owner_type() == b.owner_type()
        && a.byte_capacity == b.byte_capacity
        && a.initialized == b.initialized
}
fn snapshot_valid(
    plan: &PreparedComposedTextMachineLayout<'_>,
    s: &TypedByteOwnerSnapshot,
) -> bool {
    let Some(layout) = plan.graph.layout(s.shape) else {
        return false;
    };
    let stride = layout.stride();
    (1..=MAX_BYTES).contains(&stride)
        && s.byte_capacity <= MAX_BYTES
        && s.byte_capacity <= layout.byte_capacity()
        && s.byte_capacity.is_multiple_of(stride)
        && (s.initialized.len() as u64) <= s.byte_capacity
        && (s.initialized.len() as u64).is_multiple_of(stride)
        && s.initialized
            .chunks_exact(stride as usize)
            .all(|b| layout.decode_copy_bytes(b).is_some())
        && (s.flavor == OwnerFlavor::Vector
            || (layout.ty() == &Ty::U8
                && stride == 1
                && std::str::from_utf8(&s.initialized).is_ok()))
}
fn live_map(
    plan: &PreparedComposedTextMachineLayout<'_>,
    step: &ComposedByteStep,
    stack: &[Activation],
) -> Option<Live> {
    if step.live.len() > ir::MAX_LIVE_OWNERS {
        return None;
    }
    let mut live = Live::new();
    let mut ids = BTreeSet::new();
    for row in &step.live {
        if !stack
            .iter()
            .any(|a| a.id == row.activation && a.function == row.function)
            || !ids.insert(row.owner.identity)
            || plan.frames.get(row.function)?.owner(row.owner.local) != Some(row.owner.owner_type())
            || !snapshot_valid(plan, &row.owner)
            || live
                .insert(
                    (row.activation, row.function, row.owner.local),
                    row.owner.clone(),
                )
                .is_some()
        {
            return None;
        }
    }
    Some(live)
}
fn conversion_holds(
    frame: &TextMachineFrame,
    at: TextMachineSite,
    step: &ComposedByteStep,
    previous: &Live,
    actual: &Live,
) -> Option<TextMachinePhase> {
    let ComposedByteEvent::TextConversion {
        source,
        before,
        dest,
        after,
        kind,
    } = &step.event
    else {
        return None;
    };
    if source == dest
        || before.local != *source
        || after.local != *dest
        || before.identity != after.identity
        || before.shape != after.shape
        || before.byte_capacity != after.byte_capacity
        || before.initialized != after.initialized
        || previous.get(&key(step.site, *source)) != Some(before)
        || previous.contains_key(&key(step.site, *dest))
        || frame.owner(*source) != Some(before.owner_type())
        || frame.owner(*dest) != Some(after.owner_type())
    {
        return None;
    }
    let phase = match (frame.conversion(at)?, kind) {
        (
            TextMachineConversion::IntoBytes { source: s, dest: d },
            TextConversionKind::IntoBytes,
        ) if usize::from(s) == *source
            && usize::from(d) == *dest
            && before.flavor == OwnerFlavor::Utf8Text
            && after.flavor == OwnerFlavor::Vector
            && std::str::from_utf8(&before.initialized).is_ok() =>
        {
            TextMachinePhase::IntoBytes
        }
        (
            TextMachineConversion::TryFromUtf8 {
                source: s,
                ok_dest,
                err_dest,
                ..
            },
            TextConversionKind::Utf8Ok | TextConversionKind::Utf8Err,
        ) if usize::from(s) == *source && before.flavor == OwnerFlavor::Vector => {
            frame.utf8_validation(at)?;
            let valid = std::str::from_utf8(&before.initialized).is_ok();
            let (selected, unused, flavor, phase, expected_kind) = if valid {
                (
                    ok_dest,
                    err_dest,
                    OwnerFlavor::Utf8Text,
                    TextMachinePhase::Utf8Ok,
                    TextConversionKind::Utf8Ok,
                )
            } else {
                (
                    err_dest,
                    ok_dest,
                    OwnerFlavor::Vector,
                    TextMachinePhase::Utf8Err,
                    TextConversionKind::Utf8Err,
                )
            };
            if *kind != expected_kind
                || usize::from(selected) != *dest
                || after.flavor != flavor
                || previous.contains_key(&key(step.site, usize::from(unused)))
                || actual.contains_key(&key(step.site, usize::from(unused)))
            {
                return None;
            }
            phase
        }
        _ => return None,
    };
    let mut expected = previous.clone();
    expected.remove(&key(step.site, *source))?;
    expected.insert(key(step.site, *dest), after.clone());
    (expected == *actual).then_some(phase)
}
fn moved(
    step: &ComposedByteStep,
    before: &Live,
    after: &Live,
    source: usize,
    dest: usize,
    identity: u64,
) -> bool {
    let Some(prior) = before.get(&key(step.site, source)) else {
        return false;
    };
    let Some(current) = after.get(&key(step.site, dest)) else {
        return false;
    };
    if prior.identity != identity
        || !same_owner(prior, current)
        || before.contains_key(&key(step.site, dest))
    {
        return false;
    }
    let mut expected = before.clone();
    expected.remove(&key(step.site, source));
    expected.insert(key(step.site, dest), current.clone());
    expected == *after
}
fn local_event_matches(
    plan: &PreparedComposedTextMachineLayout<'_>,
    frame: &TextMachineFrame,
    at: TextMachineSite,
    step: &ComposedByteStep,
    previous: &Live,
    actual: &Live,
) -> bool {
    let Some(op) = at.op.and_then(|op| {
        plan.graph
            .frames()
            .get(usize::from(at.function))?
            .blocks
            .get(usize::from(at.block))?
            .instructions
            .get(usize::from(op))
    }) else {
        return false;
    };
    match (op, &step.event) {
        (
            ComposedByteInstruction::TextLen { owner, dest },
            ComposedByteEvent::TextLen {
                owner: o,
                dest: d,
                length,
            },
        ) => {
            owner == o
                && dest == d
                && previous == actual
                && actual.get(&key(step.site, *o)).is_some_and(|s| {
                    s.flavor == OwnerFlavor::Utf8Text && s.initialized.len() as u64 == *length
                })
        }
        (
            ComposedByteInstruction::TextAt { owner, dest, .. },
            ComposedByteEvent::TextAt {
                owner: o,
                dest: d,
                index,
                value,
            },
        ) => {
            owner == o
                && dest == d
                && previous == actual
                && frame.read_byte_range(at) == index.checked_add(1).map(|end| *index..end)
                && actual.get(&key(step.site, *o)).is_some_and(|s| {
                    s.flavor == OwnerFlavor::Utf8Text
                        && s.shape == value.shape
                        && s.initialized
                            .get(*index as usize)
                            .is_some_and(|b| value.bytes == [*b])
                })
        }
        (
            ComposedByteInstruction::TextAppend { dst, src, .. },
            ComposedByteEvent::TextAppend {
                dst: d,
                src: s,
                before,
                source,
                after,
                ..
            },
        ) => {
            if dst != d
                || src != s
                || previous.get(&key(step.site, *dst)) != Some(before)
                || previous.get(&key(step.site, *src)) != Some(source)
            {
                return false;
            }
            let mut expected = previous.clone();
            expected.insert(key(step.site, *dst), after.clone());
            expected == *actual
        }
        (ComposedByteInstruction::TextDrop { owner }, ComposedByteEvent::TextDrop { retired }) => {
            let mut expected = previous.clone();
            expected
                .remove(&key(step.site, *owner))
                .is_some_and(|s| s == *retired && s.flavor == OwnerFlavor::Utf8Text)
                && expected == *actual
        }
        (
            ComposedByteInstruction::TextMove { source, dest },
            ComposedByteEvent::Operation(ByteEvent::Move {
                source: s,
                dest: d,
                identity,
            }),
        ) => {
            source == s
                && dest == d
                && moved(step, previous, actual, *s, *d, *identity)
                && actual
                    .get(&key(step.site, *d))
                    .is_some_and(|s| s.flavor == OwnerFlavor::Utf8Text)
        }
        (
            ComposedByteInstruction::Local(ByteOp::Move { source, dest }),
            ComposedByteEvent::Operation(ByteEvent::Move {
                source: s,
                dest: d,
                identity,
            }),
        ) => {
            source == s
                && dest == d
                && moved(step, previous, actual, *s, *d, *identity)
                && actual
                    .get(&key(step.site, *d))
                    .is_some_and(|s| s.flavor == OwnerFlavor::Vector)
        }
        (
            ComposedByteInstruction::Local(ByteOp::Copy { dest, .. }),
            ComposedByteEvent::Operation(ByteEvent::Copy { dest: d, .. }),
        ) => dest == d && previous == actual,
        (
            ComposedByteInstruction::Local(ByteOp::Project {
                source,
                field,
                dest,
                ..
            }),
            ComposedByteEvent::Operation(ByteEvent::Project {
                source: s,
                field: f,
                dest: d,
                ..
            }),
        ) => source == s && field == f && dest == d && previous == actual,
        (
            ComposedByteInstruction::Local(ByteOp::Empty { owner }),
            ComposedByteEvent::Operation(ByteEvent::Empty { owner: o }),
        ) => {
            owner == o
                && actual.get(&key(step.site, *o)).is_some_and(|s| {
                    s.flavor == OwnerFlavor::Vector
                        && s.initialized.is_empty()
                        && s.byte_capacity == 0
                })
        }
        (
            ComposedByteInstruction::Local(ByteOp::Drop { owner }),
            ComposedByteEvent::Operation(ByteEvent::Drop { retired }),
        ) => {
            *owner == retired.local
                && previous.get(&key(step.site, *owner)).is_some_and(|s| {
                    s.flavor == OwnerFlavor::Vector
                        && s.identity == retired.identity
                        && s.shape == retired.shape
                        && s.byte_capacity == retired.byte_capacity
                        && s.initialized == retired.initialized
                })
                && !actual.contains_key(&key(step.site, *owner))
        }
        (
            ComposedByteInstruction::Local(ByteOp::Len { owner, dest }),
            ComposedByteEvent::Operation(ByteEvent::Len {
                owner: o, dest: d, ..
            }),
        ) => owner == o && dest == d && previous == actual,
        (
            ComposedByteInstruction::Local(ByteOp::Reserve { owner, .. }),
            ComposedByteEvent::Operation(ByteEvent::Reserve {
                owner: o, target, ..
            }),
        ) => {
            owner == o
                && frame
                    .owner(*owner)
                    .and_then(|o| plan.graph.layout(o.shape))
                    .and_then(|l| target.checked_mul(l.stride()))
                    == frame.reserve_byte_target(at)
        }
        (
            ComposedByteInstruction::Local(ByteOp::Push { owner, .. }),
            ComposedByteEvent::Operation(ByteEvent::Push { owner: o, .. }),
        ) => owner == o,
        (
            ComposedByteInstruction::Local(ByteOp::At { owner, dest, .. }),
            ComposedByteEvent::Operation(ByteEvent::At {
                owner: o,
                dest: d,
                index,
                ..
            }),
        ) => {
            owner == o
                && dest == d
                && previous == actual
                && frame
                    .owner(*owner)
                    .and_then(|o| plan.graph.layout(o.shape))
                    .and_then(|l| {
                        let a = index.checked_mul(l.stride())?;
                        Some(a..a.checked_add(l.stride())?)
                    })
                    == frame.read_byte_range(at)
        }
        _ => false,
    }
}
// All normal model observations must correspond to exact static roles. This
// only checks evidence from the sealed interpreter; it never drives branches.
fn validate_history(
    plan: &PreparedComposedTextMachineLayout<'_>,
    mask: usize,
    responses: &[R],
    report: &crate::ComposedByteReport,
) -> Result<()> {
    let bad = || E::BadHistory(mask);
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
    let mut previous = Live::new();
    for step in &report.steps {
        let at = dynamic_site(step.site)?;
        let frame = plan.frames.get(step.site.function).ok_or_else(bad)?;
        let anticipated = pending.take();
        let mut pop = false;
        let mut enter_movement = None;
        let mut resume_movement = None;
        let phase = match &step.event {
            ComposedByteEvent::Enter { caller, arguments } => {
                if step.site.activation != next
                    || stack.iter().any(|a| a.function == step.site.function)
                {
                    return Err(bad());
                }
                match anticipated {
                    None if next == 0
                        && step.site.function == plan.graph.entry()
                        && caller.is_none()
                        && arguments.is_empty() => {}
                    Some(Pending::Enter {
                        site: call_site,
                        activation,
                        call,
                        arguments: args,
                    }) if *caller == Some(call_site)
                        && activation == next
                        && usize::from(call.callee) == step.site.function
                        && *arguments == args =>
                    {
                        if let TextMachineAbi::TakeReturnOwner { owner, param } = frame.abi {
                            let [value] = arguments.as_slice() else {
                                return Err(bad());
                            };
                            if value.owner_type() != owner {
                                return Err(bad());
                            }
                            enter_movement = Some((
                                key(call_site, value.local),
                                key(step.site, usize::from(param)),
                                value.clone(),
                            ));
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
                TextMachinePhase::Enter
            }
            ComposedByteEvent::Call {
                callee,
                callee_activation,
                arguments,
                dest,
            } => {
                if anticipated.is_some() {
                    return Err(bad());
                }
                let call = *frame.call(at).ok_or_else(bad)?;
                if *callee != usize::from(call.callee)
                    || *dest != usize::from(call.dest)
                    || *callee_activation != next
                    || previous.contains_key(&key(step.site, *dest))
                {
                    return Err(bad());
                }
                match (call.take, arguments.as_slice()) {
                    (None, []) => {}
                    (Some(local), [value])
                        if value.local == usize::from(local)
                            && frame.owner(value.local) == Some(value.owner_type())
                            && previous.get(&key(step.site, value.local)) == Some(value) => {}
                    _ => return Err(bad()),
                }
                pending = Some(Pending::Enter {
                    site: step.site,
                    activation: next,
                    call,
                    arguments: arguments.clone(),
                });
                TextMachinePhase::Call
            }
            ComposedByteEvent::Return {
                caller,
                arguments,
                value,
            } => {
                if anticipated.is_some() {
                    return Err(bad());
                }
                let a = stack.last().ok_or_else(bad)?;
                if *caller != a.caller || *arguments != a.arguments {
                    return Err(bad());
                }
                match (frame.abi, value, caller) {
                    (TextMachineAbi::EntryU8, ComposedByteReturn::Copy(v), None)
                        if stack.len() == 1
                            && step.live.is_empty()
                            && plan
                                .graph
                                .layout(v.shape)
                                .is_some_and(|l| l.ty() == &Ty::U8)
                            && v.bytes == [status] => {}
                    (
                        TextMachineAbi::FreshOwner { owner }
                        | TextMachineAbi::TakeReturnOwner { owner, .. },
                        ComposedByteReturn::Owner(v),
                        Some(caller),
                    ) => {
                        if v.owner_type() != owner
                            || frame.return_owner_local(at).map(usize::from) != Some(v.local)
                            || previous.get(&key(step.site, v.local)) != Some(v)
                        {
                            return Err(bad());
                        }
                        if matches!(frame.abi, TextMachineAbi::TakeReturnOwner { .. })
                            && !matches!(arguments.as_slice(),[arg] if arg.identity==v.identity&&arg.owner_type()==v.owner_type())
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
                            owner: v.clone(),
                        });
                    }
                    _ => return Err(bad()),
                }
                pop = true;
                TextMachinePhase::Return
            }
            ComposedByteEvent::Resume {
                callee_activation,
                dest,
                owner,
            } => {
                let Some(Pending::Resume {
                    site: caller,
                    activation,
                    dest: d,
                    owner: returned,
                }) = anticipated
                else {
                    return Err(bad());
                };
                if caller != step.site
                    || activation != *callee_activation
                    || usize::from(d) != *dest
                    || owner.local != *dest
                    || !same_owner(owner, &returned)
                {
                    return Err(bad());
                }
                let call = frame.call(at).ok_or_else(bad)?;
                resume_movement = Some((
                    (activation, usize::from(call.callee), returned.local),
                    key(step.site, *dest),
                    returned,
                ));
                TextMachinePhase::Resume
            }
            ComposedByteEvent::TextConversion { kind, .. } => {
                if anticipated.is_some() {
                    return Err(bad());
                }
                match kind {
                    TextConversionKind::IntoBytes => TextMachinePhase::IntoBytes,
                    TextConversionKind::Utf8Ok => TextMachinePhase::Utf8Ok,
                    TextConversionKind::Utf8Err => TextMachinePhase::Utf8Err,
                }
            }
            ComposedByteEvent::Operation(event) => {
                if anticipated.is_some() {
                    return Err(bad());
                }
                if let ByteEvent::Reserve {
                    response: Some(r), ..
                } = event
                {
                    if responses.get(consumed) != Some(r) {
                        return Err(bad());
                    }
                    consumed += 1;
                }
                TextMachinePhase::Local
            }
            ComposedByteEvent::TextLen { .. }
            | ComposedByteEvent::TextAt { .. }
            | ComposedByteEvent::TextDrop { .. } => {
                if anticipated.is_some() {
                    return Err(bad());
                }
                TextMachinePhase::Local
            }
            ComposedByteEvent::ScopedEnter { .. }
            | ComposedByteEvent::ScopedCall { .. }
            | ComposedByteEvent::ScopedReturn { .. }
            | ComposedByteEvent::ScopedResume { .. }
            | ComposedByteEvent::LoanStart { .. }
            | ComposedByteEvent::LoanEnd { .. }
            | ComposedByteEvent::Mutation(_) => return Err(bad()),
            ComposedByteEvent::TextAppend { response, .. } => {
                if anticipated.is_some() {
                    return Err(bad());
                }
                if let Some(r) = response {
                    if responses.get(consumed) != Some(r) {
                        return Err(bad());
                    }
                    consumed += 1;
                }
                TextMachinePhase::Local
            }
        };
        let a = stack.last().ok_or_else(bad)?;
        if a.function != step.site.function
            || a.id != step.site.activation
            || frame.marker(at, phase).is_none()
        {
            return Err(bad());
        }
        let actual = live_map(plan, step, &stack).ok_or_else(bad)?;
        match phase {
            TextMachinePhase::Call | TextMachinePhase::Return => {
                if previous != actual {
                    return Err(bad());
                }
            }
            TextMachinePhase::Enter | TextMachinePhase::Resume => {
                let mut expected = previous.clone();
                if let Some((from, to, value)) = enter_movement.or(resume_movement) {
                    let prior = expected.remove(&from).ok_or_else(bad)?;
                    let current = actual.get(&to).ok_or_else(bad)?;
                    if !same_owner(&prior, &value)
                        || !same_owner(current, &value)
                        || expected.insert(to, current.clone()).is_some()
                    {
                        return Err(bad());
                    }
                }
                if expected != actual {
                    return Err(bad());
                }
            }
            TextMachinePhase::IntoBytes | TextMachinePhase::Utf8Ok | TextMachinePhase::Utf8Err => {
                if conversion_holds(frame, at, step, &previous, &actual) != Some(phase) {
                    return Err(bad());
                }
            }
            TextMachinePhase::Local => {
                if !local_event_matches(plan, frame, at, step, &previous, &actual) {
                    return Err(bad());
                }
            }
            // No actual helper execution is part of the mathematical graph.
            TextMachinePhase::Utf8Validate => return Err(bad()),
        }
        previous = actual;
        if pop {
            stack.pop();
        }
    }
    if !stack.is_empty()
        || pending.is_some()
        || next == 0
        || consumed != report.responses_consumed
        || !previous.is_empty()
    {
        return Err(bad());
    }
    Ok(())
}

pub fn prepare_composed_text_machine_layout<'a>(
    graph: &'a PreparedComposedTextGraph<'a>,
) -> Result<PreparedComposedTextMachineLayout<'a>> {
    // Reject even dormant stored append sites until their native ABI and
    // independent decoded observation are implemented.
    for (f, frame) in graph.frames().iter().enumerate() {
        for (b, block) in frame.blocks.iter().enumerate() {
            for (op, instruction) in block.instructions.iter().enumerate() {
                if matches!(instruction, ComposedByteInstruction::TextAppend { .. }) {
                    return Err(E::BadSite(site(f, b, Some(op))?));
                }
            }
        }
    }
    prepare_layout(graph, None)
}

/// Separate sealed append metadata; never exposes the ordinary Text plan.
#[derive(Debug)]
pub struct PreparedComposedTextAppendLayout<'a> {
    common: PreparedComposedTextMachineLayout<'a>,
    append: crate::PreparedComposedTextAppendSites<'a>,
}
impl<'a> PreparedComposedTextAppendLayout<'a> {
    pub fn graph(&self) -> &'a PreparedComposedTextGraph<'a> {
        self.common.graph
    }
    pub fn frames(&self) -> &[TextMachineFrame] {
        self.common.frames()
    }
    pub fn entry(&self) -> u16 {
        self.common.entry()
    }
    pub fn capacity_limit(&self) -> u64 {
        self.common.capacity_limit()
    }
    pub fn max_growth_responses(&self) -> usize {
        self.common.max_growth_responses()
    }
    pub fn event_bound(&self) -> usize {
        self.common.event_bound()
    }
    pub fn max_depth(&self) -> usize {
        self.common.max_depth()
    }
    pub fn max_activations(&self) -> usize {
        self.common.max_activations()
    }
    pub fn append(&self) -> &crate::PreparedComposedTextAppendSites<'a> {
        &self.append
    }
}
pub fn prepare_composed_text_append_layout<'a>(
    graph: &'a PreparedComposedTextGraph<'a>,
) -> Result<PreparedComposedTextAppendLayout<'a>> {
    let append = crate::prepare_composed_text_append_sites(graph)?;
    let common = prepare_layout(graph, Some(&append))?;
    Ok(PreparedComposedTextAppendLayout { common, append })
}
fn prepare_layout<'a>(
    graph: &'a PreparedComposedTextGraph<'a>,
    append: Option<&crate::PreparedComposedTextAppendSites<'_>>,
) -> Result<PreparedComposedTextMachineLayout<'a>> {
    if graph.max_growth_responses() > MAX_GROWTH || graph.trace_bound() > MAX_EVENTS {
        return Err(E::Bounds);
    }
    let module = graph.verified_module().module();
    narrow(module.shapes.len())?;
    narrow(module.functions.len())?;
    let abis = (0..module.functions.len())
        .map(|f| abi(graph, f))
        .collect::<Result<Vec<_>>>()?;
    let mut next = 0;
    let frames = (0..module.functions.len())
        .map(|f| prepare_frame(graph, &abis, f, &mut next, append))
        .collect::<Result<Vec<_>>>()?;
    let explicit_stack_bound = frames
        .iter()
        .try_fold(0u32, |sum, f| sum.checked_add(f.explicit_frame_bytes()))
        .filter(|n| *n <= MAX_FRAME)
        .ok_or(E::Bounds)?;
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
    let plan = PreparedComposedTextMachineLayout {
        graph,
        frames,
        explicit_stack_bound,
        event_bound: bound.events,
        max_depth: bound.depth,
        max_activations: bound.activations,
    };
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
        let report = evaluate_composed_text_graph(graph, &responses);
        validate_history(&plan, mask, &responses, &report)?;
    }
    Ok(plan)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{prepare_composed_text_graph, verify_sequence_module};

    const SOURCE: &str = r#"
#[verified] fn keep(t:String)->String effects [Alloc]
ensures{proof_same_owner(result,old(t))}
ensures{proof_cap(result)==proof_cap(old(t)) && proof_prefix(result)==proof_prefix(old(t))}
{let n:u64=string_byte_len(&t);return t;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==42 || result==43}
{
 let mut bytes:Vec<u8>=vec_empty::<u8>();let peer:Vec<u16>=vec_empty::<u16>();
 let ready:bool=vec_try_reserve(&mut bytes,2);
 if ready{}else{vec_drop(bytes);vec_drop(peer);return 20;}
 let a:bool=vec_try_push(&mut bytes,194);let b:bool=vec_try_push(&mut bytes,128);
 match string_try_from_utf8(bytes) {
  Result::<String,Vec<u8>>::Ok(t)=>{
   let returned:String=keep(t);let b:u8=string_byte_at(&returned,1);
   let raw:Vec<u8>=string_into_bytes(returned);vec_drop(raw);vec_drop(peer);return 42;
  },
  Result::<String,Vec<u8>>::Err(v)=>{vec_drop(v);vec_drop(peer);return 43;},
 }
}
"#;
    fn lower(source: &str) -> ir::SequenceModule {
        ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap()
    }

    #[test]
    fn relative_text_roles_markers_calls_and_both_utf8_arms_are_exact() {
        for valid in [true, false] {
            let source = if valid {
                SOURCE.to_owned()
            } else {
                SOURCE.replace(
                    "vec_try_push(&mut bytes,128)",
                    "vec_try_push(&mut bytes,127)",
                )
            };
            let module = lower(&source);
            let proof = verify_sequence_module(&module).unwrap();
            let graph = prepare_composed_text_graph(&proof).unwrap();
            let plan = prepare_composed_text_machine_layout(&graph).unwrap();
            assert!(std::ptr::eq(plan.graph(), &graph));
            assert_eq!(plan.entry() as usize, module.entry);
            assert_eq!(plan.max_growth_responses(), 1);
            assert_eq!(plan.max_depth(), 2);
            assert_eq!(plan.max_activations(), 2);
            let helper = &plan.frames()[0];
            let TextMachineAbi::TakeReturnOwner { owner, param } = helper.abi() else {
                panic!("String helper ABI")
            };
            assert_eq!(owner.flavor, OwnerFlavor::Utf8Text);
            assert_eq!(module.shapes[owner.shape], Ty::U8);
            assert_eq!(
                helper.slots()[usize::from(param)].role(),
                TextMachineRole::Owner {
                    owner,
                    mutable: false
                }
            );
            let main = &plan.frames()[module.entry];
            let mut locations = main.conversions().collect::<Vec<_>>();
            locations.sort_by_key(|(site, _)| **site);
            assert_eq!(locations.len(), 2);
            let mut saw_utf8 = false;
            let mut saw_retag = false;
            for (at, conversion) in locations {
                match *conversion {
                    TextMachineConversion::TryFromUtf8 {
                        source,
                        ok_dest,
                        err_dest,
                        ok_block,
                        err_block,
                    } => {
                        saw_utf8 = true;
                        assert_eq!(at.op, None);
                        assert_ne!(ok_block, err_block);
                        assert_ne!(ok_dest, err_dest);
                        assert_eq!(
                            main.owner(usize::from(source)),
                            Some(OwnerType::vector(owner.shape))
                        );
                        assert_eq!(main.owner(usize::from(ok_dest)), Some(owner));
                        assert_eq!(
                            main.owner(usize::from(err_dest)),
                            Some(OwnerType::vector(owner.shape))
                        );
                        let markers = [
                            TextMachinePhase::Utf8Validate,
                            TextMachinePhase::Utf8Ok,
                            TextMachinePhase::Utf8Err,
                        ]
                        .map(|p| main.marker(*at, p).unwrap().value);
                        assert_eq!(markers.iter().collect::<BTreeSet<_>>().len(), 3);
                        assert!(main.marker(*at, TextMachinePhase::Local).is_none());
                    }
                    TextMachineConversion::IntoBytes { source, dest } => {
                        saw_retag = true;
                        assert!(at.op.is_some());
                        assert_eq!(main.owner(usize::from(source)), Some(owner));
                        assert_eq!(
                            main.owner(usize::from(dest)),
                            Some(OwnerType::vector(owner.shape))
                        );
                        assert!(main.marker(*at, TextMachinePhase::IntoBytes).is_some());
                        assert!(main.marker(*at, TextMachinePhase::Utf8Validate).is_none());
                    }
                }
            }
            assert!(saw_utf8 && saw_retag);
            assert!(main.reads.values().any(|r| *r == (1..2)));
            let mut marker_ids = BTreeSet::new();
            let mut stack = 0;
            for frame in plan.frames() {
                let mut offset = 0;
                for slot in frame.slots() {
                    assert_eq!(slot.offset(), offset);
                    assert!(slot.offset().is_multiple_of(8));
                    assert!(slot.reserved_width() >= slot.width());
                    offset += slot.reserved_width();
                }
                assert_eq!(offset, frame.marker_offset());
                stack += frame.explicit_frame_bytes();
                for m in frame.markers() {
                    assert_ne!(m.value, 0);
                    assert!(marker_ids.insert(m.value));
                }
            }
            assert_eq!(stack, plan.explicit_stack_bound());
        }
    }

    #[test]
    fn history_rejects_wrong_text_arm_identity_peer_extent_and_marker() {
        let module = lower(SOURCE);
        let proof = verify_sequence_module(&module).unwrap();
        let graph = prepare_composed_text_graph(&proof).unwrap();
        let plan = prepare_composed_text_machine_layout(&graph).unwrap();
        let schedule = [R::Available];
        for mutation in 0..5 {
            let mut report = evaluate_composed_text_graph(&graph, &schedule);
            let step = report
                .steps
                .iter_mut()
                .find(|step| {
                    matches!(
                        step.event,
                        ComposedByteEvent::TextConversion {
                            kind: TextConversionKind::Utf8Ok,
                            ..
                        }
                    )
                })
                .unwrap();
            let ComposedByteEvent::TextConversion {
                source,
                before,
                dest,
                after,
                kind,
            } = &mut step.event
            else {
                unreachable!()
            };
            let selected = *dest;
            match mutation {
                0 => *kind = TextConversionKind::Utf8Err,
                1 => after.identity = before.identity + 99,
                2 => {
                    let peer = step
                        .live
                        .iter_mut()
                        .find(|row| row.owner.local != selected)
                        .unwrap();
                    // A distinct but still well-formed peer state must be
                    // rejected by the exact frame-preservation relation.
                    peer.owner.byte_capacity += 2;
                }
                3 => {
                    after.byte_capacity += 1;
                    let owner = step
                        .live
                        .iter_mut()
                        .find(|row| row.owner.local == selected)
                        .unwrap();
                    owner.owner.byte_capacity += 1;
                }
                _ => *source = selected,
            }
            assert!(
                validate_history(&plan, 0, &schedule, &report).is_err(),
                "wrong retag evidence {mutation}"
            );
        }
        let mut report = evaluate_composed_text_graph(&graph, &schedule);
        let step = report
            .steps
            .iter_mut()
            .find(|step| {
                matches!(
                    step.event,
                    ComposedByteEvent::TextConversion {
                        kind: TextConversionKind::IntoBytes,
                        ..
                    }
                )
            })
            .unwrap();
        step.site.site.op = None;
        assert!(validate_history(&plan, 0, &schedule, &report).is_err());
        let mut scoped = evaluate_composed_text_graph(&graph, &schedule);
        scoped.steps[0].event = ComposedByteEvent::ScopedEnter {
            caller: None,
            arguments: vec![],
        };
        assert!(validate_history(&plan, 0, &schedule, &scoped).is_err());
        let mut incomplete = evaluate_composed_text_graph(&graph, &[]);
        assert!(validate_history(&plan, 0, &[], &incomplete).is_err());
        incomplete.completion = ComposedByteCompletion::Returned(42);
        assert!(validate_history(&plan, 0, &[], &incomplete).is_err());
        assert!(
            checked_bound(Bound {
                events: 4096,
                depth: 8,
                activations: 4096
            })
            .is_ok()
        );
        assert!(
            checked_bound(Bound {
                events: 4097,
                depth: 8,
                activations: 4096
            })
            .is_err()
        );
        assert!(aligned_role_geometry(1, 8).is_none());
        assert!(aligned_role_geometry(u32::MAX - 7, 8).is_none());
    }
}
