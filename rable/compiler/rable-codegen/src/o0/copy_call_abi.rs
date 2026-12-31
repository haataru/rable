//! Source-only, proof-attached private aggregate-call ABI metadata.
//! The existing owned Rable ABI flattens immutable parameters into at most
//! 32 words, including a leading private hidden result address for aggregate
//! returns. This module keeps that convention without exposing pointers as
//! source values. It produces no instructions and authorizes no native file.
use super::asm::{FrameLayout, StackSlot};
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
pub(super) mod fold;
#[cfg(any(test, feature = "own-o0-experimental"))]
pub(super) mod stack_packet;
#[cfg(any(test, feature = "own-o0-stream-report-model"))]
pub(super) mod stream;
use super::copy_abi::CopyShape;
#[cfg(test)]
use super::width_abi::TransportWord;
use super::word_width::WordKind;
use rable_logic::VerifiedProgram;
#[cfg(any(test, feature = "own-o0-experimental"))]
use rable_mir::Program;
use rable_mir::{Expr, ExprKind, Function, Statement, Ty};
use std::collections::{BTreeMap, BTreeSet};

const MAX_WORDS: usize = 32;
const MAX_FRAME: usize = 256;
const MAX_FUNCTIONS: usize = 64;
const MAX_CALL_SITES: usize = 4096;
const MAX_DEPTH: usize = 8;
const MAX_STACK_BYTES: usize = 32 * 1024;
const REG_ARGS: usize = 6;

fn err(reason: &str) -> String {
    format!("private Copy call ABI: {reason}")
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ShapeMode {
    Original,
    #[cfg(any(
        all(test, feature = "own-o0-nominal-abi-catalog"),
        feature = "own-o0-nominal-call-model"
    ))]
    Nominal,
}
impl ShapeMode {
    fn shape(self, ty: &Ty) -> Result<CopyShape<'_>, String> {
        match self {
            Self::Original => CopyShape::new(ty),
            #[cfg(any(
                all(test, feature = "own-o0-nominal-abi-catalog"),
                feature = "own-o0-nominal-call-model"
            ))]
            Self::Nominal => CopyShape::new_nominal_boundary(ty),
        }
    }
}
fn boundary_shape(ty: &Ty, mode: ShapeMode) -> Result<CopyShape<'_>, String> {
    // Match the existing private native signature's by-value scalar-array
    // restriction (local scalar arrays may be wider). Record arrays retain
    // their existing exact bounded MIR layout.
    if let Ty::Array(element, length) = ty
        && WordKind::from_ty(element).is_ok()
        && *length > 16
    {
        return Err(err("by-value scalar array exceeds original ABI's 16 words"));
    }
    mode.shape(ty)
}

#[derive(Clone, Debug)]
pub(super) enum ReturnKind<'p> {
    Scalar(WordKind),
    Hidden(CopyShape<'p>),
}
impl<'p> ReturnKind<'p> {
    fn new(ty: &'p Ty, mode: ShapeMode) -> Result<Self, String> {
        match ty {
            #[cfg(any(
                all(test, feature = "own-o0-nominal-abi-catalog"),
                feature = "own-o0-nominal-call-model"
            ))]
            Ty::Sum { .. } if mode == ShapeMode::Nominal => {
                Ok(Self::Hidden(boundary_shape(ty, mode)?))
            }
            #[cfg(any(
                all(test, feature = "own-o0-nominal-abi-catalog"),
                feature = "own-o0-nominal-call-model"
            ))]
            Ty::Enum { .. } if mode == ShapeMode::Nominal => {
                let shape = boundary_shape(ty, mode)?;
                Ok(Self::Scalar(shape.lanes()[0]))
            }
            Ty::Record { .. } | Ty::Array(..) => Ok(Self::Hidden(boundary_shape(ty, mode)?)),
            _ => WordKind::from_ty(ty)
                .map(Self::Scalar)
                .map_err(|why| format!("Copy call result: {why:?}")),
        }
    }
    fn hidden(&self) -> bool {
        matches!(self, Self::Hidden(_))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum WirePosition {
    /// Ordinal into the assembler's sole SysV register mapping.
    Register(usize),
    /// Fixed pre-CALL outgoing stack argument and the corresponding incoming
    /// displacement from the callee's RBP after saving the old RBP.
    Stack {
        caller_rsp_offset: usize,
        callee_rbp_offset: usize,
    },
}
impl WirePosition {
    pub(super) fn new(ordinal: usize) -> Result<Self, String> {
        if ordinal >= MAX_WORDS {
            return Err(err("wire ordinal outside original 32-word limit"));
        }
        Ok(if ordinal < REG_ARGS {
            Self::Register(ordinal)
        } else {
            let offset = (ordinal - REG_ARGS) * 8;
            Self::Stack {
                caller_rsp_offset: offset,
                callee_rbp_offset: offset + 16,
            }
        })
    }
}

/// A slot span in the sole assembler frame geometry. Ordinary local and
/// stage words descend from RBP. The caller-owned hidden result and outgoing
/// stack-argument blocks instead use ascending addresses, so their word
/// iteration is reversed without changing nominal lane order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct WordBank {
    first: usize,
    count: usize,
}
impl WordBank {
    fn reserve(next: &mut usize, count: usize) -> Result<Self, String> {
        let first = *next;
        *next = next
            .checked_add(count)
            .filter(|&n| n <= MAX_FRAME)
            .ok_or_else(|| err("frame word budget exceeded"))?;
        Ok(Self { first, count })
    }
    pub(super) fn first(self) -> usize {
        self.first
    }
    pub(super) fn count(self) -> usize {
        self.count
    }
    fn at(self, layout: FrameLayout, ordinal: usize) -> Result<StackSlot, String> {
        if ordinal >= self.count {
            return Err(err("lane ordinal outside bank"));
        }
        layout
            .slot(self.first + ordinal)
            .map_err(|why| format!("Copy call bank: {why:?}"))
    }
    fn ascending(self, layout: FrameLayout, ordinal: usize) -> Result<StackSlot, String> {
        if ordinal >= self.count {
            return Err(err("ascending ordinal outside bank"));
        }
        self.at(layout, self.count - 1 - ordinal)
    }
}

#[derive(Clone, Debug)]
struct Parameter<'p> {
    id: usize,
    shape: CopyShape<'p>,
    first_wire: usize,
}

#[derive(Debug)]
struct Signature<'p> {
    mode: ShapeMode,
    source: &'p Function,
    params: Vec<Parameter<'p>>,
    result: ReturnKind<'p>,
    wire_words: usize,
}
impl<'p> Signature<'p> {
    #[cfg(any(test, feature = "own-o0-experimental"))]
    fn new(source: &'p Function) -> Result<Self, String> {
        Self::derive(source, false)
    }
    /// A selected line frame is rederived only through its sealed source
    /// catalog with every original requirement preserved. No fake main.
    fn derive(source: &'p Function, selected: bool) -> Result<Self, String> {
        Self::derive_mode(source, selected, ShapeMode::Original)
    }
    fn derive_mode(source: &'p Function, selected: bool, mode: ShapeMode) -> Result<Self, String> {
        if !source.verified
            || !source.total
            || source.blocks.is_empty()
            || source.entry >= source.blocks.len()
            || source.locals.len() > MAX_FRAME
            || source.params.len() > MAX_FRAME
            || !selected
                && source
                    .requires
                    .iter()
                    .any(|e| e.ty != Ty::Bool || e.kind != ExprKind::Bool(true))
        {
            return Err(err("function outside restricted verified total shape"));
        }
        let result = ReturnKind::new(&source.ret, mode)?;
        if !selected && source.name == "main" && (!source.params.is_empty() || result.hidden()) {
            return Err(err("entry must be parameterless scalar"));
        }
        let mut wire_words = usize::from(result.hidden());
        let mut params = Vec::new();
        let mut seen = BTreeSet::new();
        for &id in &source.params {
            let local = source
                .locals
                .get(id)
                .ok_or_else(|| err("formal local absent"))?;
            if local.mutable || !seen.insert(id) {
                return Err(err("mutable or duplicate formal local"));
            }
            let shape = boundary_shape(&local.ty, mode)?;
            let first_wire = wire_words;
            wire_words = wire_words
                .checked_add(shape.word_count())
                .filter(|&n| n <= MAX_WORDS)
                .ok_or_else(|| {
                    err("signature exceeds original 32 words including hidden result")
                })?;
            params.push(Parameter {
                id,
                shape,
                first_wire,
            });
        }
        Ok(Self {
            mode,
            source,
            params,
            result,
            wire_words,
        })
    }
}

#[derive(Clone, Debug)]
pub(super) struct FormalLane {
    pub(super) ordinal: usize,
    pub(super) position: WirePosition,
    pub(super) kind: WordKind,
    pub(super) received_in: StackSlot,
}
#[derive(Clone, Debug)]
pub(super) struct ParameterIngress<'p> {
    pub(super) formal: usize,
    pub(super) first_wire: usize,
    pub(super) shape: CopyShape<'p>,
    pub(super) lanes: Vec<FormalLane>,
}

#[derive(Debug)]
pub(super) struct CopyCallFrame<'p> {
    mode: ShapeMode,
    source: &'p Function,
    layout: FrameLayout,
    locals: Vec<(WordBank, CopyShape<'p>)>,
    parameters: Vec<ParameterIngress<'p>>,
    result: ReturnKind<'p>,
    scratch: WordBank,
    staging: WordBank,
    result_pointer: Option<WordBank>,
    result_capture: WordBank,
    // Each syntactic hidden-result site owns distinct caller scratch.
    site_buffers: BTreeMap<(usize, usize), WordBank>,
    outgoing: WordBank,
}
impl<'p> CopyCallFrame<'p> {
    fn new(
        signature: &Signature<'p>,
        scratch_words: usize,
        outgoing_wire: usize,
        results: &[(usize, usize, usize)],
    ) -> Result<Self, String> {
        let mut next = 0;
        let mut locals = Vec::new();
        for local in &signature.source.locals {
            let shape = signature.mode.shape(&local.ty)?;
            locals.push((WordBank::reserve(&mut next, shape.word_count())?, shape));
        }
        let scratch = WordBank::reserve(&mut next, scratch_words)?;
        let staging = WordBank::reserve(&mut next, outgoing_wire)?;
        let (result_pointer, capture_count) = match &signature.result {
            ReturnKind::Scalar(_) => (None, 0),
            ReturnKind::Hidden(shape) => {
                (Some(WordBank::reserve(&mut next, 1)?), shape.word_count())
            }
        };
        let result_capture = WordBank::reserve(&mut next, capture_count)?;
        let mut site_buffers = BTreeMap::new();
        for &(block, statement, width) in results {
            // Reserve a private addressable anchor even for an empty result.
            // There are zero data stores/loads to this anchor.
            let buffer = WordBank::reserve(&mut next, width.max(1))?;
            if site_buffers.insert((block, statement), buffer).is_some() {
                return Err(err("duplicate hidden-result call site"));
            }
        }
        let stack_args = outgoing_wire.saturating_sub(REG_ARGS);
        // Keep outgoing stack arguments at aligned pre-call RSP. Reserve
        // alignment padding *before* this block, not underneath it.
        if !(next + stack_args).is_multiple_of(2) {
            WordBank::reserve(&mut next, 1)?;
        }
        let outgoing = WordBank::reserve(&mut next, stack_args)?;
        let layout = FrameLayout::new(next).map_err(|why| format!("Copy call frame: {why:?}"))?;
        if layout.slot_count() != next
            || layout.frame_bytes() as usize != next * 8
            || !next.is_multiple_of(2)
        {
            return Err(err("assembler reservation differs from aligned ABI banks"));
        }
        for i in 0..next {
            let actual = layout
                .slot(i)
                .map_err(|why| format!("Copy call slot: {why:?}"))?;
            if actual.displacement() != -((i as i32 + 1) * 8) {
                return Err(err("assembler displacement differs"));
            }
        }
        let mut parameters = Vec::new();
        for formal in &signature.params {
            let bank = locals
                .get(formal.id)
                .ok_or_else(|| err("formal local bank absent"))?
                .0;
            let mut lanes = Vec::new();
            for (i, &kind) in formal.shape.lanes().iter().enumerate() {
                let ordinal = formal.first_wire + i;
                lanes.push(FormalLane {
                    ordinal,
                    position: WirePosition::new(ordinal)?,
                    kind,
                    received_in: bank.at(layout, i)?,
                });
            }
            parameters.push(ParameterIngress {
                formal: formal.id,
                first_wire: formal.first_wire,
                shape: formal.shape.clone(),
                lanes,
            });
        }
        Ok(Self {
            mode: signature.mode,
            source: signature.source,
            layout,
            locals,
            parameters,
            result: signature.result.clone(),
            scratch,
            staging,
            result_pointer,
            result_capture,
            site_buffers,
            outgoing,
        })
    }
    pub(super) fn source(&self) -> &'p Function {
        self.source
    }
    pub(super) fn layout(&self) -> FrameLayout {
        self.layout
    }
    pub(super) fn parameters(&self) -> &[ParameterIngress<'p>] {
        &self.parameters
    }
    pub(super) fn result_kind(&self) -> &ReturnKind<'p> {
        &self.result
    }
    pub(super) fn activation_bytes(&self) -> usize {
        self.layout.frame_bytes() as usize + 16
    }
    pub(super) fn local_shape(&self, id: usize) -> Result<&CopyShape<'p>, String> {
        self.locals
            .get(id)
            .map(|p| &p.1)
            .ok_or_else(|| err("local shape absent"))
    }
    pub(super) fn local_bank(&self, id: usize) -> Result<WordBank, String> {
        self.locals
            .get(id)
            .map(|p| p.0)
            .ok_or_else(|| err("local bank absent"))
    }
    pub(super) fn local_word(&self, id: usize, lane: usize) -> Result<StackSlot, String> {
        self.local_bank(id)?.at(self.layout, lane)
    }
    pub(super) fn scratch(&self, lane: usize) -> Result<StackSlot, String> {
        self.scratch.at(self.layout, lane)
    }
    pub(super) fn staging(&self, ordinal: usize) -> Result<StackSlot, String> {
        self.staging.at(self.layout, ordinal)
    }
    pub(super) fn outgoing_word(&self, ordinal: usize) -> Result<StackSlot, String> {
        let WirePosition::Stack {
            caller_rsp_offset, ..
        } = WirePosition::new(ordinal)?
        else {
            return Err(err("register argument has no stack transport word"));
        };
        let slot = self
            .outgoing
            .ascending(self.layout, caller_rsp_offset / 8)?;
        let expected = -(self.layout.frame_bytes() as i32) + caller_rsp_offset as i32;
        if slot.displacement() != expected {
            return Err(err("outgoing stack address differs from pre-call RSP"));
        }
        Ok(slot)
    }
    pub(super) fn returned_pointer(&self) -> Result<StackSlot, String> {
        self.result_pointer
            .ok_or_else(|| err("scalar callee has no hidden pointer"))?
            .at(self.layout, 0)
    }
    pub(super) fn result_capture(&self, lane: usize) -> Result<StackSlot, String> {
        self.result_capture.at(self.layout, lane)
    }
    fn hidden_buffer(&self, block: usize, statement: usize) -> Result<WordBank, String> {
        self.site_buffers
            .get(&(block, statement))
            .copied()
            .ok_or_else(|| err("site has no private result buffer"))
    }
}

#[derive(Clone, Debug)]
pub(super) struct Lane {
    pub(super) ordinal: usize,
    pub(super) kind: WordKind,
    pub(super) position: WirePosition,
    pub(super) staged_in: StackSlot,
    pub(super) outgoing: Option<StackSlot>,
    pub(super) received_in: StackSlot,
}
#[cfg(test)]
impl Lane {
    /// Independent validator supplies actual staged/transport/ingress words.
    /// No implicit width normalization, and no inferred observations.
    pub(super) fn observe(
        &self,
        stage: u64,
        transport: u64,
        spill: u64,
    ) -> Result<TransportWord, String> {
        let word = TransportWord::observe(self.kind, stage)?;
        word.require_same(self.kind, transport)?;
        word.require_same(self.kind, spill)?;
        Ok(word)
    }
}

#[derive(Debug)]
pub(super) struct Argument<'p> {
    pub(super) actual: &'p Expr,
    pub(super) formal: usize,
    pub(super) first_wire: usize,
    pub(super) shape: CopyShape<'p>,
    pub(super) lanes: Vec<Lane>,
}
#[cfg(test)]
impl Argument<'_> {
    /// Even a zero-length value retains a source expression and exact
    /// formal ID. Source initialization is checked by MIR lowering.
    pub(super) fn observe(
        &self,
        stage: &[u64],
        wire: &[u64],
        ingress: &[u64],
    ) -> Result<(), String> {
        if stage.len() != self.lanes.len()
            || wire.len() != stage.len()
            || ingress.len() != stage.len()
            || self.shape.word_count() != stage.len()
        {
            return Err(err("argument observation count differs"));
        }
        for (i, lane) in self.lanes.iter().enumerate() {
            lane.observe(stage[i], wire[i], ingress[i])?;
        }
        Ok(())
    }
}

#[derive(Clone, Debug)]
pub(super) struct HiddenResult<'p> {
    pub(super) shape: CopyShape<'p>,
    pub(super) pointer_stage: StackSlot,
    pub(super) pointer_spill: StackSlot,
    /// Base pointer is to lowest machine address, even for an empty value.
    pub(super) base: StackSlot,
    /// Logical order of machine result words at base + 8*i.
    pub(super) buffer: Vec<StackSlot>,
    pub(super) capture: Vec<StackSlot>,
    pub(super) destination: Vec<StackSlot>,
}
#[cfg(test)]
impl HiddenResult<'_> {
    pub(super) fn pointer_at(&self, caller_rbp: u64) -> Result<u64, String> {
        if !caller_rbp.is_multiple_of(16) {
            return Err(err("unaligned caller frame base"));
        }
        caller_rbp
            .checked_sub(u64::from(self.base.displacement().unsigned_abs()))
            .filter(|&ptr| ptr != 0 && ptr.is_multiple_of(8))
            .ok_or_else(|| err("invalid hidden pointer address"))
    }
    pub(super) fn observe_pointer(
        &self,
        caller_rbp: u64,
        staged: u64,
        rdi: u64,
        spilled: u64,
    ) -> Result<(), String> {
        let expected = self.pointer_at(caller_rbp)?;
        if [staged, rdi, spilled] != [expected; 3] {
            return Err(err("hidden pointer transport differs"));
        }
        Ok(())
    }
    pub(super) fn observe_result(
        &self,
        caller_rbp: u64,
        capture: &[u64],
        stores: &[(u64, u64)],
        rax: u64,
        caller_destination: &[u64],
    ) -> Result<(), String> {
        let base = self.pointer_at(caller_rbp)?;
        let observed = self.shape.observe(capture)?;
        if stores.len() != observed.len() || caller_destination.len() != observed.len() || rax != 0
        {
            return Err(err("hidden return count or sentinel differs"));
        }
        for (i, (word, (address, value))) in observed
            .iter()
            .copied()
            .zip(stores.iter().copied())
            .enumerate()
        {
            if base.checked_add((i * 8) as u64) != Some(address) {
                return Err(err("hidden result store not at exact ascending address"));
            }
            word.require_same(word.kind(), value)?;
            word.require_same(word.kind(), caller_destination[i])?;
        }
        Ok(())
    }
}

#[derive(Clone, Debug)]
pub(super) enum SiteResult<'p> {
    Scalar {
        kind: WordKind,
        destination: StackSlot,
    },
    Hidden(HiddenResult<'p>),
}
#[cfg(test)]
impl SiteResult<'_> {
    pub(super) fn observe_scalar(
        &self,
        formal_result: u64,
        rax: u64,
        destination: u64,
    ) -> Result<(), String> {
        let Self::Scalar { kind, .. } = self else {
            return Err(err("not scalar result"));
        };
        let value = TransportWord::observe(*kind, formal_result)?;
        value.require_same(*kind, rax)?;
        value.require_same(*kind, destination)
    }
}

#[derive(Debug)]
pub(super) struct CallSite<'p> {
    pub(super) caller: usize,
    pub(super) callee: usize,
    pub(super) block: usize,
    pub(super) statement: usize,
    pub(super) destination: usize,
    pub(super) wire_words: usize,
    pub(super) arguments: Vec<Argument<'p>>,
    pub(super) result: SiteResult<'p>,
}

fn build_site<'p>(
    caller: usize,
    callee: usize,
    block: usize,
    statement: usize,
    caller_parts: (&Signature<'p>, &CopyCallFrame<'p>),
    callee_parts: (&Signature<'p>, &CopyCallFrame<'p>),
) -> Result<CallSite<'p>, String> {
    let (c, cf) = caller_parts;
    let (h, hf) = callee_parts;
    let Statement::Call {
        function,
        args,
        dest,
    } = &c.source.blocks[block].statements[statement]
    else {
        return Err(err("not original call site"));
    };
    if c.mode != h.mode
        || cf.mode != c.mode
        || hf.mode != h.mode
        || function != &h.source.name
        || args.len() != h.params.len()
        || cf.local_shape(*dest)?.ty() != &h.source.ret
    {
        return Err(err("call exact target, arity or destination differs"));
    }
    let mut arguments = Vec::new();
    for (actual, formal) in args.iter().zip(&h.params) {
        if &actual.ty != formal.shape.ty() {
            return Err(err("actual/formal nominal type differs"));
        }
        let shape = boundary_shape(&actual.ty, h.mode)?;
        if shape.lanes() != formal.shape.lanes() {
            return Err(err("actual/formal lane shape differs"));
        }
        let mut lanes = Vec::new();
        for (i, &kind) in shape.lanes().iter().enumerate() {
            let ordinal = formal.first_wire + i;
            let position = WirePosition::new(ordinal)?;
            let outgoing = match position {
                WirePosition::Register(_) => None,
                WirePosition::Stack { .. } => Some(cf.outgoing_word(ordinal)?),
            };
            lanes.push(Lane {
                ordinal,
                kind,
                position,
                staged_in: cf.staging(ordinal)?,
                outgoing,
                received_in: hf.local_word(formal.id, i)?,
            });
        }
        arguments.push(Argument {
            actual,
            formal: formal.id,
            first_wire: formal.first_wire,
            shape,
            lanes,
        });
    }
    let result = match &h.result {
        ReturnKind::Scalar(kind) => SiteResult::Scalar {
            kind: *kind,
            destination: cf.local_word(*dest, 0)?,
        },
        ReturnKind::Hidden(shape) => {
            let bank = cf.hidden_buffer(block, statement)?;
            let mut buffer = Vec::new();
            let mut capture = Vec::new();
            let mut destination = Vec::new();
            for i in 0..shape.word_count() {
                buffer.push(bank.ascending(cf.layout, i)?);
                capture.push(hf.result_capture(i)?);
                destination.push(cf.local_word(*dest, i)?);
            }
            SiteResult::Hidden(HiddenResult {
                shape: shape.clone(),
                pointer_stage: cf.staging(0)?,
                pointer_spill: hf.returned_pointer()?,
                base: bank.ascending(cf.layout, 0)?,
                buffer,
                capture,
                destination,
            })
        }
    };
    Ok(CallSite {
        caller,
        callee,
        block,
        statement,
        destination: *dest,
        wire_words: h.wire_words,
        arguments,
        result,
    })
}

#[cfg(any(test, feature = "own-o0-experimental"))]
fn visit(
    id: usize,
    edges: &[BTreeSet<usize>],
    frames: &[CopyCallFrame<'_>],
    stack: &mut BTreeSet<usize>,
    done: &mut BTreeMap<usize, (usize, usize)>,
) -> Result<(usize, usize), String> {
    if let Some(&v) = done.get(&id) {
        return Ok(v);
    }
    if stack.len() >= MAX_DEPTH || !stack.insert(id) {
        return Err(err("recursive or excessively deep stored call closure"));
    }
    let mut child_depth = 0;
    let mut child_bytes = 0;
    for &next in &edges[id] {
        let (depth, bytes) = visit(next, edges, frames, stack, done)?;
        child_depth = child_depth.max(depth);
        child_bytes = child_bytes.max(bytes);
    }
    stack.remove(&id);
    let depth = child_depth + 1;
    let bytes = child_bytes
        .checked_add(frames[id].activation_bytes())
        .ok_or_else(|| err("stack budget overflow"))?;
    if depth > MAX_DEPTH || bytes > MAX_STACK_BYTES {
        return Err(err("closed stack budget exceeded"));
    }
    done.insert(id, (depth, bytes));
    Ok((depth, bytes))
}

#[cfg(any(test, feature = "own-o0-experimental"))]
#[derive(Debug)]
struct Catalog<'p> {
    entry: usize,
    frames: Vec<CopyCallFrame<'p>>,
    sites: Vec<CallSite<'p>>,
    depth: usize,
    chain_bytes: usize,
}
#[cfg(any(test, feature = "own-o0-experimental"))]
fn catalog<'p>(program: &'p Program, scratch: &[usize]) -> Result<Catalog<'p>, String> {
    catalog_mode(program, scratch, ShapeMode::Original)
}
#[cfg(any(test, feature = "own-o0-experimental"))]
fn catalog_mode<'p>(
    program: &'p Program,
    scratch: &[usize],
    mode: ShapeMode,
) -> Result<Catalog<'p>, String> {
    let functions = &program.functions;
    if functions.is_empty() || functions.len() > MAX_FUNCTIONS || scratch.len() != functions.len() {
        return Err(err("source closure count or scratch-plan mismatch"));
    }
    let mut ids = BTreeMap::new();
    let mut signatures = Vec::new();
    for (id, function) in functions.iter().enumerate() {
        if ids.insert(function.name.as_str(), id).is_some() {
            return Err(err("duplicate exact source function identity"));
        }
        signatures.push(match mode {
            ShapeMode::Original => Signature::new(function)?,
            #[cfg(any(
                all(test, feature = "own-o0-nominal-abi-catalog"),
                feature = "own-o0-nominal-call-model"
            ))]
            ShapeMode::Nominal => Signature::derive_mode(function, false, mode)?,
        });
    }
    let entry = *ids.get("main").ok_or_else(|| err("missing unique entry"))?;
    let mut max_wire = vec![0; functions.len()];
    let mut buffers = vec![Vec::new(); functions.len()];
    let mut edges = vec![BTreeSet::new(); functions.len()];
    let mut stored = Vec::new();
    for (caller, function) in functions.iter().enumerate() {
        for (block, body) in function.blocks.iter().enumerate() {
            for (statement, op) in body.statements.iter().enumerate() {
                if let Statement::Call { function, args, .. } = op {
                    let callee = *ids
                        .get(function.as_str())
                        .ok_or_else(|| err("unresolved stored call"))?;
                    if callee == entry || args.len() != signatures[callee].params.len() {
                        return Err(err("call to entry or wrong arity"));
                    }
                    let signature = &signatures[callee];
                    max_wire[caller] = max_wire[caller].max(signature.wire_words);
                    if let ReturnKind::Hidden(shape) = &signature.result {
                        buffers[caller].push((block, statement, shape.word_count()));
                    }
                    edges[caller].insert(callee);
                    stored.push((caller, callee, block, statement));
                    if stored.len() > MAX_CALL_SITES {
                        return Err(err("stored call-site budget exceeded"));
                    }
                }
            }
        }
    }
    let frames = signatures
        .iter()
        .enumerate()
        .map(|(i, f)| CopyCallFrame::new(f, scratch[i], max_wire[i], &buffers[i]))
        .collect::<Result<Vec<_>, _>>()?;
    let sites = stored
        .into_iter()
        .map(|(caller, callee, block, statement)| {
            build_site(
                caller,
                callee,
                block,
                statement,
                (&signatures[caller], &frames[caller]),
                (&signatures[callee], &frames[callee]),
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut done = BTreeMap::new();
    let (depth, chain_bytes) = visit(entry, &edges, &frames, &mut BTreeSet::new(), &mut done)?;
    if done.len() != functions.len() {
        return Err(err("disconnected source closure"));
    }
    Ok(Catalog {
        entry,
        frames,
        sites,
        depth,
        chain_bytes,
    })
}

#[cfg(any(test, feature = "own-o0-experimental"))]
#[derive(Debug)]
pub(super) struct CopyCallPlan<'p> {
    proof: &'p VerifiedProgram,
    catalog: Catalog<'p>,
}
#[cfg(any(test, feature = "own-o0-experimental"))]
impl<'p> CopyCallPlan<'p> {
    pub(super) fn from_proof(
        proof: &'p VerifiedProgram,
        scratch: &[usize],
    ) -> Result<Self, String> {
        Ok(Self {
            proof,
            catalog: catalog(proof.program(), scratch)?,
        })
    }
    pub(super) fn proof(&self) -> &'p VerifiedProgram {
        self.proof
    }
    pub(super) fn entry(&self) -> usize {
        self.catalog.entry
    }
    pub(super) fn frame(&self, id: usize) -> Option<&CopyCallFrame<'p>> {
        self.catalog.frames.get(id)
    }
    pub(super) fn sites(&self) -> &[CallSite<'p>] {
        &self.catalog.sites
    }
    pub(super) fn depth(&self) -> usize {
        self.catalog.depth
    }
    pub(super) fn chain_bytes(&self) -> usize {
        self.catalog.chain_bytes
    }
}

/// Separate original checked callback ABI. Stored source IDs remain original
/// and sparse. The existing closed parameterless catalog is not widened.
#[cfg(any(test, feature = "own-o0-line-report-model"))]
#[derive(Debug)]
pub(super) struct SelectedCallAbi<'p> {
    proof: &'p VerifiedProgram,
    entry: usize,
    frames: BTreeMap<usize, CopyCallFrame<'p>>,
    sites: Vec<CallSite<'p>>,
    live: BTreeSet<(usize, usize, usize)>,
    depth: usize,
    chain_bytes: usize,
}
#[cfg(any(test, feature = "own-o0-line-report-model"))]
impl<'p> SelectedCallAbi<'p> {
    pub(super) fn from_line(
        source: super::line_callback_plan::Source<'p>,
        scratch: &BTreeMap<usize, usize>,
    ) -> Result<Self, String> {
        let original = super::line_callback_plan::prepare(source)?;
        let proof = original.ordinary;
        let entry = original.selected;
        if original.frames.is_empty()
            || original.frames.len() > MAX_FUNCTIONS
            || !scratch.keys().eq(original.frames.keys())
            || original.calls.len() > MAX_CALL_SITES
        {
            return Err(err("selected original closure/scratch/site extent differs"));
        }
        let mut signatures = BTreeMap::new();
        for (&id, frame) in &original.frames {
            if frame.id != id
                || !std::ptr::eq(
                    frame.source,
                    proof
                        .program()
                        .functions
                        .get(id)
                        .ok_or_else(|| err("selected original ID absent"))?,
                )
                || frame.contracts.len() != frame.source.requires.len()
                || frame
                    .contracts
                    .iter()
                    .zip(&frame.source.requires)
                    .any(|(c, r)| !std::ptr::eq(c.source, r) || c.predicate.is_none())
            {
                return Err(err(
                    "selected original requirement/source authority differs or unsupported",
                ));
            }
            signatures.insert(id, Signature::derive(frame.source, true)?);
        }
        let root = &signatures[&entry];
        if root.result.hidden()
            || root.wire_words > 6
            || root
                .params
                .iter()
                .any(|p| WordKind::from_ty(p.shape.ty()).is_err())
        {
            return Err(err(
                "selected external root is not original bounded scalar ABI",
            ));
        }
        let mut max_wire = BTreeMap::new();
        let mut buffers = BTreeMap::<usize, Vec<(usize, usize, usize)>>::new();
        let mut edges = BTreeMap::<usize, BTreeSet<usize>>::new();
        let mut seen = BTreeSet::new();
        let mut live = BTreeSet::new();
        for c in &original.calls {
            let identity = (c.caller, c.block, c.statement);
            let caller = signatures
                .get(&c.caller)
                .ok_or_else(|| err("selected original caller absent"))?;
            let callee = signatures
                .get(&c.callee)
                .ok_or_else(|| err("selected original callee absent"))?;
            let Statement::Call {
                function,
                args,
                dest,
            } = caller
                .source
                .blocks
                .get(c.block)
                .and_then(|b| b.statements.get(c.statement))
                .ok_or_else(|| err("selected stored site absent"))?
            else {
                return Err(err("selected stored site is not call"));
            };
            if c.callee == entry
                || !seen.insert(identity)
                || function != &callee.source.name
                || *dest != c.destination
                || !std::ptr::eq(args.as_slice(), c.arguments)
                || !std::ptr::eq(c.requires, callee.source.requires.as_slice())
                || c.live == proof.block_unreachable(&caller.source.name, c.block)
            {
                return Err(err("selected exact stored call identity differs"));
            }
            if c.live {
                live.insert(identity);
            }
            max_wire
                .entry(c.caller)
                .and_modify(|n: &mut usize| *n = (*n).max(callee.wire_words))
                .or_insert(callee.wire_words);
            if let ReturnKind::Hidden(shape) = &callee.result {
                buffers.entry(c.caller).or_default().push((
                    c.block,
                    c.statement,
                    shape.word_count(),
                ));
            }
            edges.entry(c.caller).or_default().insert(c.callee);
        }
        let frames = signatures
            .iter()
            .map(|(&id, s)| {
                Ok((
                    id,
                    CopyCallFrame::new(
                        s,
                        scratch[&id],
                        max_wire.get(&id).copied().unwrap_or(0),
                        buffers.get(&id).map_or(&[], Vec::as_slice),
                    )?,
                ))
            })
            .collect::<Result<BTreeMap<_, _>, String>>()?;
        let sites = original
            .calls
            .iter()
            .map(|c| {
                build_site(
                    c.caller,
                    c.callee,
                    c.block,
                    c.statement,
                    (&signatures[&c.caller], &frames[&c.caller]),
                    (&signatures[&c.callee], &frames[&c.callee]),
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        fn depth(
            id: usize,
            edges: &BTreeMap<usize, BTreeSet<usize>>,
            frames: &BTreeMap<usize, CopyCallFrame<'_>>,
            active: &mut BTreeSet<usize>,
            done: &mut BTreeMap<usize, (usize, usize)>,
        ) -> Result<(usize, usize), String> {
            if let Some(&v) = done.get(&id) {
                return Ok(v);
            }
            if active.len() >= MAX_DEPTH || !active.insert(id) {
                return Err(err("recursive or excessively deep selected closure"));
            }
            let mut deepest = 0;
            let mut largest = 0;
            if let Some(s) = edges.get(&id) {
                for &c in s {
                    let (d, b) = depth(c, edges, frames, active, done)?;
                    deepest = deepest.max(d);
                    largest = largest.max(b);
                }
            }
            active.remove(&id);
            let words = largest
                .checked_add(
                    frames
                        .get(&id)
                        .ok_or_else(|| err("selected frame absent"))?
                        .activation_bytes(),
                )
                .ok_or_else(|| err("selected stack extent overflow"))?;
            let d = deepest + 1;
            if d > MAX_DEPTH || words > MAX_STACK_BYTES {
                return Err(err("selected stack chain exceeds original bound"));
            }
            done.insert(id, (d, words));
            Ok((d, words))
        }
        let mut done = BTreeMap::new();
        let (depth, chain_bytes) = depth(entry, &edges, &frames, &mut BTreeSet::new(), &mut done)?;
        if done.len() != frames.len() {
            return Err(err("selected stored closure disconnected"));
        }
        Ok(Self {
            proof,
            entry,
            frames,
            sites,
            live,
            depth,
            chain_bytes,
        })
    }
    pub(super) fn proof(&self) -> &'p VerifiedProgram {
        self.proof
    }
    pub(super) fn entry(&self) -> usize {
        self.entry
    }
    pub(super) fn frames(&self) -> &BTreeMap<usize, CopyCallFrame<'p>> {
        &self.frames
    }
    pub(super) fn frame(&self, id: usize) -> Option<&CopyCallFrame<'p>> {
        self.frames.get(&id)
    }
    pub(super) fn sites(&self) -> &[CallSite<'p>] {
        &self.sites
    }
    pub(super) fn live(&self, site: &CallSite<'_>) -> bool {
        self.live
            .contains(&(site.caller, site.block, site.statement))
    }
    pub(super) fn depth(&self) -> usize {
        self.depth
    }
    pub(super) fn chain_bytes(&self) -> usize {
        self.chain_bytes
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::{BasicBlock, Local, Terminator};

    fn function(name: &str, types: &[Ty], params: &[usize], ret: Ty) -> Function {
        Function {
            name: name.into(),
            locals: types
                .iter()
                .enumerate()
                .map(|(i, ty)| Local {
                    name: format!("v{i}"),
                    ty: ty.clone(),
                    mutable: false,
                })
                .collect(),
            params: params.to_vec(),
            ret,
            entry: 0,
            blocks: vec![BasicBlock {
                statements: vec![],
                terminator: Terminator::Unreachable,
                invariants: vec![],
                decreases: None,
            }],
            requires: vec![],
            ensures: vec![],
            verified: true,
            total: true,
        }
    }
    fn pair(name: &str) -> Ty {
        Ty::Record {
            name: name.into(),
            fields: vec![("value".into(), Ty::I16), ("active".into(), Ty::Bool)],
        }
    }
    fn array(ty: Ty, len: usize) -> Ty {
        Ty::Array(Box::new(ty), len)
    }
    fn call(target: &str, dest: usize, arguments: &[Ty]) -> Statement {
        Statement::Call {
            function: target.into(),
            dest,
            args: arguments
                .iter()
                .enumerate()
                .map(|(i, ty)| Expr {
                    ty: ty.clone(),
                    kind: ExprKind::Local(i),
                })
                .collect(),
        }
    }

    #[test]
    fn exact_hidden_result_and_named_argument_transport() {
        let a = pair("Sample");
        let empty = array(pair("Peer"), 0);
        let mut main = function(
            "main",
            &[a.clone(), Ty::U8, a.clone(), empty.clone()],
            &[],
            Ty::U64,
        );
        let helper = function(
            "relay",
            &[a.clone(), Ty::U8, empty.clone()],
            &[2, 0, 1],
            a.clone(),
        );
        main.blocks[0]
            .statements
            .push(call("relay", 2, &[empty.clone(), a.clone(), Ty::U8]));
        main.blocks[0]
            .statements
            .push(call("relay", 0, &[empty, a.clone(), Ty::U8]));
        let p = Program {
            functions: vec![helper, main],
        };
        let c = catalog(&p, &[3, 5]).unwrap();
        assert_eq!((c.entry, c.depth), (1, 2));
        let caller = &c.frames[1];
        let callee = &c.frames[0];
        let s = &c.sites[0];
        assert_eq!(
            (
                s.caller,
                s.callee,
                s.block,
                s.statement,
                s.destination,
                s.wire_words
            ),
            (1, 0, 0, 0, 2, 4)
        );
        let [empty, arg, scalar] = s.arguments.as_slice() else {
            panic!("three exact arguments");
        };
        assert_eq!(
            (empty.formal, empty.first_wire, empty.lanes.len()),
            (2, 1, 0)
        );
        assert!(empty.observe(&[], &[], &[]).is_ok());
        assert_eq!((arg.formal, arg.first_wire), (0, 1));
        assert_eq!(scalar.formal, 1);
        assert!(matches!(callee.result_kind(), ReturnKind::Hidden(_)));
        assert!(matches!(caller.result_kind(), ReturnKind::Scalar(_)));
        let [empty_formal, pair_formal, scalar_formal] = callee.parameters() else {
            panic!("three formal ingress plans")
        };
        assert_eq!(
            (
                empty_formal.formal,
                empty_formal.first_wire,
                empty_formal.lanes.len()
            ),
            (2, 1, 0)
        );
        assert_eq!(pair_formal.shape.ty(), &a);
        assert_eq!(scalar_formal.formal, 1);
        for (incoming, planned) in pair_formal.lanes.iter().zip(&arg.lanes) {
            assert_eq!(incoming.ordinal, planned.ordinal);
            assert_eq!(incoming.position, planned.position);
            assert_eq!(incoming.kind, planned.kind);
            assert_eq!(incoming.received_in, planned.received_in);
        }
        assert!(std::ptr::eq(
            arg.actual,
            if let Statement::Call { args, .. } = &p.functions[1].blocks[0].statements[0] {
                &args[1]
            } else {
                panic!("missing call")
            }
        ));
        assert_eq!(arg.lanes[0].ordinal, 1);
        assert_eq!(arg.lanes[0].position, WirePosition::Register(1));
        assert_eq!(arg.lanes[0].staged_in, caller.staging(1).unwrap());
        assert_eq!(arg.lanes[0].received_in, callee.local_word(0, 0).unwrap());
        assert!(arg.lanes[0].outgoing.is_none());
        let signed = (-42i64) as u64;
        assert!(
            arg.observe(&[signed, 1], &[signed, 1], &[signed, 1])
                .is_ok()
        );
        assert!(
            arg.observe(&[signed, 1], &[signed, 1], &[signed, 2])
                .is_err()
        );
        assert!(arg.observe(&[65494, 1], &[65494, 1], &[65494, 1]).is_err());
        let SiteResult::Hidden(h) = &s.result else {
            panic!("hidden expected")
        };
        let SiteResult::Hidden(h2) = &c.sites[1].result else {
            panic!("hidden expected")
        };
        assert_eq!(h.pointer_stage, caller.staging(0).unwrap());
        assert_eq!(h.pointer_spill, callee.returned_pointer().unwrap());
        assert_ne!(h.base, h2.base);
        assert_eq!(h.buffer[1].displacement() - h.buffer[0].displacement(), 8);
        assert_eq!(
            h.capture[1].displacement() - h.capture[0].displacement(),
            -8
        );
        assert_eq!(h.destination[0], caller.local_word(2, 0).unwrap());
        assert_eq!(h.shape.ty(), &a);
        let rbp = 0x10000;
        let address = h.pointer_at(rbp).unwrap();
        assert_eq!(
            address,
            rbp - u64::from(h.base.displacement().unsigned_abs())
        );
        assert!(h.observe_pointer(rbp, address, address, address).is_ok());
        assert!(
            h.observe_pointer(rbp, address, address, address + 8)
                .is_err()
        );
        assert!(
            h.observe_result(
                rbp,
                &[signed, 1],
                &[(address, signed), (address + 8, 1)],
                0,
                &[signed, 1]
            )
            .is_ok()
        );
        assert!(
            h.observe_result(
                rbp,
                &[signed, 1],
                &[(address, signed), (address + 16, 1)],
                0,
                &[signed, 1]
            )
            .is_err()
        );
        assert!(
            h.observe_result(
                rbp,
                &[signed, 1],
                &[(address, signed), (address + 8, 1)],
                1,
                &[signed, 1]
            )
            .is_err()
        );
        assert!(
            h.observe_result(
                rbp,
                &[signed, 1],
                &[(address, signed), (address + 8, 1)],
                0,
                &[signed, 0]
            )
            .is_err()
        );
        let locals = caller.local_bank(2).unwrap();
        assert_eq!(locals.count(), 2);
        assert_eq!(locals.first(), 3);
        assert_eq!(caller.local_shape(2).unwrap().ty(), &a);
        assert!(caller.scratch(5).is_err());
        assert!(caller.scratch(0).is_ok());
        assert_eq!(
            c.chain_bytes,
            caller.activation_bytes() + callee.activation_bytes()
        );
    }

    #[test]
    fn exact_thirty_two_words_and_empty_hidden_result() {
        let wide = array(pair("Wide"), 15); // 30 lanes
        let empty = array(Ty::I8, 0);
        let mut main = function(
            "main",
            &[wide.clone(), Ty::Bool, empty.clone()],
            &[],
            Ty::U64,
        );
        let helper = function("wide", &[wide.clone(), Ty::Bool], &[0, 1], empty.clone());
        main.blocks[0]
            .statements
            .push(call("wide", 2, &[wide.clone(), Ty::Bool]));
        let p = Program {
            functions: vec![main, helper],
        };
        let c = catalog(&p, &[5, 3]).unwrap();
        let s = &c.sites[0];
        let caller = &c.frames[0];
        let callee = &c.frames[1];
        assert_eq!(s.wire_words, 32);
        assert!(caller.layout().frame_bytes().is_multiple_of(16));
        for (i, lane) in s.arguments[0]
            .lanes
            .iter()
            .chain(&s.arguments[1].lanes)
            .enumerate()
        {
            let ordinal = i + 1;
            assert_eq!(lane.ordinal, ordinal);
            if ordinal < 6 {
                assert_eq!(lane.position, WirePosition::Register(ordinal));
                assert!(lane.outgoing.is_none());
            } else {
                let offset = (ordinal - 6) * 8;
                assert_eq!(
                    lane.position,
                    WirePosition::Stack {
                        caller_rsp_offset: offset,
                        callee_rbp_offset: offset + 16
                    }
                );
                assert_eq!(
                    lane.outgoing.unwrap().displacement(),
                    -(caller.layout().frame_bytes() as i32) + offset as i32
                );
            }
        }
        let SiteResult::Hidden(h) = &s.result else {
            panic!("hidden empty expected")
        };
        assert!(h.buffer.is_empty() && h.capture.is_empty() && h.destination.is_empty());
        assert!(callee.result_capture(0).is_err());
        let address = h.pointer_at(0x10000).unwrap();
        assert!(
            h.observe_pointer(0x10000, address, address, address)
                .is_ok()
        );
        assert!(h.observe_result(0x10000, &[], &[], 0, &[]).is_ok());
        assert!(
            h.observe_result(0x10000, &[], &[(address, 0)], 0, &[])
                .is_err()
        );
        assert!(caller.outgoing_word(5).is_err());
        assert!(caller.outgoing_word(32).is_err());
        let mut bad = p.clone();
        bad.functions[1].params.push(2);
        bad.functions[1].locals.push(Local {
            name: "too_much".into(),
            ty: Ty::U8,
            mutable: false,
        });
        assert!(catalog(&bad, &[5, 3]).is_err());
    }

    #[test]
    fn nominal_graph_and_scalar_result_fail_closed() {
        let a = pair("Sample");
        let b = pair("Peer");
        let mut main = function("main", &[a.clone(), Ty::I8], &[], Ty::U64);
        let helper = function("scalar", std::slice::from_ref(&a), &[0], Ty::I8);
        main.blocks[0].statements.push(call("scalar", 1, &[a]));
        let p = Program {
            functions: vec![main, helper],
        };
        let c = catalog(&p, &[2, 1]).unwrap();
        let result = &c.sites[0].result;
        let SiteResult::Scalar { kind, destination } = result else {
            panic!("scalar expected")
        };
        assert_eq!(*kind, WordKind::from_ty(&Ty::I8).unwrap());
        assert_eq!(*destination, c.frames[0].local_word(1, 0).unwrap());
        assert!(result.observe_scalar(u64::MAX, u64::MAX, u64::MAX).is_ok());
        assert!(result.observe_scalar(255, 255, 255).is_err());
        let mut bad = p.clone();
        if let Statement::Call { args, .. } = &mut bad.functions[0].blocks[0].statements[0] {
            args[0].ty = b;
        }
        assert!(catalog(&bad, &[2, 1]).is_err());
        let mut bad = p.clone();
        bad.functions[0].blocks[0]
            .statements
            .push(call("foreign", 1, &[]));
        assert!(catalog(&bad, &[2, 1]).is_err());
        let mut bad = p.clone();
        bad.functions[1].blocks[0]
            .statements
            .push(call("scalar", 0, &[pair("Sample")]));
        assert!(catalog(&bad, &[2, 1]).is_err());
        let mut bad = p.clone();
        bad.functions[1].locals[0].ty = array(Ty::U8, 17);
        assert!(catalog(&bad, &[2, 1]).is_err());
        assert!(catalog(&p, &[256, 1]).is_err());
    }

    #[test]
    fn exact_sealed_source_identity_not_emission_admission() {
        let parsed = rable_syntax::parse(
            r#"
#[verified] #[total] fn id(input:u64)->u64 ensures {result==input} { return input; }
#[verified] #[total] fn main()->u64 ensures {result==42} { return id(42); }
"#,
        )
        .unwrap();
        let program = rable_mir::lower(&parsed).unwrap();
        let proof = rable_logic::verify(&program).verified.unwrap();
        let plan = CopyCallPlan::from_proof(&proof, &[1, 2]).unwrap();
        assert!(std::ptr::eq(plan.proof(), &proof));
        let entry = plan.entry();
        assert!(std::ptr::eq(
            plan.frame(entry).unwrap().source(),
            &proof.program().functions[entry]
        ));
        assert_eq!(plan.sites().len(), 1);
        assert_eq!(plan.depth(), 2);
        assert!(plan.chain_bytes() >= 32);
        assert!(plan.frame(2).is_none());
    }
    #[test]
    fn real_verified_aggregate_source_is_bound_without_emitting() {
        let parsed = rable_syntax::parse(r#"
#[verified] #[total] fn relay(a:[u64;2])->[u64;2] ensures {result[0]==a[0] && result[1]==a[1]} { return a; }
#[verified] #[total] fn main()->u64 ensures {result==42} { let a:[u64;2]=[42,7]; let b:[u64;2]=relay(a); return b[0]; }
"#).unwrap();
        let program = rable_mir::lower(&parsed).unwrap();
        let report = rable_logic::verify(&program);
        let proof = report
            .verified
            .unwrap_or_else(|| panic!("{:?}", report.findings));
        let plan = CopyCallPlan::from_proof(&proof, &[1, 2]).unwrap();
        assert_eq!(plan.sites().len(), 1);
        let site = &plan.sites()[0];
        assert_eq!(site.wire_words, 3);
        assert!(
            site.arguments[0]
                .observe(&[42, 7], &[42, 7], &[42, 7])
                .is_ok()
        );
        let SiteResult::Hidden(result) = &site.result else {
            panic!("aggregate output expected");
        };
        let address = result.pointer_at(0x10000).unwrap();
        assert!(
            result
                .observe_result(
                    0x10000,
                    &[42, 7],
                    &[(address, 42), (address + 8, 7)],
                    0,
                    &[42, 7]
                )
                .is_ok()
        );
    }
}

#[cfg(any(
    all(test, feature = "own-o0-nominal-abi-catalog"),
    feature = "own-o0-nominal-call-model"
))]
#[path = "nominal_abi_catalog.rs"]
pub(in crate::o0) mod nominal_abi_catalog;
