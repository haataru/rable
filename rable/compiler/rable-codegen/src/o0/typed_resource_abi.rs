//! One private O0 frame/transport adapter over the existing separately
//! sealed typed sequence machine models. No conversion between profiles,
//! new verifier, observer, allocation runtime, native admission or host code.
//! Typed heap elements and Copy frame cells are dense little-endian bytes,
//! unlike the ordinary pure MIR full-word Copy ABI. Shape IDs are nominal.
use super::asm::{FrameLayout, StackSlot};
use rable_logic::{
    ComposedByteFrame, ComposedMachineAbi, ComposedMachineFrame, ComposedMachinePhase,
    NativeSequenceLayout, PreparedComposedMutationMachineLayout, PreparedComposedTextAppendLayout,
    PreparedComposedTextMachineLayout, PreparedComposedTypedMachineLayout,
    PreparedScopedLoanMachineLayout, PreparedScopedPairMachineLayout, ScopedLoanMachineAbi,
    ScopedLoanMachineFrame, ScopedLoanMachinePhase, ScopedLoanMachineRole, ScopedPairMachineAbi,
    ScopedPairMachineFrame, TextMachineAbi, TextMachineFrame, TextMachinePhase, TextMachineRole,
    TypedMachineRole, VerifiedSequenceModule,
};
use rable_mir::{Ty, owned_sequence as ir};
use rable_semantics::TypedGraphShape;
use std::collections::BTreeSet;
#[cfg(test)]
use std::ops::Range;

const CAP: u64 = 64;
const FIXED_PRIVATE_WORDS: usize = 8; // four ABI stages, two Take/loan snapshots, two scratch
fn err(reason: &str) -> String {
    format!("private typed resource O0 ABI: {reason}")
}

#[derive(Clone, Copy, Debug)]
pub(super) enum TypedProfile<'a> {
    Vector(&'a PreparedComposedTypedMachineLayout<'a>),
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared typed ABI match retains test-only effect profile"
        )
    )]
    Mutation(&'a PreparedComposedMutationMachineLayout<'a>),
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared typed ABI match retains test-only effect profile"
        )
    )]
    Text(&'a PreparedComposedTextMachineLayout<'a>),
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared typed ABI match retains test-only effect profile"
        )
    )]
    TextAppend(&'a PreparedComposedTextAppendLayout<'a>),
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared typed ABI match retains test-only effect profile"
        )
    )]
    Loan(&'a PreparedScopedLoanMachineLayout<'a>),
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "shared typed ABI match retains test-only effect profile"
        )
    )]
    Pair(&'a PreparedScopedPairMachineLayout<'a>),
}
macro_rules! profile_access {
    ($name:ident,$ty:ty,$method:ident) => {
        fn $name(self) -> $ty {
            match self {
                Self::Vector(p) => p.$method(),
                Self::Mutation(p) => p.$method(),
                Self::Text(p) => p.$method(),
                Self::TextAppend(p) => p.$method(),
                Self::Loan(p) => p.$method(),
                Self::Pair(p) => p.$method(),
            }
        }
    };
}
impl<'a> TypedProfile<'a> {
    profile_access!(entry, u16, entry);
    profile_access!(max_growth, usize, max_growth_responses);
    profile_access!(events, usize, event_bound);
    profile_access!(depth, usize, max_depth);
    profile_access!(activations, usize, max_activations);
    fn verified(self) -> &'a VerifiedSequenceModule {
        match self {
            Self::Vector(p) => p.graph().verified_module(),
            Self::Mutation(p) => p.graph().verified_module(),
            Self::Text(p) => p.graph().verified_module(),
            Self::TextAppend(p) => p.graph().verified_module(),
            Self::Loan(p) => p.graph().verified_module(),
            Self::Pair(p) => p.graph().verified_module(),
        }
    }
    fn byte_frames(self) -> &'a [ComposedByteFrame] {
        match self {
            Self::Vector(p) => p.graph().frames(),
            Self::Mutation(p) => p.graph().frames(),
            Self::Text(p) => p.graph().frames(),
            Self::TextAppend(p) => p.graph().frames(),
            Self::Loan(p) => p.graph().frames(),
            Self::Pair(p) => p.graph().frames(),
        }
    }
    fn layout(self, id: usize) -> Option<&'a NativeSequenceLayout<'a>> {
        match self {
            Self::Vector(p) => p.graph().layout(id),
            Self::Mutation(p) => p.graph().layout(id),
            Self::Text(p) => p.graph().layout(id),
            Self::TextAppend(p) => p.graph().layout(id),
            Self::Loan(p) => p.graph().layout(id),
            Self::Pair(p) => p.graph().layout(id),
        }
    }
    fn evidence(self, id: usize) -> Option<FrameEvidence<'a>> {
        Some(match self {
            Self::Vector(p) => FrameEvidence::Vector(p.frames().get(id)?),
            Self::Mutation(p) => FrameEvidence::Mutation(p.frames().get(id)?),
            Self::Text(p) => FrameEvidence::Text(p.frames().get(id)?),
            Self::TextAppend(p) => FrameEvidence::TextAppend(p.frames().get(id)?),
            Self::Loan(p) => FrameEvidence::Loan(p.frames().get(id)?),
            Self::Pair(p) => FrameEvidence::Pair(p.frames().get(id)?),
        })
    }
    pub(super) fn primitive(self, operation: TypedPrimitive) -> Result<PrimitiveSpec, String> {
        let allowed = match operation {
            TypedPrimitive::Write | TypedPrimitive::TruncateTail => {
                matches!(self, Self::Mutation(_))
            }
            TypedPrimitive::Utf8Valid => matches!(self, Self::Text(_) | Self::TextAppend(_)),
            TypedPrimitive::Append => matches!(self, Self::TextAppend(_)),
            _ => true,
        };
        if !allowed {
            return Err(err("primitive outside selected original profile"));
        }
        Ok(PrimitiveSpec { operation })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum TypedPrimitive {
    New,
    Cap,
    Grow,
    Push,
    Read,
    Write,
    Len,
    Release,
    TruncateTail,
    Utf8Valid,
    Append,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[cfg(test)]
pub(super) enum PrimitiveResult {
    Token(u64),
    Extent(u64),
    Byte(u8),
    Bool(bool),
    Success(bool),
    Unit,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct PrimitiveSpec {
    pub(super) operation: TypedPrimitive,
}
impl PrimitiveSpec {
    pub(super) fn signature(self) -> (&'static str, usize) {
        use TypedPrimitive::*;
        match self.operation {
            New => crate::buffer_link::FUNCTIONS[0],
            Grow => crate::buffer_link::FUNCTIONS[1],
            Push => crate::buffer_link::FUNCTIONS[2],
            Read => crate::buffer_link::FUNCTIONS[3],
            Write => crate::buffer_link::FUNCTIONS[4],
            Len => crate::buffer_link::FUNCTIONS[5],
            Cap => crate::buffer_link::FUNCTIONS[6],
            Release => crate::buffer_link::FUNCTIONS[7],
            TruncateTail => ("rable_buffer_truncate_tail", 3),
            Utf8Valid => crate::buffer_link::UTF8_FUNCTION,
            Append => crate::buffer_link::APPEND_FUNCTION,
        }
    }
    /// Representation checks only. The exact observer independently checks
    /// token liveness, source packet, allocation histories and actual writes.
    #[cfg(test)]
    pub(super) fn args(self, words: &[u64]) -> Result<(), String> {
        if words.len() != self.signature().1 {
            return Err(err("runtime argument arity differs"));
        }
        use TypedPrimitive::*;
        if self.operation == New {
            if words != [0] {
                return Err(err("New must use empty capacity"));
            }
            return Ok(());
        }
        token(words[0])?;
        match self.operation {
            Grow if !(1..=CAP).contains(&words[1]) => {
                Err(err("growth byte target outside profile"))
            }
            Push if words[1] > 255 => Err(err("push byte noncanonical")),
            Read if words[1] >= CAP => Err(err("read byte offset outside profile")),
            Write if words[1] >= CAP || words[2] > 255 => {
                Err(err("write byte operand outside profile"))
            }
            TruncateTail if words[1] > CAP || words[2] == 0 || words[2] > words[1] => {
                Err(err("tail extent malformed"))
            }
            Append => {
                token(words[1])?;
                if words[0] == words[1] || words[2] != 0 || words[3] > CAP {
                    return Err(err(
                        "append packet must preserve distinct tokens and zero start",
                    ));
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }
    #[cfg(test)]
    pub(super) fn result(self, raw: u64) -> Result<PrimitiveResult, String> {
        use TypedPrimitive::*;
        Ok(match self.operation {
            New => PrimitiveResult::Token(token(raw)?),
            Cap | Len if raw <= CAP => PrimitiveResult::Extent(raw),
            Read if raw <= 255 => PrimitiveResult::Byte(raw as u8),
            Grow | Append if raw == 0 => PrimitiveResult::Success(true),
            Grow | Append if raw == (-7i64) as u64 => PrimitiveResult::Success(false),
            Utf8Valid if raw <= 1 => PrimitiveResult::Bool(raw == 1),
            // Whole-element Push prechecks capacity before ANY byte write.
            // A per-byte -4 here is unexpected, not a recoverable false.
            Push | Write | TruncateTail | Release if raw == 0 => PrimitiveResult::Unit,
            _ => return Err(err("unexpected typed runtime result")),
        })
    }
}
#[cfg(test)]
fn token(raw: u64) -> Result<u64, String> {
    if raw == 0 || raw > i64::MAX as u64 {
        return Err(err("opaque token not positive signed runtime handle"));
    }
    Ok(raw)
}

#[derive(Debug)]
pub(super) struct Shape<'a> {
    pub(super) id: usize,
    layout: &'a NativeSequenceLayout<'a>,
    observer: TypedGraphShape,
}
impl<'a> Shape<'a> {
    fn new(id: usize, layout: &'a NativeSequenceLayout<'a>, ty: &Ty) -> Result<Self, String> {
        if layout.ty() != ty
            || layout.alignment() != 1
            || layout.stride() == 0
            || layout.stride() > CAP
        {
            return Err(err("exact canonical nominal shape/stride differs"));
        }
        let mut next = 0u64;
        let mut bool_lanes = Vec::new();
        for leaf in layout.leaves() {
            let width = if *leaf.ty() == Ty::Bool {
                1
            } else {
                u64::from(
                    leaf.ty()
                        .integer_width()
                        .ok_or_else(|| err("non-scalar dense leaf"))?
                        / 8,
                )
            };
            if leaf.offset() != next || leaf.width() != width {
                return Err(err("dense little-endian leaf extent differs"));
            }
            if *leaf.ty() == Ty::Bool {
                bool_lanes.push(next as u16);
            }
            next = next
                .checked_add(width)
                .ok_or_else(|| err("shape extent overflow"))?;
        }
        if next != layout.stride() {
            return Err(err("dense shape width differs"));
        }
        Ok(Self {
            id,
            layout,
            observer: TypedGraphShape {
                shape: id as u16,
                width: next as u16,
                bool_lanes,
            },
        })
    }
    pub(super) fn layout(&self) -> &'a NativeSequenceLayout<'a> {
        self.layout
    }
    pub(super) fn observer(&self) -> &TypedGraphShape {
        &self.observer
    }
    #[cfg(test)]
    pub(super) fn encode(&self, value: &ir::Value) -> Result<Vec<u8>, String> {
        self.layout
            .encode_copy_bytes(value)
            .ok_or_else(|| err("typed Copy value not exact nominal shape"))
    }
    pub(super) fn decode(&self, bytes: &[u8]) -> Result<ir::Value, String> {
        self.layout
            .decode_copy_bytes(bytes)
            .ok_or_else(|| err("typed Copy bytes not canonical complete value"))
    }
    pub(super) fn reserve_bytes(&self, elements: u64) -> Result<u64, String> {
        self.layout
            .byte_count(elements)
            .filter(|&b| b <= CAP)
            .ok_or_else(|| err("typed reserve extent outside exact byte profile"))
    }
    /// Valid at source operation boundaries, not at each individual byte
    /// push within an already prechecked complete-element transaction.
    #[cfg(test)]
    pub(super) fn storage_counts(&self, len: u64, cap: u64) -> Result<(u64, u64), String> {
        let stride = self.layout.stride();
        if len > cap
            || cap > CAP
            || cap > self.layout.byte_capacity()
            || !len.is_multiple_of(stride)
            || !cap.is_multiple_of(stride)
        {
            return Err(err("typed byte len/cap not whole bounded elements"));
        }
        Ok((len / stride, cap / stride))
    }
    #[cfg(test)]
    pub(super) fn push_fits(&self, len: u64, cap: u64) -> Result<bool, String> {
        self.storage_counts(len, cap)?;
        Ok(len + self.layout.stride() <= cap)
    }
    #[cfg(test)]
    pub(super) fn read_range(&self, index: u64, len: u64, cap: u64) -> Result<Range<u64>, String> {
        let (initialized, _) = self.storage_counts(len, cap)?;
        self.layout
            .initialized_element_range(index, initialized)
            .ok_or_else(|| err("read outside initialized whole element"))
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) enum FrameEvidence<'a> {
    Vector(&'a ComposedMachineFrame),
    Mutation(&'a ComposedMachineFrame),
    Text(&'a TextMachineFrame),
    TextAppend(&'a TextMachineFrame),
    Loan(&'a ScopedLoanMachineFrame),
    Pair(&'a ScopedPairMachineFrame),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Relative {
    source: ir::LocalDecl,
    offset: u32,
    width: u32,
    reserved: u32,
}
fn vector_slot(slot: &rable_logic::TypedMachineSlot) -> Relative {
    let source = match slot.role() {
        TypedMachineRole::Copy { shape, mutable } => ir::LocalDecl {
            kind: ir::LocalKind::Value(shape),
            mutable,
        },
        TypedMachineRole::Owner { shape, mutable } => ir::LocalDecl {
            kind: ir::LocalKind::Owner(ir::OwnerType::vector(shape)),
            mutable,
        },
    };
    Relative {
        source,
        offset: slot.offset(),
        width: slot.width(),
        reserved: slot.reserved_width(),
    }
}
fn text_slot(slot: &rable_logic::TextMachineSlot) -> Relative {
    let source = match slot.role() {
        TextMachineRole::Copy { shape, mutable } => ir::LocalDecl {
            kind: ir::LocalKind::Value(shape),
            mutable,
        },
        TextMachineRole::Owner { owner, mutable } => ir::LocalDecl {
            kind: ir::LocalKind::Owner(owner),
            mutable,
        },
    };
    Relative {
        source,
        offset: slot.offset(),
        width: slot.width(),
        reserved: slot.reserved_width(),
    }
}
fn loan_slot(slot: &rable_logic::ScopedLoanMachineSlot) -> Relative {
    let source = match slot.role() {
        ScopedLoanMachineRole::Copy { shape, mutable } => ir::LocalDecl {
            kind: ir::LocalKind::Value(shape),
            mutable,
        },
        ScopedLoanMachineRole::Owner { shape, mutable } => ir::LocalDecl {
            kind: ir::LocalKind::Owner(ir::OwnerType::vector(shape)),
            mutable,
        },
        ScopedLoanMachineRole::Holder { shape, mode } => ir::LocalDecl {
            kind: match mode {
                ir::LoanMode::Shared => ir::LocalKind::Shared(shape),
                ir::LoanMode::Exclusive => ir::LocalKind::Exclusive(shape),
            },
            mutable: false,
        },
    };
    Relative {
        source,
        offset: slot.offset(),
        width: slot.width(),
        reserved: slot.reserved_width(),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum Phase {
    Enter,
    Local,
    Call,
    Return,
    Resume,
    Utf8Validate,
    Utf8Ok,
    Utf8Err,
    IntoBytes,
    LoanStart,
    LoanEnd,
    MutationSome,
    MutationNone,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct Marker {
    pub(super) function: u16,
    pub(super) block: u16,
    pub(super) op: Option<u16>,
    pub(super) phase: Phase,
    pub(super) value: u16,
}
fn vector_phase(p: ComposedMachinePhase) -> Phase {
    match p {
        ComposedMachinePhase::Enter => Phase::Enter,
        ComposedMachinePhase::Local => Phase::Local,
        ComposedMachinePhase::Call => Phase::Call,
        ComposedMachinePhase::Return => Phase::Return,
        ComposedMachinePhase::Resume => Phase::Resume,
    }
}
fn text_phase(p: TextMachinePhase) -> Phase {
    match p {
        TextMachinePhase::Enter => Phase::Enter,
        TextMachinePhase::Local => Phase::Local,
        TextMachinePhase::Call => Phase::Call,
        TextMachinePhase::Return => Phase::Return,
        TextMachinePhase::Resume => Phase::Resume,
        TextMachinePhase::Utf8Validate => Phase::Utf8Validate,
        TextMachinePhase::Utf8Ok => Phase::Utf8Ok,
        TextMachinePhase::Utf8Err => Phase::Utf8Err,
        TextMachinePhase::IntoBytes => Phase::IntoBytes,
    }
}
fn loan_phase(p: ScopedLoanMachinePhase) -> Phase {
    match p {
        ScopedLoanMachinePhase::Enter => Phase::Enter,
        ScopedLoanMachinePhase::Local => Phase::Local,
        ScopedLoanMachinePhase::Call => Phase::Call,
        ScopedLoanMachinePhase::LoanStart => Phase::LoanStart,
        ScopedLoanMachinePhase::Return => Phase::Return,
        ScopedLoanMachinePhase::LoanEnd => Phase::LoanEnd,
        ScopedLoanMachinePhase::Resume => Phase::Resume,
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct LoanFormal {
    pub(super) local: usize,
    pub(super) shape: usize,
    pub(super) mode: ir::LoanMode,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum TypedAbi {
    EntryU8,
    Owner {
        owner: ir::OwnerType,
        take: Option<usize>,
        returned: usize,
    },
    /// Source Unit but machine RAX restores exact token; pair uses RAX/RDX
    /// in original formal order. Never use ordinary Unit zero convention.
    LoanTokens(Vec<LoanFormal>),
}

impl<'a> FrameEvidence<'a> {
    fn id(self) -> usize {
        match self {
            Self::Vector(f) | Self::Mutation(f) => f.function() as usize,
            Self::Text(f) | Self::TextAppend(f) => f.function() as usize,
            Self::Loan(f) => f.function() as usize,
            Self::Pair(f) => f.function() as usize,
        }
    }
    fn relative(self) -> Vec<Relative> {
        match self {
            Self::Vector(f) | Self::Mutation(f) => f.slots().iter().map(vector_slot).collect(),
            Self::Text(f) | Self::TextAppend(f) => f.slots().iter().map(text_slot).collect(),
            Self::Loan(f) => f.slots().iter().map(loan_slot).collect(),
            Self::Pair(f) => f.slots().iter().map(loan_slot).collect(),
        }
    }
    fn marker_offset(self) -> u32 {
        match self {
            Self::Vector(f) | Self::Mutation(f) => f.marker_offset(),
            Self::Text(f) | Self::TextAppend(f) => f.marker_offset(),
            Self::Loan(f) => f.marker_offset(),
            Self::Pair(f) => f.marker_offset(),
        }
    }
    fn emission_order(self, body: &'a ComposedByteFrame) -> &'a [usize] {
        match self {
            Self::Vector(f) | Self::Mutation(f) => f.emission_order(),
            _ => &body.schedule,
        }
    }
    fn abi(self) -> Result<TypedAbi, String> {
        Ok(match self {
            Self::Vector(f) | Self::Mutation(f) => match f.abi() {
                ComposedMachineAbi::EntryU8 => TypedAbi::EntryU8,
                ComposedMachineAbi::FreshOwner { shape } => TypedAbi::Owner {
                    owner: ir::OwnerType::vector(shape as usize),
                    take: None,
                    returned: f
                        .unique_return_owner_local()
                        .ok_or_else(|| err("nonunique owner return role"))?
                        as usize,
                },
                ComposedMachineAbi::TakeReturnOwner { shape, param } => TypedAbi::Owner {
                    owner: ir::OwnerType::vector(shape as usize),
                    take: Some(param as usize),
                    returned: f
                        .unique_return_owner_local()
                        .ok_or_else(|| err("nonunique owner return role"))?
                        as usize,
                },
            },
            Self::Text(f) | Self::TextAppend(f) => match f.abi() {
                TextMachineAbi::EntryU8 => TypedAbi::EntryU8,
                TextMachineAbi::FreshOwner { owner } => TypedAbi::Owner {
                    owner,
                    take: None,
                    returned: f
                        .unique_return_owner_local()
                        .ok_or_else(|| err("nonunique text return role"))?
                        as usize,
                },
                TextMachineAbi::TakeReturnOwner { owner, param } => TypedAbi::Owner {
                    owner,
                    take: Some(param as usize),
                    returned: f
                        .unique_return_owner_local()
                        .ok_or_else(|| err("nonunique text return role"))?
                        as usize,
                },
            },
            Self::Loan(f) => match f.abi() {
                ScopedLoanMachineAbi::EntryU8 => TypedAbi::EntryU8,
                ScopedLoanMachineAbi::LoanUnit { mode, shape, param } => {
                    TypedAbi::LoanTokens(vec![LoanFormal {
                        local: param as usize,
                        shape: shape as usize,
                        mode,
                    }])
                }
            },
            Self::Pair(f) => match f.abi() {
                ScopedPairMachineAbi::EntryU8 => TypedAbi::EntryU8,
                ScopedPairMachineAbi::UnitPair(formals) => TypedAbi::LoanTokens(
                    formals
                        .iter()
                        .map(|p| LoanFormal {
                            local: p.local as usize,
                            shape: p.shape as usize,
                            mode: p.mode,
                        })
                        .collect(),
                ),
            },
        })
    }
    fn markers(self) -> Vec<Marker> {
        match self {
            Self::Vector(f) | Self::Mutation(f) => {
                let mut out: Vec<_> = f
                    .markers()
                    .map(|m| Marker {
                        function: m.site.function,
                        block: m.site.block,
                        op: m.site.op,
                        phase: vector_phase(m.phase),
                        value: m.value,
                    })
                    .collect();
                if matches!(self, Self::Mutation(_)) {
                    for m in f.mutations() {
                        if let Some(value) = m.some_marker {
                            out.push(Marker {
                                function: m.site.function,
                                block: m.site.block,
                                op: m.site.op,
                                phase: Phase::MutationSome,
                                value,
                            });
                        }
                        out.push(Marker {
                            function: m.site.function,
                            block: m.site.block,
                            op: m.site.op,
                            phase: Phase::MutationNone,
                            value: m.none_marker,
                        });
                    }
                }
                out
            }
            Self::Text(f) | Self::TextAppend(f) => f
                .markers()
                .map(|m| Marker {
                    function: m.site.function,
                    block: m.site.block,
                    op: m.site.op,
                    phase: text_phase(m.phase),
                    value: m.value,
                })
                .collect(),
            Self::Loan(f) => f
                .markers()
                .map(|m| Marker {
                    function: m.site.function,
                    block: m.site.block,
                    op: m.site.op,
                    phase: loan_phase(m.phase),
                    value: m.value,
                })
                .collect(),
            Self::Pair(f) => f
                .markers()
                .map(|m| Marker {
                    function: m.site.function,
                    block: m.site.block,
                    op: m.site.op,
                    phase: loan_phase(m.phase),
                    value: m.value,
                })
                .collect(),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ActiveByte {
    pub(super) slot: StackSlot,
    pub(super) within_word: u8,
}
/// Private dense byte storage whose words are in ascending physical address
/// order. It is not a source local, owner/holder, or observed role. A stage
/// carries bytes for the exact nominal shape bound at the source packet;
/// possessing this storage grants neither authority nor a new shape.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct PackedStage {
    layout: FrameLayout,
    first_slot: usize,
    capacity_bytes: usize,
}
impl PackedStage {
    fn new(layout: FrameLayout, first_slot: usize, capacity_bytes: usize) -> Result<Self, String> {
        if capacity_bytes == 0 || capacity_bytes > CAP as usize {
            return Err(err("packed stage capacity outside dense nominal stride"));
        }
        if first_slot < FIXED_PRIVATE_WORDS
            || first_slot
                .checked_add(capacity_bytes.div_ceil(8))
                .filter(|&end| end <= layout.slot_count())
                .is_none()
        {
            return Err(err("packed stage outside private frame extent"));
        }
        Ok(Self {
            layout,
            first_slot,
            capacity_bytes,
        })
    }
    pub(super) fn capacity_bytes(self) -> usize {
        self.capacity_bytes
    }
    pub(super) fn word_count(self) -> usize {
        self.capacity_bytes.div_ceil(8)
    }
    /// A word may include tail storage. Only active bytes are initialized
    /// by dense value capture; callers must not load a partial last word as
    /// an initialized full value. Use `byte` for exact dense extents.
    pub(super) fn word(self, ordinal: usize) -> Result<StackSlot, String> {
        if ordinal >= self.word_count() {
            return Err(err("packed stage word outside reserved extent"));
        }
        self.layout
            .slot(self.first_slot + self.word_count() - 1 - ordinal)
            .map_err(|why| format!("O0 typed packed stage: {why:?}"))
    }
    pub(super) fn byte(self, index: usize) -> Result<ActiveByte, String> {
        if index >= self.capacity_bytes {
            return Err(err("packed stage byte outside active maximum stride"));
        }
        Ok(ActiveByte {
            slot: self.word(index / 8)?,
            within_word: (index % 8) as u8,
        })
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Role {
    pub(super) local: usize,
    pub(super) source: ir::LocalDecl,
    pub(super) offset: u32,
    pub(super) width: u32,
    pub(super) reserved: u32,
    layout: FrameLayout,
}
impl Role {
    pub(super) fn word(self, ordinal: usize) -> Result<StackSlot, String> {
        if ordinal >= self.reserved as usize / 8 {
            return Err(err("role word outside reserved extent"));
        }
        let logical = self.offset as usize / 8 + ordinal;
        let physical = self
            .layout
            .slot_count()
            .checked_sub(logical + 1)
            .ok_or_else(|| err("role word outside physical frame"))?;
        self.layout
            .slot(physical)
            .map_err(|why| format!("O0 typed role slot: {why:?}"))
    }
    pub(super) fn byte(self, index: usize) -> Result<ActiveByte, String> {
        if !matches!(self.source.kind, ir::LocalKind::Value(_)) || index >= self.width as usize {
            return Err(err("byte outside active role extent"));
        }
        Ok(ActiveByte {
            slot: self.word(index / 8)?,
            within_word: (index % 8) as u8,
        })
    }
    pub(super) fn observer_word(self) -> u16 {
        (self.offset / 8) as u16
    }
    pub(super) fn owner_type(self) -> Result<ir::OwnerType, String> {
        self.source
            .kind
            .owner_type()
            .ok_or_else(|| err("role not owning authority"))
    }
    /// Exact normal owner transfer, not a byte-width cast or Text retag.
    /// Actual allocation/ownership coverage remains the existing observer's
    /// job; this checks actual supplied machine role words.
    #[cfg(test)]
    pub(super) fn observe_move(
        self,
        dest: Role,
        before: u64,
        source_after: u64,
        dest_before: u64,
        dest_after: u64,
    ) -> Result<(), String> {
        if self.local == dest.local
            || self.owner_type()? != dest.owner_type()?
            || before != dest_after
            || source_after != 0
            || dest_before != 0
        {
            return Err(err(
                "ordinary typed move changes nominal/flavor role or token",
            ));
        }
        token(before)?;
        Ok(())
    }
}

#[derive(Clone, Copy, Debug)]
#[cfg(test)]
pub(super) struct ObservedRetag<'b> {
    pub(super) bytes: &'b [u8],
    pub(super) validation: Option<u64>,
    pub(super) dest: usize,
    pub(super) before: u64,
    pub(super) source_after: u64,
    pub(super) dest_before: u64,
    pub(super) dest_after: u64,
}

#[derive(Debug)]
pub(super) struct TypedFrame<'a> {
    evidence: FrameEvidence<'a>,
    source: &'a ir::SequenceFunction,
    body: &'a ComposedByteFrame,
    id: usize,
    layout: FrameLayout,
    slot_offset: u32,
    slot_words: u16,
    marker_slot: StackSlot,
    new_payload: PackedStage,
    old_result: PackedStage,
    roles: Vec<Role>,
    markers: Vec<Marker>,
    abi: TypedAbi,
}
impl<'a> TypedFrame<'a> {
    fn new(profile: TypedProfile<'a>, id: usize) -> Result<Self, String> {
        let evidence = profile
            .evidence(id)
            .ok_or_else(|| err("exact machine frame absent"))?;
        let source = profile
            .verified()
            .module()
            .functions
            .get(id)
            .ok_or_else(|| err("exact source frame absent"))?;
        let body = profile
            .byte_frames()
            .get(id)
            .ok_or_else(|| err("exact byte frame absent"))?;
        let relative = evidence.relative();
        let marker = evidence.marker_offset();
        if evidence.id() != id
            || source.locals.len() != relative.len()
            || source.entry != body.entry
            || evidence.emission_order(body).first() != Some(&source.entry)
            || !marker.is_multiple_of(8)
        {
            return Err(err("original frame/source schedule/role metadata differs"));
        }
        let slot_words = marker
            .checked_add(8)
            .filter(|n| *n <= 256 * 8)
            .ok_or_else(|| err("existing observer role extent exceeded"))?
            / 8;
        // Every operation's actual packed operand or result has a source
        // role of that nominal shape in this frame, including an owner/loan
        // whose element type can be wider than its opaque token. Reserve two
        // independent complete-value banks so Replace can retain old bytes
        // and new bytes simultaneously throughout primitive calls.
        let stage_capacity = source.locals.iter().try_fold(0usize, |max, decl| {
            let shape = profile
                .layout(decl.kind.shape())
                .ok_or_else(|| err("packed stage has no exact nominal shape"))?;
            let stride = shape.stride() as usize;
            if stride == 0 || stride > CAP as usize {
                return Err(err("packed stage nominal stride outside profile"));
            }
            Ok(max.max(stride))
        })?;
        let stage_words = stage_capacity.div_ceil(8);
        let private_words = FIXED_PRIVATE_WORDS + 2 * stage_words;
        let words = (slot_words as usize)
            .checked_add(private_words)
            .filter(|&n| n <= 256)
            .ok_or_else(|| err("O0 private frame total word budget exceeded"))?;
        let layout =
            FrameLayout::new(words).map_err(|why| format!("O0 typed resource frame: {why:?}"))?;
        if layout.slot_count() != words || layout.frame_bytes() as usize != words.div_ceil(2) * 16 {
            return Err(err("assembler frame extent differs"));
        }
        let slot_offset = layout
            .frame_bytes()
            .checked_sub((words * 8) as u32)
            .ok_or_else(|| err("observer slot base underflow"))?;
        let new_payload = PackedStage::new(layout, FIXED_PRIVATE_WORDS, stage_capacity)?;
        let old_result =
            PackedStage::new(layout, FIXED_PRIVATE_WORDS + stage_words, stage_capacity)?;
        let mut next = 0u32;
        let mut roles = Vec::new();
        for (local, (rel, decl)) in relative.into_iter().zip(&source.locals).enumerate() {
            if rel.source != *decl
                || rel.offset != next
                || rel.reserved != rel.width.div_ceil(8) * 8
                || rel.width == 0
            {
                return Err(err("exact source role or padded geometry differs"));
            }
            let shape = profile
                .layout(decl.kind.shape())
                .ok_or_else(|| err("sealed nominal shape absent"))?;
            let expected = match decl.kind {
                ir::LocalKind::Value(_) => shape.stride(),
                ir::LocalKind::Owner(owner) => {
                    if owner.flavor == ir::OwnerFlavor::Utf8Text
                        && (shape.ty() != &Ty::U8 || shape.stride() != 1)
                    {
                        return Err(err("text owner not exact U8 shape"));
                    }
                    8
                }
                ir::LocalKind::Shared(_) | ir::LocalKind::Exclusive(_) => 8,
            };
            if rel.width != expected as u32 {
                return Err(err("role active byte width differs"));
            }
            let role = Role {
                local,
                source: *decl,
                offset: rel.offset,
                width: rel.width,
                reserved: rel.reserved,
                layout,
            };
            for i in 0..rel.reserved as usize / 8 {
                let actual = role.word(i)?.displacement();
                let expected = -(layout.frame_bytes() as i32)
                    + slot_offset as i32
                    + rel.offset as i32
                    + (i * 8) as i32;
                if actual != expected {
                    return Err(err("observer active/padded word offset differs"));
                }
            }
            next = next
                .checked_add(rel.reserved)
                .ok_or_else(|| err("role extent overflow"))?;
            roles.push(role);
        }
        if next != marker {
            return Err(err("marker not immediately after exact padded roles"));
        }
        let marker_slot = layout
            .slot(private_words)
            .map_err(|why| format!("O0 marker slot: {why:?}"))?;
        if marker_slot.displacement()
            != -(layout.frame_bytes() as i32) + slot_offset as i32 + marker as i32
        {
            return Err(err("observer marker word differs from assembler"));
        }
        let markers = evidence.markers();
        if markers.is_empty()
            || markers.iter().any(|m| {
                m.function as usize != id || m.value == 0 || m.block as usize >= body.blocks.len()
            })
        {
            return Err(err("invalid exact marker identity"));
        }
        let mut ids = BTreeSet::new();
        if markers
            .iter()
            .any(|m| !ids.insert((m.block, m.op, m.phase)))
        {
            return Err(err("duplicate exact source marker phase"));
        }
        let abi = evidence.abi()?;
        match &abi {
            TypedAbi::EntryU8 => {
                if id != profile.entry() as usize
                    || !source.params.is_empty()
                    || !matches!(source.result,ir::FunctionResult::Copy(s) if profile.layout(s).is_some_and(|l|l.ty()==&Ty::U8))
                {
                    return Err(err("entry ABI differs from original source"));
                }
            }
            TypedAbi::Owner {
                owner,
                take,
                returned,
            } => {
                let expected_origin =
                    take.map_or(ir::OwnerOrigin::Fresh, ir::OwnerOrigin::TransferParam);
                if source.result != ir::FunctionResult::Owner(*owner)
                    || !matches!(&source.returns,ir::ReturnRelation::Owner(r) if r.origin==expected_origin)
                    || source.params.as_slice() != take.as_slice()
                    || roles.get(*returned).map(|r| r.source.kind)
                        != Some(ir::LocalKind::Owner(*owner))
                    || take.is_some_and(|local| {
                        roles.get(local).map(|r| r.source.kind)
                            != Some(ir::LocalKind::Owner(*owner))
                    })
                {
                    return Err(err(
                        "owner call/return ABI differs from original nominal origin",
                    ));
                }
            }
            TypedAbi::LoanTokens(formals) => {
                if source.result != ir::FunctionResult::Unit
                    || formals.is_empty()
                    || formals.len() > 2
                    || source
                        .params
                        .iter()
                        .copied()
                        .ne(formals.iter().map(|p| p.local))
                {
                    return Err(err("loan packet original formal order differs"));
                }
                for p in formals {
                    if roles.get(p.local).and_then(|r| r.source.kind.loan())
                        != Some((p.mode, p.shape))
                    {
                        return Err(err("exact holder shape/mode differs"));
                    }
                }
            }
        }
        Ok(Self {
            evidence,
            source,
            body,
            id,
            layout,
            slot_offset,
            slot_words: slot_words as u16,
            marker_slot,
            new_payload,
            old_result,
            roles,
            markers,
            abi,
        })
    }
    pub(super) fn id(&self) -> usize {
        self.id
    }
    pub(super) fn evidence(&self) -> FrameEvidence<'a> {
        self.evidence
    }
    pub(super) fn source(&self) -> &'a ir::SequenceFunction {
        self.source
    }
    pub(super) fn body(&self) -> &'a ComposedByteFrame {
        self.body
    }
    pub(super) fn emission_order(&self) -> &'a [usize] {
        self.evidence.emission_order(self.body)
    }
    pub(super) fn layout(&self) -> FrameLayout {
        self.layout
    }
    pub(super) fn slot_offset(&self) -> u32 {
        self.slot_offset
    }
    pub(super) fn slot_words(&self) -> u16 {
        self.slot_words
    }
    pub(super) fn marker_slot(&self) -> StackSlot {
        self.marker_slot
    }
    pub(super) fn marker_observer_word(&self) -> u16 {
        self.slot_words - 1
    }
    pub(super) fn roles(&self) -> &[Role] {
        &self.roles
    }
    pub(super) fn role(&self, id: usize) -> Result<Role, String> {
        self.roles
            .get(id)
            .copied()
            .ok_or_else(|| err("source role absent"))
    }
    pub(super) fn markers(&self) -> &[Marker] {
        &self.markers
    }
    pub(super) fn abi(&self) -> &TypedAbi {
        &self.abi
    }
    pub(super) fn stage(&self, position: usize) -> Result<StackSlot, String> {
        if position >= 4 {
            return Err(err(
                "stage register ordinal exceeds original runtime maximum",
            ));
        }
        self.layout
            .slot(position)
            .map_err(|why| format!("O0 typed stage: {why:?}"))
    }
    pub(super) fn incoming_snapshot(&self, position: usize) -> Result<StackSlot, String> {
        if position >= 2 || position >= self.source.params.len() {
            return Err(err("incoming owner/loan formal absent"));
        }
        self.layout
            .slot(4 + position)
            .map_err(|why| format!("O0 typed ingress snapshot: {why:?}"))
    }
    pub(super) fn scratch(&self, index: usize) -> Result<StackSlot, String> {
        if index >= 2 {
            return Err(err("scratch beyond separate typed temporary bank"));
        }
        self.layout
            .slot(6 + index)
            .map_err(|why| format!("O0 typed scratch: {why:?}"))
    }
    pub(super) fn new_payload(&self) -> PackedStage {
        self.new_payload
    }
    pub(super) fn old_result(&self) -> PackedStage {
        self.old_result
    }
    /// Actual observed ingress/return pair words; source Unit does not grant
    /// a zero result convention for a private loan-token return. The caller
    /// lender must be vacant while the holder is live and restored exactly.
    #[cfg(test)]
    pub(super) fn observe_loan_return(
        &self,
        received: &[u64],
        ret: &[u64],
        holder_after: &[u64],
        lender_during: &[u64],
        lender_after: &[u64],
    ) -> Result<(), String> {
        let TypedAbi::LoanTokens(formals) = &self.abi else {
            return Err(err("not loan token ABI"));
        };
        let count = formals.len();
        if [
            received.len(),
            ret.len(),
            holder_after.len(),
            lender_during.len(),
            lender_after.len(),
        ] != [count; 5]
            || received != ret
            || ret != lender_after
            || holder_after.iter().chain(lender_during).any(|&v| v != 0)
        {
            return Err(err("loan holder/lender token restoration differs"));
        }
        let mut seen = BTreeSet::new();
        for &raw in received {
            if !seen.insert(token(raw)?) {
                return Err(err("pair loan tokens alias"));
            }
        }
        Ok(())
    }
    /// This helper validates observed serialized prefix/flavor/role words for
    /// an exact existing conversion site. It does NOT prove that a UTF-8
    /// helper ran; the unchanged Text observer must bind the actual call.
    #[cfg(test)]
    pub(super) fn observe_text_conversion(
        &self,
        at: rable_logic::TextMachineSite,
        observed: ObservedRetag<'_>,
    ) -> Result<(), String> {
        let ObservedRetag {
            bytes,
            validation,
            dest,
            before,
            source_after,
            dest_before,
            dest_after,
        } = observed;
        let frame = match self.evidence {
            FrameEvidence::Text(f) | FrameEvidence::TextAppend(f) => f,
            _ => return Err(err("not text profile")),
        };
        let conversion = frame
            .conversion(at)
            .ok_or_else(|| err("not exact source conversion site"))?;
        if at.function as usize != self.id
            || bytes.len() as u64 > CAP
            || before != dest_after
            || source_after != 0
            || dest_before != 0
        {
            return Err(err("text retag token, address-free role or extent differs"));
        }
        token(before)?;
        let valid = std::str::from_utf8(bytes).is_ok();
        let (source, expected_dest, from, to) = match conversion {
            rable_logic::TextMachineConversion::TryFromUtf8 {
                source,
                ok_dest,
                err_dest,
                ..
            } => {
                if validation != Some(u64::from(valid)) {
                    return Err(err("UTF-8 validation reply differs from observed prefix"));
                }
                (
                    source,
                    if valid { ok_dest } else { err_dest },
                    ir::OwnerFlavor::Vector,
                    if valid {
                        ir::OwnerFlavor::Utf8Text
                    } else {
                        ir::OwnerFlavor::Vector
                    },
                )
            }
            rable_logic::TextMachineConversion::IntoBytes { source, dest } => {
                if validation.is_some() || !valid {
                    return Err(err(
                        "IntoBytes cannot invoke validation or erase invalid text",
                    ));
                }
                (
                    source,
                    dest,
                    ir::OwnerFlavor::Utf8Text,
                    ir::OwnerFlavor::Vector,
                )
            }
        };
        let a = self.role(source as usize)?.owner_type()?;
        let b = self.role(dest)?.owner_type()?;
        if dest != expected_dest as usize
            || a.shape != b.shape
            || a.flavor != from
            || b.flavor != to
        {
            return Err(err("exact conversion nominal/flavor destination differs"));
        }
        Ok(())
    }
}

#[derive(Debug)]
pub(super) struct TypedResourceAbi<'a> {
    profile: TypedProfile<'a>,
    shapes: Vec<Shape<'a>>,
    frames: Vec<TypedFrame<'a>>,
}
impl<'a> TypedResourceAbi<'a> {
    pub(super) fn new(profile: TypedProfile<'a>) -> Result<Self, String> {
        let source = profile.verified().module();
        if source.entry != profile.entry() as usize
            || source.functions.len() != profile.byte_frames().len()
            || source.functions.is_empty()
            || source.functions.len() > 32
            || source.shapes.len() > 64
            || profile.max_growth() > 3
            || profile.events() > 4096
            || profile.depth() > 8
            || profile.activations() == 0
        {
            return Err(err("original selected machine profile bounds differ"));
        }
        let shapes = source
            .shapes
            .iter()
            .enumerate()
            .map(|(id, ty)| {
                Shape::new(
                    id,
                    profile
                        .layout(id)
                        .ok_or_else(|| err("source shape has no exact sealed layout"))?,
                    ty,
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        let frames = (0..source.functions.len())
            .map(|id| TypedFrame::new(profile, id))
            .collect::<Result<Vec<_>, _>>()?;
        let mut tags = BTreeSet::new();
        for f in &frames {
            for m in f.markers() {
                if !tags.insert(m.value) {
                    return Err(err("duplicate marker value across selected source profile"));
                }
            }
        }
        // Physical local frames plus all private stage words remain within
        // a conservative independent stack limit. Observer still checks
        // every actual activation boundary.
        let sum = frames
            .iter()
            .try_fold(0usize, |sum, f| {
                sum.checked_add(f.layout().frame_bytes() as usize + 16)
            })
            .ok_or_else(|| err("physical stack sum overflow"))?;
        if sum > 32 * 1024 {
            return Err(err("physical typed O0 stack budget exceeded"));
        }
        Ok(Self {
            profile,
            shapes,
            frames,
        })
    }
    pub(super) fn profile(&self) -> TypedProfile<'a> {
        self.profile
    }
    pub(super) fn verified_module(&self) -> &'a VerifiedSequenceModule {
        self.profile.verified()
    }
    pub(super) fn byte_frames(&self) -> &'a [ComposedByteFrame] {
        self.profile.byte_frames()
    }
    pub(super) fn layout(&self, id: usize) -> Option<&'a NativeSequenceLayout<'a>> {
        self.profile.layout(id)
    }
    pub(super) fn shape(&self, id: usize) -> Option<&Shape<'a>> {
        self.shapes.get(id).filter(|shape| shape.id == id)
    }
    pub(super) fn frames(&self) -> &[TypedFrame<'a>] {
        &self.frames
    }
    pub(super) fn frame(&self, id: usize) -> Option<&TypedFrame<'a>> {
        self.frames.get(id)
    }
    pub(super) fn entry(&self) -> usize {
        self.profile.entry() as usize
    }
    /// Exact TextAppend source roles and token arguments, not actual runtime
    /// evaluation. None means bounded concatenation refused before runtime.
    #[cfg(test)]
    pub(super) fn append_packet(
        &self,
        site: rable_logic::TextMachineSite,
        dst: u64,
        src: u64,
        dst_bytes: &[u8],
        src_bytes: &[u8],
    ) -> Result<Option<[u64; 4]>, String> {
        let TypedProfile::TextAppend(profile) = self.profile else {
            return Err(err("append not selected original profile"));
        };
        let m = profile
            .append()
            .site(site)
            .ok_or_else(|| err("missing original append site"))?;
        let frame = self
            .frame(site.function as usize)
            .ok_or_else(|| err("append frame absent"))?;
        let a = frame.role(m.destination.local as usize)?;
        let b = frame.role(m.source.local as usize)?;
        let success = frame.role(m.success.local as usize)?;
        if a.owner_type()? != ir::OwnerType::text(m.byte_shape as usize)
            || b.owner_type()? != a.owner_type()?
            || a.local == b.local
            || a.offset != m.destination.offset
            || b.offset != m.source.offset
            || success.offset != m.success.offset
            || success.width != m.success.width
            || !matches!(success.source.kind,ir::LocalKind::Value(shape) if self.layout(shape).is_some_and(|l|l.ty()==&Ty::Bool))
            || m.max_initialized_bytes != CAP
            || m.success_reply != 0
            || m.allocation_denial_reply != -7
        {
            return Err(err("append exact nominal role differs"));
        }
        token(dst)?;
        token(src)?;
        if dst == src
            || std::str::from_utf8(dst_bytes).is_err()
            || std::str::from_utf8(src_bytes).is_err()
            || dst_bytes.len() as u64 > CAP
            || src_bytes.len() as u64 > CAP
        {
            return Err(err("append malformed live text prefix/token"));
        }
        let count = src_bytes.len() as u64;
        if (dst_bytes.len() as u64) + count > m.max_initialized_bytes {
            return Ok(None);
        }
        let packet = [dst, src, 0, count];
        self.profile
            .primitive(TypedPrimitive::Append)?
            .args(&packet)?;
        Ok(Some(packet))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::{
        prepare_composed_byte_graph, prepare_composed_mutation_graph,
        prepare_composed_mutation_machine_layout, prepare_composed_text_append_layout,
        prepare_composed_text_graph, prepare_composed_text_machine_layout,
        prepare_composed_typed_machine_layout, prepare_scoped_loan_byte_graph,
        prepare_scoped_loan_machine_layout, prepare_scoped_pair_machine_layout,
        verify_sequence_module,
    };
    fn proof(source: &str) -> VerifiedSequenceModule {
        let parsed = rable_syntax::parse(source).unwrap();
        let module = ir::lower_module(&parsed).unwrap();
        verify_sequence_module(&module).unwrap()
    }
    fn common(abi: &TypedResourceAbi<'_>, proof: &VerifiedSequenceModule) {
        assert!(std::ptr::eq(abi.verified_module(), proof));
        assert_eq!(abi.entry(), proof.module().entry);
        assert!(matches!(
            abi.frame(abi.entry()).unwrap().abi(),
            TypedAbi::EntryU8
        ));
        assert_eq!(abi.frames().len(), abi.byte_frames().len());
        for (i, f) in abi.frames().iter().enumerate() {
            assert_eq!(f.id(), i);
            assert_eq!(f.evidence().id(), i);
            assert!(std::ptr::eq(f.source(), &proof.module().functions[i]));
            assert!(std::ptr::eq(f.body(), &abi.byte_frames()[i]));
            assert_eq!(f.emission_order().first(), Some(&f.source().entry));
            assert!(f.layout().frame_bytes().is_multiple_of(16));
            let base = -(f.layout().frame_bytes() as i32) + f.slot_offset() as i32;
            assert_eq!(
                f.marker_slot().displacement(),
                base + 8 * i32::from(f.marker_observer_word())
            );
            assert_eq!(f.marker_observer_word() + 1, f.slot_words());
            assert!(!f.markers().is_empty());
            for role in f.roles() {
                assert_eq!(role.source, f.source().locals[role.local]);
                assert_eq!(f.role(role.local).unwrap().local, role.local);
                assert_eq!(role.observer_word() as u32 * 8, role.offset);
                for n in 0..role.reserved as usize / 8 {
                    let slot = role.word(n).unwrap();
                    assert_eq!(
                        slot.displacement(),
                        base + role.offset as i32 + (n * 8) as i32
                    );
                    for i in 0..4 {
                        assert_ne!(slot, f.stage(i).unwrap());
                    }
                    for i in 0..2 {
                        assert_ne!(slot, f.scratch(i).unwrap());
                    }
                    for i in 0..f.source().params.len() {
                        assert_ne!(slot, f.incoming_snapshot(i).unwrap());
                    }
                }
                assert!(role.word(role.reserved as usize / 8).is_err());
                if matches!(role.source.kind, ir::LocalKind::Value(_)) {
                    for index in 0..role.width as usize {
                        let byte = role.byte(index).unwrap();
                        assert_eq!(
                            byte.slot.displacement() + i32::from(byte.within_word),
                            base + role.offset as i32 + index as i32
                        );
                    }
                } else {
                    assert!(role.byte(0).is_err());
                }
                assert!(role.byte(role.width as usize).is_err());
                let shape = abi.shape(role.source.kind.shape()).unwrap();
                assert_eq!(shape.id, role.source.kind.shape());
                assert!(std::ptr::eq(shape.layout(), abi.layout(shape.id).unwrap()));
                assert_eq!(shape.observer().shape as usize, shape.id);
            }
            let capacity = f
                .roles()
                .iter()
                .map(|r| abi.shape(r.source.kind.shape()).unwrap().layout().stride() as usize)
                .max()
                .unwrap();
            let new = f.new_payload();
            let old = f.old_result();
            assert_eq!(new.capacity_bytes(), capacity);
            assert_eq!(old.capacity_bytes(), capacity);
            // Fixed private word indices and observer role-relative layout
            // retain the exact pre-extension geometry including alignment pad.
            let original_words = f.slot_words() as usize + FIXED_PRIVATE_WORDS;
            assert_eq!(f.slot_offset(), (original_words % 2 * 8) as u32);
            assert_eq!(
                f.layout().slot_count(),
                original_words + 2 * new.word_count()
            );
            let mut cells = BTreeSet::new();
            for i in 0..4 {
                assert!(cells.insert(f.stage(i).unwrap().displacement()));
            }
            for i in 0..2 {
                assert!(cells.insert(f.layout().slot(4 + i).unwrap().displacement()));
                assert!(cells.insert(f.scratch(i).unwrap().displacement()));
            }
            for bank in [new, old] {
                for i in 0..bank.word_count() {
                    let slot = bank.word(i).unwrap();
                    assert!(cells.insert(slot.displacement()));
                    assert_eq!(
                        slot.displacement(),
                        bank.word(0).unwrap().displacement() + 8 * i as i32
                    );
                }
                for i in 0..capacity {
                    let byte = bank.byte(i).unwrap();
                    assert_eq!(
                        byte.slot.displacement() + i32::from(byte.within_word),
                        bank.word(0).unwrap().displacement() + i as i32
                    );
                }
                assert!(bank.byte(capacity).is_err());
                assert!(bank.word(bank.word_count()).is_err());
            }
            assert_eq!(
                old.word(0).unwrap().displacement(),
                f.marker_slot().displacement() + 8
            );
            assert!(cells.insert(f.marker_slot().displacement()));
            for role in f.roles() {
                for i in 0..role.reserved as usize / 8 {
                    assert!(cells.insert(role.word(i).unwrap().displacement()));
                }
            }
            assert_eq!(cells.len(), f.layout().slot_count());
            assert!(f.stage(4).is_err());
            assert!(f.scratch(2).is_err());
        }
    }

    #[test]
    fn packed_stage_covers_each_stride_through_64_without_padding_access() {
        for capacity in 1usize..=64 {
            let words = capacity.div_ceil(8);
            let layout = FrameLayout::new(FIXED_PRIVATE_WORDS + 2 * words + 2).unwrap();
            let new = PackedStage::new(layout, FIXED_PRIVATE_WORDS, capacity).unwrap();
            let old = PackedStage::new(layout, FIXED_PRIVATE_WORDS + words, capacity).unwrap();
            let marker = layout.slot(FIXED_PRIVATE_WORDS + 2 * words).unwrap();
            let mut bytes = BTreeSet::new();
            for bank in [new, old] {
                assert_eq!(bank.word_count(), words);
                for i in 0..capacity {
                    let b = bank.byte(i).unwrap();
                    let addr = b.slot.displacement() + i32::from(b.within_word);
                    assert!(addr >= marker.displacement() + 8);
                    assert!(addr < layout.slot(FIXED_PRIVATE_WORDS - 1).unwrap().displacement());
                    assert!(bytes.insert(addr));
                }
                assert!(bank.byte(capacity).is_err());
                assert!(bank.word(words).is_err());
            }
            assert_eq!(bytes.len(), 2 * capacity);
        }
        let layout = FrameLayout::new(26).unwrap();
        assert!(PackedStage::new(layout, 8, 0).is_err());
        assert!(PackedStage::new(layout, 8, 65).is_err());
        assert!(PackedStage::new(layout, 7, 8).is_err());
        assert!(PackedStage::new(layout, usize::MAX, 1).is_err());
        assert!(PackedStage::new(layout, 25, 16).is_err());
    }

    #[test]
    fn exact_dense_vector_nominal_geometry_and_whole_element_extent() {
        let verified = proof(include_str!(
            "../../../../examples/closed-typed-sequence/fresh-owner.rb"
        ));
        let graph = prepare_composed_byte_graph(&verified).unwrap();
        let machine = prepare_composed_typed_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Vector(&machine)).unwrap();
        common(&abi, &verified);
        let sample = verified
            .module()
            .shapes
            .iter()
            .position(|t| matches!(t,Ty::Record{name,..} if name=="Sample"))
            .unwrap();
        let shape = abi.shape(sample).unwrap();
        assert_eq!(shape.layout().stride(), 4);
        assert_eq!(shape.observer().bool_lanes, vec![0]);
        let value = ir::Value::Record {
            name: "Sample".into(),
            fields: vec![
                ir::Value::Bool(true),
                ir::Value::I16(-32768),
                ir::Value::U8(181),
            ],
        };
        assert_eq!(shape.encode(&value).unwrap(), [1, 0, 128, 181]);
        assert_eq!(shape.decode(&[1, 0, 128, 181]).unwrap(), value);
        assert!(shape.decode(&[2, 0, 128, 181]).is_err());
        assert_eq!(shape.reserve_bytes(16).unwrap(), 64);
        assert!(shape.reserve_bytes(17).is_err());
        assert_eq!(shape.storage_counts(4, 8).unwrap(), (1, 2));
        assert!(shape.storage_counts(3, 8).is_err());
        assert!(shape.push_fits(4, 8).unwrap());
        assert!(!shape.push_fits(8, 8).unwrap());
        assert_eq!(shape.read_range(0, 4, 8).unwrap(), 0..4);
        assert!(shape.read_range(1, 4, 8).is_err());
        let root = abi.frame(abi.entry()).unwrap();
        let owners: Vec<_> = root
            .roles()
            .iter()
            .copied()
            .filter(|r| r.owner_type() == Ok(ir::OwnerType::vector(sample)))
            .collect();
        assert!(owners.len() >= 2);
        assert!(owners[0].observe_move(owners[1], 7, 0, 0, 7).is_ok());
        assert!(owners[0].observe_move(owners[1], 7, 0, 0, 8).is_err());
        assert!(abi.profile().primitive(TypedPrimitive::Utf8Valid).is_err());
        assert!(abi.profile().primitive(TypedPrimitive::Write).is_err());
        assert!(
            abi.frames()
                .iter()
                .any(|f| matches!(f.abi(), TypedAbi::Owner { take: Some(_), .. }))
        );

        // A one-frame native profile cannot silently acquire composed
        // admission. Equal-width distinct nominal owners are exercised in
        // the existing accepted composed mutation fixture below.
        let one = proof(include_str!(
            "../../../../examples/closed-typed-sequence/distinct-records.rb"
        ));
        assert!(prepare_composed_byte_graph(&one).is_err());
    }

    #[test]
    fn typed_mutation_selected_runtime_and_markers() {
        let verified = proof(include_str!(
            "../../../../examples/closed-typed-sequence/composed-mixed.rb"
        ));
        let graph = prepare_composed_mutation_graph(&verified).unwrap();
        let machine = prepare_composed_mutation_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Mutation(&machine)).unwrap();
        common(&abi, &verified);
        let owners: Vec<_> = abi
            .frame(abi.entry())
            .unwrap()
            .roles()
            .iter()
            .copied()
            .filter(|r| r.owner_type().is_ok())
            .collect();
        let a = owners[0];
        let b = owners
            .iter()
            .copied()
            .find(|r| r.owner_type() != a.owner_type())
            .unwrap();
        assert_eq!(
            abi.shape(a.source.kind.shape()).unwrap().observer().width,
            abi.shape(b.source.kind.shape()).unwrap().observer().width
        );
        assert!(a.observe_move(b, 7, 0, 0, 7).is_err());
        assert!(
            abi.frames()
                .iter()
                .flat_map(|f| f.markers())
                .any(|m| m.phase == Phase::MutationSome)
        );
        assert!(
            abi.frames()
                .iter()
                .flat_map(|f| f.markers())
                .any(|m| m.phase == Phase::MutationNone)
        );
        let p = abi.profile();
        let write = p.primitive(TypedPrimitive::Write).unwrap();
        let truncate = p.primitive(TypedPrimitive::TruncateTail).unwrap();
        assert_eq!(write.signature(), ("rable_buffer_write", 3));
        assert_eq!(truncate.signature(), ("rable_buffer_truncate_tail", 3));
        assert!(write.args(&[7, 63, 255]).is_ok());
        assert!(write.args(&[7, 64, 255]).is_err());
        assert!(truncate.args(&[7, 8, 4]).is_ok());
        assert!(truncate.args(&[7, 8, 0]).is_err());
        assert!(truncate.args(&[7, 8, 9]).is_err());
        assert_eq!(truncate.result(0).unwrap(), PrimitiveResult::Unit);
        assert!(truncate.result(u64::MAX).is_err());
        assert!(p.primitive(TypedPrimitive::Append).is_err());
        for (operation, name, arity, args, raw, outcome) in [
            (
                TypedPrimitive::New,
                "rable_buffer_new",
                1,
                vec![0],
                7,
                PrimitiveResult::Token(7),
            ),
            (
                TypedPrimitive::Cap,
                "rable_buffer_cap",
                1,
                vec![7],
                64,
                PrimitiveResult::Extent(64),
            ),
            (
                TypedPrimitive::Grow,
                "rable_buffer_grow",
                2,
                vec![7, 64],
                (-7i64) as u64,
                PrimitiveResult::Success(false),
            ),
            (
                TypedPrimitive::Push,
                "rable_buffer_push",
                2,
                vec![7, 255],
                0,
                PrimitiveResult::Unit,
            ),
            (
                TypedPrimitive::Read,
                "rable_buffer_read",
                2,
                vec![7, 63],
                255,
                PrimitiveResult::Byte(255),
            ),
            (
                TypedPrimitive::Len,
                "rable_buffer_len",
                1,
                vec![7],
                0,
                PrimitiveResult::Extent(0),
            ),
            (
                TypedPrimitive::Release,
                "rable_buffer_release",
                1,
                vec![7],
                0,
                PrimitiveResult::Unit,
            ),
        ] {
            let spec = p.primitive(operation).unwrap();
            assert_eq!(spec.signature(), (name, arity));
            assert!(spec.args(&args).is_ok());
            assert_eq!(spec.result(raw).unwrap(), outcome);
        }
        assert!(
            p.primitive(TypedPrimitive::Push)
                .unwrap()
                .result((-4i64) as u64)
                .is_err()
        );
    }

    #[test]
    fn exact_utf8_conversion_roles_and_runtime_status() {
        let verified = proof(include_str!(
            "../../../../examples/closed-typed-sequence/text-status.rb"
        ));
        let graph = prepare_composed_text_graph(&verified).unwrap();
        let machine = prepare_composed_text_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Text(&machine)).unwrap();
        common(&abi, &verified);
        let f = abi.frame(abi.entry()).unwrap();
        let FrameEvidence::Text(m) = f.evidence() else {
            panic!("exact text evidence")
        };
        let (site, conversion) = m
            .conversions()
            .find(|(_, c)| matches!(c, rable_logic::TextMachineConversion::TryFromUtf8 { .. }))
            .unwrap();
        let rable_logic::TextMachineConversion::TryFromUtf8 {
            source,
            ok_dest,
            err_dest,
            ..
        } = *conversion
        else {
            unreachable!()
        };
        let value = ObservedRetag {
            bytes: &[194, 128],
            validation: Some(1),
            dest: ok_dest as usize,
            before: 7,
            source_after: 0,
            dest_before: 0,
            dest_after: 7,
        };
        assert!(f.observe_text_conversion(*site, value).is_ok());
        assert!(
            f.observe_text_conversion(
                *site,
                ObservedRetag {
                    validation: Some(0),
                    ..value
                }
            )
            .is_err()
        );
        assert!(
            f.observe_text_conversion(
                *site,
                ObservedRetag {
                    bytes: &[255],
                    validation: Some(0),
                    dest: err_dest as usize,
                    ..value
                }
            )
            .is_ok()
        );
        assert!(
            f.role(source as usize)
                .unwrap()
                .observe_move(f.role(ok_dest as usize).unwrap(), 7, 0, 0, 7)
                .is_err()
        );
        let utf8 = abi.profile().primitive(TypedPrimitive::Utf8Valid).unwrap();
        assert_eq!(utf8.signature(), ("rable_buffer_utf8_valid", 1));
        assert_eq!(utf8.result(1).unwrap(), PrimitiveResult::Bool(true));
        assert_eq!(utf8.result(0).unwrap(), PrimitiveResult::Bool(false));
        assert!(utf8.result(2).is_err());
        assert!(abi.profile().primitive(TypedPrimitive::Append).is_err());
    }

    const APPEND: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==21 || result==22 || result==42} {
 let mut a:Vec<u8>=vec_empty::<u8>();
 let mut b:Vec<u8>=vec_empty::<u8>();
 let peer:Vec<u16>=vec_empty::<u16>();
 let first:bool=vec_try_reserve(&mut a,2);
 if first{}else{vec_drop(a);vec_drop(b);vec_drop(peer);return 20;}
 let second:bool=vec_try_reserve(&mut b,3);
 if second{}else{vec_drop(a);vec_drop(b);vec_drop(peer);return 21;}
 let a0:bool=vec_try_push(&mut a,194);let a1:bool=vec_try_push(&mut a,128);
 let b0:bool=vec_try_push(&mut b,226);let b1:bool=vec_try_push(&mut b,130);let b2:bool=vec_try_push(&mut b,172);
 match string_try_from_utf8(a) {
 Result::<String,Vec<u8>>::Ok(t)=>{
   let mut dst:String=t;
   match string_try_from_utf8(b) {
   Result::<String,Vec<u8>>::Ok(src)=>{
     let appended:bool=string_try_append(&mut dst,&src);
     if appended {let n:u64=string_byte_len(&dst);let last:u8=string_byte_at(&dst,4);let source_last:u8=string_byte_at(&src,2);string_drop(dst);string_drop(src);vec_drop(peer);return 42;}
     else {let n:u64=string_byte_len(&dst);let last:u8=string_byte_at(&dst,1);let source_last:u8=string_byte_at(&src,2);string_drop(dst);string_drop(src);vec_drop(peer);return 22;}
   },
   Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);string_drop(dst);vec_drop(peer);return 99;},
   }
 },
 Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);vec_drop(b);vec_drop(peer);return 99;},
 }
}
"#;
    #[test]
    fn append_uses_exact_existing_sealed_packet_and_no_alias() {
        let verified = proof(APPEND);
        let graph = prepare_composed_text_graph(&verified).unwrap();
        assert!(prepare_composed_text_machine_layout(&graph).is_err());
        let machine = prepare_composed_text_append_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::TextAppend(&machine)).unwrap();
        common(&abi, &verified);
        let site = machine.append().sites().next().unwrap().site;
        let dst = [194, 128];
        let src = [226, 130, 172];
        assert_eq!(
            abi.append_packet(site, 7, 9, &dst, &src).unwrap(),
            Some([7, 9, 0, 3])
        );
        assert_eq!(
            abi.append_packet(site, 7, 9, &[b'x'; 64], &src).unwrap(),
            None
        );
        assert!(abi.append_packet(site, 7, 7, &dst, &src).is_err());
        assert!(abi.append_packet(site, 7, 9, &[255], &src).is_err());
        let spec = abi.profile().primitive(TypedPrimitive::Append).unwrap();
        assert_eq!(spec.signature(), ("rable_buffer_append_from", 4));
        assert!(spec.args(&[7, 9, 1, 3]).is_err());
        assert_eq!(
            spec.result((-7i64) as u64).unwrap(),
            PrimitiveResult::Success(false)
        );
    }

    const PAIR: &str = r#"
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
    #[test]
    fn single_and_pair_loan_return_tokens_in_original_formal_order() {
        let verified = proof(include_str!(
            "../../../../examples/closed-typed-sequence/scoped-loan-status.rb"
        ));
        let graph = prepare_scoped_loan_byte_graph(&verified).unwrap();
        let machine = prepare_scoped_loan_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Loan(&machine)).unwrap();
        common(&abi, &verified);
        let helper = abi
            .frames()
            .iter()
            .find(|f| matches!(f.abi(), TypedAbi::LoanTokens(_)))
            .unwrap();
        assert!(
            helper
                .observe_loan_return(&[7], &[7], &[0], &[0], &[7])
                .is_ok()
        );
        assert!(
            helper
                .observe_loan_return(&[7], &[0], &[0], &[0], &[7])
                .is_err()
        );
        let verified = proof(PAIR);
        let graph = prepare_scoped_loan_byte_graph(&verified).unwrap();
        let machine = prepare_scoped_pair_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Pair(&machine)).unwrap();
        common(&abi, &verified);
        let helper = abi
            .frames()
            .iter()
            .find(|f| matches!(f.abi(), TypedAbi::LoanTokens(_)))
            .unwrap();
        assert!(
            matches!(helper.abi(),TypedAbi::LoanTokens(f) if f.len()==2&&f[0].mode==ir::LoanMode::Shared&&f[1].mode==ir::LoanMode::Exclusive)
        );
        assert!(
            helper
                .observe_loan_return(&[7, 9], &[7, 9], &[0, 0], &[0, 0], &[7, 9])
                .is_ok()
        );
        assert!(
            helper
                .observe_loan_return(&[7, 9], &[9, 7], &[0, 0], &[0, 0], &[7, 9])
                .is_err()
        );
        assert!(
            helper
                .observe_loan_return(&[7, 7], &[7, 7], &[0, 0], &[0, 0], &[7, 7])
                .is_err()
        );
        assert!(
            helper
                .observe_loan_return(&[7, 9], &[7, 9], &[0, 0], &[7, 0], &[7, 9])
                .is_err()
        );
    }
}
