//! Small, deliberately closed x86-64 instruction encoder for the O0 backend.
//! There is no arbitrary byte insertion interface. This module owns only
//! instruction bytes, fixed frame addressing and intra-function relocations;
//! source checking, machine validation and ELF packaging are separate.

#[cfg(any(test, feature = "own-o0-effects-experimental"))]
pub(super) mod heap_associative;
#[cfg(test)]
#[path = "heap_iterator.rs"]
pub(super) mod heap_iterator;
#[cfg(any(
    test,
    feature = "own-o0-scalar-stream-model",
    feature = "own-o0-file-buffer-model"
))]
pub(super) mod implicit_byte_owner;
#[cfg(any(test, feature = "own-o0-effects-experimental"))]
pub(super) mod wide_map;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

#[cfg(any(test, feature = "own-o0-experimental"))]
#[path = "asm/copy_stack.rs"]
mod copy_stack;
#[cfg(any(test, feature = "own-o0-experimental"))]
#[path = "asm/shared_array.rs"]
mod shared_array;
#[cfg(any(test, feature = "own-o0-experimental"))]
pub(super) use shared_array::{AscendingArray, SharedArrayCell};
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
#[path = "asm/fold_frame.rs"]
pub(super) mod fold_frame;
#[cfg(test)]
#[path = "asm/mixed.rs"]
pub(super) mod mixed;
#[cfg(test)]
#[path = "asm/nested_mixed.rs"]
pub(super) mod nested_mixed;
#[cfg(any(test, feature = "own-o0-resource-model"))]
#[path = "asm/resource.rs"]
pub(super) mod resource;
#[cfg(any(test, feature = "own-o0-experimental"))]
#[path = "asm/sret.rs"]
pub(super) mod sret;
#[cfg(any(test, feature = "own-o0-experimental"))]
#[path = "asm/stack_copy.rs"]
pub(super) mod stack_copy;
#[cfg(test)]
pub(super) use copy_stack::DispatchArm;
#[cfg(any(test, feature = "own-o0-effects-experimental"))]
pub(super) use copy_stack::{CellWidth, RawCell};
#[cfg(any(test, feature = "own-o0-experimental"))]
pub(super) use copy_stack::{DispatchSite, FrameRegion, IndexSign, IndexedProjection};

#[cfg(any(test, feature = "own-o0-stream-report-model"))]
#[path = "asm/stream_frame.rs"]
mod stream_frame;
#[cfg(any(test, feature = "own-o0-effects-experimental"))]
#[path = "asm/typed_resource.rs"]
pub(super) mod typed_resource;
#[path = "asm/widths.rs"]
mod widths;
pub(super) use widths::{DivisionResult, IntegerWidth, ShiftDirection, Signedness};

const MAX_STACK_SLOTS: usize = 256;
const MAX_TEXT_BYTES: usize = 1024 * 1024;
const MAX_LABELS: usize = 65_536;
const MAX_FUNCTIONS: usize = 64;
const MAX_CALL_SITES: usize = 4096;

/// The scalar scratch pair and the remaining System V integer argument
/// registers. Only MOV/frame transport may use the additional registers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Register {
    Rax,
    Rcx,
    Rdx,
    Rsi,
    Rdi,
    R8,
    R9,
}

impl Register {
    /// One shared mapping for caller staging and callee parameter ingress.
    pub(super) fn sysv_argument(position: usize) -> Result<Self, AsmError> {
        match position {
            0 => Ok(Self::Rdi),
            1 => Ok(Self::Rsi),
            2 => Ok(Self::Rdx),
            3 => Ok(Self::Rcx),
            4 => Ok(Self::R8),
            5 => Ok(Self::R9),
            _ => Err(AsmError::InvalidArgumentRegister(position)),
        }
    }

    const fn code(self) -> u8 {
        match self {
            Self::Rax => 0,
            Self::Rcx => 1,
            Self::Rdx => 2,
            Self::Rsi => 6,
            Self::Rdi => 7,
            Self::R8 => 8,
            Self::R9 => 9,
        }
    }

    const fn low(self) -> u8 {
        self.code() & 7
    }

    const fn rex_r(self) -> u8 {
        (self.code() >> 3) << 2
    }

    const fn rex_b(self) -> u8 {
        self.code() >> 3
    }

    fn require_scratch(self) -> Result<(), AsmError> {
        if matches!(self, Self::Rax | Self::Rcx) {
            Ok(())
        } else {
            Err(AsmError::UnsupportedScratchRegister(self))
        }
    }
}

/// Equality and exact unsigned/signed scalar comparison conditions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Condition {
    Eq,
    Ne,
    Below,
    BelowEq,
    Above,
    AboveEq,
    Less,
    LessEq,
    Greater,
    GreaterEq,
}

impl Condition {
    const fn code(self) -> u8 {
        match self {
            Self::Eq => 4,
            Self::Ne => 5,
            Self::Below => 2,
            Self::BelowEq => 6,
            Self::Above => 7,
            Self::AboveEq => 3,
            Self::Less => 12,
            Self::LessEq => 14,
            Self::Greater => 15,
            Self::GreaterEq => 13,
        }
    }
}

/// A label is a local index allocated by an assembler, never a raw address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Label(usize);

/// A distinct local relocation identity, not a local block label or raw
/// address. The direct lowerer must construct it from the admitted canonical
/// source function index and independently bind that identity in its plan.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct FunctionId(usize);

impl FunctionId {
    pub(super) const fn new(index: usize) -> Self {
        Self(index)
    }

    pub(super) const fn index(self) -> usize {
        self.0
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct CallSite {
    pub(super) target: FunctionId,
    pub(super) opcode_offset: usize,
    pub(super) return_offset: usize,
}

#[derive(Clone, Debug)]
pub(super) struct RelocatableFunction {
    identity: FunctionId,
    text: Vec<u8>,
    frame: FrameLayout,
    calls: Vec<CallSite>,
}
impl RelocatableFunction {
    pub(super) fn identity(&self) -> FunctionId {
        self.identity
    }
    #[cfg(any(test, feature = "own-o0-line-model", feature = "own-o0-prefix-model"))]
    pub(super) fn bytes(&self) -> &[u8] {
        self.raw_text()
    }
    pub(super) fn frame(&self) -> FrameLayout {
        self.frame
    }
    pub(super) fn call_sites(&self) -> &[CallSite] {
        &self.calls
    }
}

impl RelocatableFunction {
    pub(super) fn raw_text(&self) -> &[u8] {
        &self.text
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct FunctionRange {
    pub(super) function: FunctionId,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) frame_bytes: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct LinkedCallSite {
    pub(super) caller: FunctionId,
    pub(super) target: FunctionId,
    pub(super) opcode_offset: usize,
    pub(super) return_offset: usize,
    pub(super) local_opcode_offset: usize,
    pub(super) local_return_offset: usize,
}

#[derive(Debug)]
pub(super) struct LinkedFunctions {
    bytes: Vec<u8>,
    ranges: Vec<FunctionRange>,
    calls: Vec<LinkedCallSite>,
}

impl LinkedFunctions {
    pub(super) fn into_parts(self) -> (Vec<u8>, Vec<FunctionRange>, Vec<LinkedCallSite>) {
        (self.bytes, self.ranges, self.calls)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct FrameLayout {
    slots: usize,
    bytes: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct StackSlot {
    slots: usize,
    displacement: i32,
}

impl StackSlot {
    pub(super) const fn displacement(&self) -> i32 {
        self.displacement
    }
}

impl FrameLayout {
    pub(super) fn new(slot_count: usize) -> Result<Self, AsmError> {
        if slot_count > MAX_STACK_SLOTS {
            return Err(AsmError::FrameTooLarge(slot_count));
        }
        let bytes = u32::try_from((slot_count * 8 + 15) & !15)
            .map_err(|_| AsmError::FrameTooLarge(slot_count))?;
        Ok(Self {
            slots: slot_count,
            bytes,
        })
    }

    pub(super) const fn slot_count(&self) -> usize {
        self.slots
    }

    pub(super) const fn frame_bytes(&self) -> u32 {
        self.bytes
    }

    pub(super) fn slot(&self, index: usize) -> Result<StackSlot, AsmError> {
        if index >= self.slot_count() {
            return Err(AsmError::InvalidSlot {
                index,
                slots: self.slots,
            });
        }
        // The size limit above ensures a nonzero, negative disp32.
        let displacement =
            -i32::try_from((index + 1) * 8).map_err(|_| AsmError::FrameTooLarge(self.slots))?;
        Ok(StackSlot {
            slots: self.slots,
            displacement,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum AsmError {
    FrameTooLarge(usize),
    InvalidSlot {
        index: usize,
        slots: usize,
    },
    MissingFrame,
    FrameNotAtStart,
    SlotFrameMismatch,
    #[cfg(any(test, feature = "own-o0-experimental"))]
    InvalidRegion {
        first: usize,
        words: usize,
        slots: usize,
    },
    #[cfg(any(test, feature = "own-o0-experimental"))]
    InvalidProjection {
        offset: usize,
        words: usize,
        extent: usize,
    },
    #[cfg(any(test, feature = "own-o0-experimental"))]
    InvalidRawCell {
        offset: usize,
        bytes: usize,
    },
    #[cfg(any(test, feature = "own-o0-experimental"))]
    RegionFrameMismatch,
    #[cfg(any(test, feature = "own-o0-experimental"))]
    RegionLengthMismatch,
    #[cfg(any(test, feature = "own-o0-experimental"))]
    OverlappingRegions,
    #[cfg(any(test, feature = "own-o0-experimental"))]
    InvalidIndexedProjection,
    #[cfg(any(test, feature = "own-o0-experimental"))]
    InvalidIndexSlot,
    #[cfg(any(test, feature = "own-o0-experimental"))]
    IndexAliasesRegion,
    UnsupportedScratchRegister(Register),
    InvalidArgumentRegister(usize),
    TextTooLarge,
    TooManyLabels,
    UnknownLabel(usize),
    DuplicateLabel(usize),
    UnboundLabel(usize),
    InvalidBranchTarget(usize),
    RelativeOutOfRange {
        target: usize,
        next: usize,
    },
    InvalidFixup,
    UnlinkedCalls,
    TooManyFunctions,
    TooManyCallSites,
    InvalidFunctionId(FunctionId),
    DuplicateFunction(FunctionId),
    UnknownFunction(FunctionId),
    CallCycle,
    InvalidCallRelocation,
    EmptyText,
}

impl fmt::Display for AsmError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::FrameTooLarge(n) => {
                write!(f, "O0 stack frame exceeds {MAX_STACK_SLOTS} slots: {n}")
            }
            Self::InvalidSlot { index, slots } => {
                write!(f, "O0 stack slot {index} is outside frame of {slots} slots")
            }
            Self::MissingFrame => f.write_str("O0 instruction requires an established frame"),
            Self::FrameNotAtStart => f.write_str("O0 frame prologue must be emitted once at start"),
            Self::SlotFrameMismatch => {
                f.write_str("O0 stack slot belongs to a different frame layout")
            }
            #[cfg(any(test, feature = "own-o0-experimental"))]
            Self::InvalidRegion {
                first,
                words,
                slots,
            } => {
                write!(
                    f,
                    "O0 region at word {first} of length {words} is outside frame of {slots}"
                )
            }
            #[cfg(any(test, feature = "own-o0-experimental"))]
            Self::InvalidProjection {
                offset,
                words,
                extent,
            } => {
                write!(
                    f,
                    "O0 region projection at {offset} of length {words} is outside {extent} words"
                )
            }
            #[cfg(any(test, feature = "own-o0-experimental"))]
            Self::InvalidRawCell { offset, bytes } => {
                write!(
                    f,
                    "O0 raw cell of {bytes} bytes at lane offset {offset} is unaligned or crosses its lane"
                )
            }
            #[cfg(any(test, feature = "own-o0-experimental"))]
            Self::RegionFrameMismatch => f.write_str("O0 region belongs to another frame layout"),
            #[cfg(any(test, feature = "own-o0-experimental"))]
            Self::RegionLengthMismatch => {
                f.write_str("O0 fixed copy regions have different word lengths")
            }
            #[cfg(any(test, feature = "own-o0-experimental"))]
            Self::OverlappingRegions => f.write_str("O0 fixed copy regions overlap"),
            #[cfg(any(test, feature = "own-o0-experimental"))]
            Self::InvalidIndexedProjection => {
                f.write_str("O0 dynamic fixed-array projection geometry differs")
            }
            #[cfg(any(test, feature = "own-o0-experimental"))]
            Self::InvalidIndexSlot => {
                f.write_str("O0 dynamic index is not an exact scalar frame slot")
            }
            #[cfg(any(test, feature = "own-o0-experimental"))]
            Self::IndexAliasesRegion => {
                f.write_str("O0 dynamic index aliases an array or staging region")
            }
            Self::UnsupportedScratchRegister(register) => {
                write!(f, "O0 scratch instruction cannot use {register:?}")
            }
            Self::InvalidArgumentRegister(index) => {
                write!(f, "O0 has no integer argument register for index {index}")
            }
            Self::TextTooLarge => write!(f, "O0 text exceeds {MAX_TEXT_BYTES} bytes"),
            Self::TooManyLabels => write!(f, "O0 text exceeds {MAX_LABELS} labels"),
            Self::UnknownLabel(id) => write!(f, "unknown O0 label {id}"),
            Self::DuplicateLabel(id) => write!(f, "duplicate O0 label {id}"),
            Self::UnboundLabel(id) => write!(f, "unbound O0 label {id}"),
            Self::InvalidBranchTarget(id) => write!(f, "O0 label {id} is not inside text"),
            Self::RelativeOutOfRange { target, next } => {
                write!(
                    f,
                    "O0 rel32 displacement from {next} to {target} does not fit"
                )
            }
            Self::InvalidFixup => f.write_str("invalid O0 relocation position"),
            Self::UnlinkedCalls => f.write_str("O0 direct-call text requires module relocation"),
            Self::TooManyFunctions => write!(f, "O0 module exceeds {MAX_FUNCTIONS} functions"),
            Self::TooManyCallSites => write!(f, "O0 module exceeds {MAX_CALL_SITES} call sites"),
            Self::InvalidFunctionId(id) => write!(f, "invalid O0 function identity {}", id.index()),
            Self::DuplicateFunction(id) => {
                write!(f, "duplicate O0 function identity {}", id.index())
            }
            Self::UnknownFunction(id) => write!(f, "unknown O0 function identity {}", id.index()),
            Self::CallCycle => f.write_str("cyclic O0 direct-call relocation graph"),
            Self::InvalidCallRelocation => f.write_str("invalid O0 direct-call relocation"),
            Self::EmptyText => f.write_str("empty O0 function text"),
        }
    }
}

impl std::error::Error for AsmError {}

#[derive(Clone, Copy, Debug)]
struct Fixup {
    label: Label,
    displacement_at: usize,
    next: usize,
}

#[derive(Debug)]
pub(super) struct Assembler {
    text: Vec<u8>,
    labels: Vec<Option<usize>>,
    fixups: Vec<Fixup>,
    calls: Vec<CallSite>,
    frame: Option<FrameLayout>,
}

impl Assembler {
    pub(super) fn new() -> Self {
        Self {
            text: Vec::new(),
            labels: Vec::new(),
            fixups: Vec::new(),
            calls: Vec::new(),
            frame: None,
        }
    }

    /// Raw text offset for private source-bound emission metadata.
    pub(super) fn position(&self) -> usize {
        self.text.len()
    }

    fn emit(&mut self, bytes: &[u8]) -> Result<(), AsmError> {
        if bytes.len() > MAX_TEXT_BYTES - self.text.len() {
            return Err(AsmError::TextTooLarge);
        }
        self.text.extend_from_slice(bytes);
        Ok(())
    }

    pub(super) fn prologue(&mut self, frame: FrameLayout) -> Result<(), AsmError> {
        if self.frame.is_some() || !self.text.is_empty() || self.labels.iter().any(Option::is_some)
        {
            return Err(AsmError::FrameNotAtStart);
        }
        // A SysV function enters with RSP % 16 == 8. Saving RBP and
        // allocating a multiple of 16 bytes restores 16-byte alignment.
        let mut bytes = [0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0, 0, 0, 0];
        bytes[7..].copy_from_slice(&frame.frame_bytes().to_le_bytes());
        let used = if frame.frame_bytes() == 0 {
            4
        } else {
            bytes.len()
        };
        self.emit(&bytes[..used])?;
        self.frame = Some(frame);
        Ok(())
    }

    pub(super) fn epilogue(&mut self) -> Result<(), AsmError> {
        self.frame.ok_or(AsmError::MissingFrame)?;
        // mov rsp, rbp; pop rbp; ret. RAX is unchanged.
        self.emit(&[0x48, 0x89, 0xec, 0x5d, 0xc3])
    }

    /// Original single resource frame close: the independent
    /// ownership observer checks vacancy at the explicit deallocation site
    /// before the ordinary frame-pointer restoration.
    #[cfg(any(test, feature = "own-o0-typed-sequence-profile-model"))]
    pub(super) fn explicit_resource_epilogue(&mut self) -> Result<(), AsmError> {
        let frame = self.frame.ok_or(AsmError::MissingFrame)?;
        let mut bytes = [0x48, 0x81, 0xc4, 0, 0, 0, 0];
        bytes[3..].copy_from_slice(&frame.frame_bytes().to_le_bytes());
        self.emit(&bytes)?;
        self.epilogue()
    }

    pub(super) fn mov_imm(&mut self, dst: Register, imm: u64) -> Result<(), AsmError> {
        dst.require_scratch()?;
        let mut bytes = [0x48, 0xb8 + dst.low(), 0, 0, 0, 0, 0, 0, 0, 0];
        bytes[2..].copy_from_slice(&imm.to_le_bytes());
        self.emit(&bytes)
    }

    pub(super) fn mov_reg(&mut self, dst: Register, src: Register) -> Result<(), AsmError> {
        self.reg_dst(0x89, dst, src)
    }

    fn reg_dst(&mut self, opcode: u8, dst: Register, src: Register) -> Result<(), AsmError> {
        // For /r opcodes with R/M destination, the reg field is src.
        self.emit(&[
            0x48 | src.rex_r() | dst.rex_b(),
            opcode,
            0xc0 | (src.low() << 3) | dst.low(),
        ])
    }

    fn scratch_dst(&mut self, opcode: u8, dst: Register, src: Register) -> Result<(), AsmError> {
        dst.require_scratch()?;
        src.require_scratch()?;
        self.reg_dst(opcode, dst, src)
    }

    fn frame_disp(&self, slot: StackSlot) -> Result<[u8; 4], AsmError> {
        let frame = self.frame.ok_or(AsmError::MissingFrame)?;
        if frame.slot_count() != slot.slots {
            return Err(AsmError::SlotFrameMismatch);
        }
        Ok(slot.displacement().to_le_bytes())
    }

    pub(super) fn load(&mut self, dst: Register, slot: StackSlot) -> Result<(), AsmError> {
        let disp = self.frame_disp(slot)?;
        // REX.W MOV r64, [RBP+disp32], Mod=10 and R/M=101.
        self.emit(&[
            0x48 | dst.rex_r(),
            0x8b,
            0x85 | (dst.low() << 3),
            disp[0],
            disp[1],
            disp[2],
            disp[3],
        ])
    }

    /// Only the two external SysV stack words at fixed positive RBP offsets.
    /// No arbitrary displacement, read of saved RBP/return PC or positive store.
    pub(super) fn load_external_stack_word(&mut self, position: usize) -> Result<(), AsmError> {
        self.frame.ok_or(AsmError::MissingFrame)?;
        let displacement = match position {
            6 => 16u8,
            7 => 24u8,
            _ => return Err(AsmError::InvalidArgumentRegister(position)),
        };
        self.emit(&[0x48, 0x8b, 0x85, displacement, 0, 0, 0])
    }

    /// Internal scalar-only selected proof transport. No ordinary positive
    /// displacement API, no entry pointer, no stores outside local frames.
    #[cfg(any(test, feature = "own-o0-experimental"))]
    pub(super) fn load_internal_wide_stack_word(
        &mut self,
        position: usize,
        arity: usize,
    ) -> Result<(), AsmError> {
        self.frame.ok_or(AsmError::MissingFrame)?;
        if !(6..32).contains(&position) || position >= arity || arity > 32 {
            return Err(AsmError::InvalidArgumentRegister(position));
        }
        let displacement = (16 + 8 * (position - 6)) as i32;
        let d = displacement.to_le_bytes();
        self.emit(&[0x48, 0x8b, 0x85, d[0], d[1], d[2], d[3]])
    }
    pub(super) fn store(&mut self, slot: StackSlot, src: Register) -> Result<(), AsmError> {
        let disp = self.frame_disp(slot)?;
        self.emit(&[
            0x48 | src.rex_r(),
            0x89,
            0x85 | (src.low() << 3),
            disp[0],
            disp[1],
            disp[2],
            disp[3],
        ])
    }

    pub(super) fn add(&mut self, dst: Register, src: Register) -> Result<(), AsmError> {
        self.scratch_dst(0x01, dst, src)
    }

    pub(super) fn sub(&mut self, dst: Register, src: Register) -> Result<(), AsmError> {
        self.scratch_dst(0x29, dst, src)
    }

    /// The low 64 bits agree for signed and unsigned multiplication.
    /// Any stronger source-level arithmetic requirement is checked elsewhere.
    pub(super) fn imul(&mut self, dst: Register, src: Register) -> Result<(), AsmError> {
        dst.require_scratch()?;
        src.require_scratch()?;
        // 0F AF uses REG destination rather than R/M destination.
        self.emit(&[0x48, 0x0f, 0xaf, 0xc0 | (dst.code() << 3) | src.code()])
    }

    pub(super) fn and(&mut self, dst: Register, src: Register) -> Result<(), AsmError> {
        self.scratch_dst(0x21, dst, src)
    }

    pub(super) fn or(&mut self, dst: Register, src: Register) -> Result<(), AsmError> {
        self.scratch_dst(0x09, dst, src)
    }

    pub(super) fn xor(&mut self, dst: Register, src: Register) -> Result<(), AsmError> {
        self.scratch_dst(0x31, dst, src)
    }

    pub(super) fn cmp(&mut self, lhs: Register, rhs: Register) -> Result<(), AsmError> {
        self.scratch_dst(0x39, lhs, rhs)
    }

    pub(super) fn test(&mut self, lhs: Register, rhs: Register) -> Result<(), AsmError> {
        self.scratch_dst(0x85, lhs, rhs)
    }

    pub(super) fn setcc(&mut self, dst: Register, condition: Condition) -> Result<(), AsmError> {
        dst.require_scratch()?;
        let reg = dst.low();
        // SETcc writes one byte. MOVZX r64,r/m8 then clears every other
        // bit, so a dirty prior register cannot become a noncanonical bool.
        self.emit(&[
            0x0f,
            0x90 | condition.code(),
            0xc0 | reg,
            0x48,
            0x0f,
            0xb6,
            0xc0 | (reg << 3) | reg,
        ])
    }

    pub(super) fn trap(&mut self) -> Result<(), AsmError> {
        self.emit(&[0x0f, 0x0b])
    }

    pub(super) fn new_label(&mut self) -> Result<Label, AsmError> {
        if self.labels.len() == MAX_LABELS {
            return Err(AsmError::TooManyLabels);
        }
        let label = Label(self.labels.len());
        self.labels.push(None);
        Ok(label)
    }

    pub(super) fn bind(&mut self, label: Label) -> Result<(), AsmError> {
        let entry = self
            .labels
            .get_mut(label.0)
            .ok_or(AsmError::UnknownLabel(label.0))?;
        if entry.is_some() {
            return Err(AsmError::DuplicateLabel(label.0));
        }
        *entry = Some(self.text.len());
        Ok(())
    }

    pub(super) fn jmp(&mut self, label: Label) -> Result<(), AsmError> {
        self.branch(&[0xe9], label)
    }

    pub(super) fn jcc(&mut self, condition: Condition, label: Label) -> Result<(), AsmError> {
        self.branch(&[0x0f, 0x80 | condition.code()], label)
    }

    fn branch(&mut self, opcodes: &[u8], label: Label) -> Result<(), AsmError> {
        if label.0 >= self.labels.len() {
            return Err(AsmError::UnknownLabel(label.0));
        }
        let len = opcodes.len() + 4;
        if len > MAX_TEXT_BYTES - self.text.len() {
            return Err(AsmError::TextTooLarge);
        }
        let displacement_at = self.text.len() + opcodes.len();
        self.text.extend_from_slice(opcodes);
        self.text.extend_from_slice(&[0; 4]);
        self.fixups.push(Fixup {
            label,
            displacement_at,
            next: self.text.len(),
        });
        Ok(())
    }

    /// Emit an unresolved direct call. Its target cannot be a CFG Label.
    /// The fixed frame prologue provides aligned RSP at each ordinary call.
    pub(super) fn call_local(&mut self, target: FunctionId) -> Result<CallSite, AsmError> {
        self.frame.ok_or(AsmError::MissingFrame)?;
        if target.index() >= MAX_FUNCTIONS {
            return Err(AsmError::InvalidFunctionId(target));
        }
        if self.calls.len() >= MAX_CALL_SITES {
            return Err(AsmError::TooManyCallSites);
        }
        let opcode_offset = self.text.len();
        self.emit(&[0xe8, 0, 0, 0, 0])?;
        let site = CallSite {
            target,
            opcode_offset,
            return_offset: self.text.len(),
        };
        self.calls.push(site);
        Ok(site)
    }

    pub(super) fn finish(mut self) -> Result<Vec<u8>, AsmError> {
        if !self.calls.is_empty() {
            return Err(AsmError::UnlinkedCalls);
        }
        self.resolve_local_branches()?;
        Ok(self.text)
    }

    pub(super) fn finish_relocatable(
        mut self,
        identity: FunctionId,
    ) -> Result<RelocatableFunction, AsmError> {
        let frame = self.frame.ok_or(AsmError::MissingFrame)?;
        if identity.index() >= MAX_FUNCTIONS {
            return Err(AsmError::InvalidFunctionId(identity));
        }
        self.resolve_local_branches()?;
        Ok(RelocatableFunction {
            identity,
            text: self.text,
            frame,
            calls: self.calls,
        })
    }

    fn resolve_local_branches(&mut self) -> Result<(), AsmError> {
        if self.text.is_empty() {
            return Err(AsmError::EmptyText);
        }
        // Labels may alias, but every declared block must have a bound
        // position inside the text. An end-of-text label is not a target.
        for (index, offset) in self.labels.iter().enumerate() {
            let offset = offset.ok_or(AsmError::UnboundLabel(index))?;
            if offset >= self.text.len() {
                return Err(AsmError::InvalidBranchTarget(index));
            }
        }
        for fixup in &self.fixups {
            let target = self
                .labels
                .get(fixup.label.0)
                .ok_or(AsmError::UnknownLabel(fixup.label.0))?
                .ok_or(AsmError::UnboundLabel(fixup.label.0))?;
            let disp = rel32(target, fixup.next)?.to_le_bytes();
            let patch_end = fixup
                .displacement_at
                .checked_add(4)
                .ok_or(AsmError::InvalidFixup)?;
            if patch_end != fixup.next {
                return Err(AsmError::InvalidFixup);
            }
            self.text
                .get_mut(fixup.displacement_at..patch_end)
                .ok_or(AsmError::InvalidFixup)?
                .copy_from_slice(&disp);
        }
        Ok(())
    }
}

/// Link independently emitted functions in deterministic layout order:
/// the startup target first, then ascending canonical relocation identities.
/// A failed relocation cannot return a partially patched module.
pub(super) fn link_functions(
    mut functions: Vec<RelocatableFunction>,
    root: FunctionId,
) -> Result<LinkedFunctions, AsmError> {
    if functions.len() > MAX_FUNCTIONS {
        return Err(AsmError::TooManyFunctions);
    }
    if !functions.iter().any(|function| function.identity == root) {
        return Err(AsmError::UnknownFunction(root));
    }
    functions.sort_by_key(|function| (function.identity != root, function.identity));

    let mut by_id = BTreeMap::new();
    let mut ranges = Vec::new();
    let mut total = 0usize;
    let mut total_calls = 0usize;
    for function in &functions {
        if function.identity.index() >= MAX_FUNCTIONS {
            return Err(AsmError::InvalidFunctionId(function.identity));
        }
        if function.text.is_empty() {
            return Err(AsmError::EmptyText);
        }
        let end = total
            .checked_add(function.text.len())
            .filter(|&n| n <= MAX_TEXT_BYTES)
            .ok_or(AsmError::TextTooLarge)?;
        total_calls = total_calls
            .checked_add(function.calls.len())
            .filter(|&n| n <= MAX_CALL_SITES)
            .ok_or(AsmError::TooManyCallSites)?;
        let range = FunctionRange {
            function: function.identity,
            start: total,
            end,
            frame_bytes: function.frame.frame_bytes(),
        };
        if by_id.insert(function.identity, range).is_some() {
            return Err(AsmError::DuplicateFunction(function.identity));
        }
        ranges.push(range);
        total = end;
    }

    // Validate the relocation graph before patching bytes. The ABI planner
    // also checks the exact source graph and stack budget; this independent
    // relocation check does not substitute for those obligations.
    let mut targets = BTreeMap::new();
    for function in &functions {
        let mut outgoing = BTreeSet::new();
        let mut previous_end = 0;
        for site in &function.calls {
            if !by_id.contains_key(&site.target) {
                return Err(AsmError::UnknownFunction(site.target));
            }
            let expected_end = site
                .opcode_offset
                .checked_add(5)
                .ok_or(AsmError::InvalidCallRelocation)?;
            if site.opcode_offset < previous_end
                || site.return_offset != expected_end
                || site.return_offset >= function.text.len()
                || function.text.get(site.opcode_offset..site.return_offset)
                    != Some(&[0xe8, 0, 0, 0, 0])
            {
                return Err(AsmError::InvalidCallRelocation);
            }
            previous_end = site.return_offset;
            outgoing.insert(site.target);
        }
        targets.insert(function.identity, outgoing);
    }
    let mut pending = by_id.keys().copied().collect::<BTreeSet<_>>();
    while !pending.is_empty() {
        let leaf = pending.iter().copied().find(|id| {
            targets
                .get(id)
                .is_some_and(|outgoing| outgoing.is_disjoint(&pending))
        });
        pending.remove(&leaf.ok_or(AsmError::CallCycle)?);
    }

    let mut bytes = Vec::with_capacity(total);
    let mut calls = Vec::with_capacity(total_calls);
    for function in functions {
        let range = by_id
            .get(&function.identity)
            .ok_or(AsmError::UnknownFunction(function.identity))?;
        if bytes.len() != range.start {
            return Err(AsmError::InvalidCallRelocation);
        }
        bytes.extend_from_slice(&function.text);
        for site in function.calls {
            let target = by_id
                .get(&site.target)
                .ok_or(AsmError::UnknownFunction(site.target))?;
            let opcode_offset = range
                .start
                .checked_add(site.opcode_offset)
                .ok_or(AsmError::InvalidCallRelocation)?;
            let return_offset = range
                .start
                .checked_add(site.return_offset)
                .ok_or(AsmError::InvalidCallRelocation)?;
            let displacement_at = opcode_offset
                .checked_add(1)
                .ok_or(AsmError::InvalidCallRelocation)?;
            if return_offset >= range.end || displacement_at.checked_add(4) != Some(return_offset) {
                return Err(AsmError::InvalidCallRelocation);
            }
            let disp = rel32(target.start, return_offset)?.to_le_bytes();
            bytes
                .get_mut(displacement_at..return_offset)
                .ok_or(AsmError::InvalidCallRelocation)?
                .copy_from_slice(&disp);
            calls.push(LinkedCallSite {
                caller: function.identity,
                target: site.target,
                opcode_offset,
                return_offset,
                local_opcode_offset: site.opcode_offset,
                local_return_offset: site.return_offset,
            });
        }
    }
    Ok(LinkedFunctions {
        bytes,
        ranges,
        calls,
    })
}

fn rel32(target: usize, next: usize) -> Result<i32, AsmError> {
    let bad = || AsmError::RelativeOutOfRange { target, next };
    let target_i = i128::try_from(target).map_err(|_| bad())?;
    let next_i = i128::try_from(next).map_err(|_| bad())?;
    i32::try_from(target_i - next_i).map_err(|_| bad())
}

#[cfg(test)]
mod tests {
    use super::*;
    use Register::{Rax, Rcx};

    #[test]
    fn exact_frame_immediate_stack_and_alu_encodings() {
        let frame = FrameLayout::new(3).unwrap();
        assert_eq!(frame.frame_bytes(), 32);
        let mut a = Assembler::new();
        a.prologue(frame).unwrap();
        a.mov_imm(Rax, 0x8877_6655_4433_2211).unwrap();
        a.store(frame.slot(0).unwrap(), Rax).unwrap();
        a.load(Rcx, frame.slot(0).unwrap()).unwrap();
        a.mov_imm(Rax, 0xffff_ffff_ffff_ffff).unwrap();
        a.mov_reg(Rcx, Rax).unwrap();
        a.add(Rax, Rcx).unwrap();
        a.sub(Rcx, Rax).unwrap();
        a.imul(Rax, Rcx).unwrap();
        a.and(Rcx, Rax).unwrap();
        a.or(Rax, Rcx).unwrap();
        a.xor(Rcx, Rax).unwrap();
        a.cmp(Rax, Rcx).unwrap();
        a.test(Rcx, Rcx).unwrap();
        a.store(frame.slot(2).unwrap(), Rcx).unwrap();
        a.load(Rax, frame.slot(2).unwrap()).unwrap();
        a.epilogue().unwrap();
        assert_eq!(
            a.finish().unwrap(),
            [
                0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0x20, 0, 0, 0, 0x48, 0xb8, 0x11, 0x22,
                0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x48, 0x89, 0x85, 0xf8, 0xff, 0xff, 0xff, 0x48,
                0x8b, 0x8d, 0xf8, 0xff, 0xff, 0xff, 0x48, 0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                0xff, 0xff, 0x48, 0x89, 0xc1, 0x48, 0x01, 0xc8, 0x48, 0x29, 0xc1, 0x48, 0x0f, 0xaf,
                0xc1, 0x48, 0x21, 0xc1, 0x48, 0x09, 0xc8, 0x48, 0x31, 0xc1, 0x48, 0x39, 0xc8, 0x48,
                0x85, 0xc9, 0x48, 0x89, 0x8d, 0xe8, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0xe8, 0xff,
                0xff, 0xff, 0x48, 0x89, 0xec, 0x5d, 0xc3,
            ],
        );
    }

    #[test]
    fn exact_all_conditions_normalize_and_use_matching_branch_codes() {
        // Independently specified low condition encodings, not derived from
        // the production Condition::code accessor.
        for (condition, set, jump) in [
            (Condition::Eq, 0x94, 0x84),
            (Condition::Ne, 0x95, 0x85),
            (Condition::Below, 0x92, 0x82),
            (Condition::BelowEq, 0x96, 0x86),
            (Condition::Above, 0x97, 0x87),
            (Condition::AboveEq, 0x93, 0x83),
        ] {
            let mut a = Assembler::new();
            let label = a.new_label().unwrap();
            a.setcc(Rax, condition).unwrap();
            a.setcc(Rcx, condition).unwrap();
            a.jcc(condition, label).unwrap();
            a.trap().unwrap();
            a.bind(label).unwrap();
            a.trap().unwrap();
            assert_eq!(
                a.finish().unwrap(),
                [
                    0x0f, set, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x0f, set, 0xc1, 0x48, 0x0f, 0xb6,
                    0xc9, 0x0f, jump, 2, 0, 0, 0, 0x0f, 0x0b, 0x0f, 0x0b,
                ]
            );
        }
    }

    #[test]
    fn forward_backward_and_alias_relocations_are_relative_to_next_instruction() {
        let mut a = Assembler::new();
        let entry = a.new_label().unwrap();
        let forward = a.new_label().unwrap();
        let alias = a.new_label().unwrap();
        a.bind(entry).unwrap();
        a.jmp(forward).unwrap(); // next=5, target=11, +6
        a.jcc(Condition::Ne, entry).unwrap(); // next=11, target=0, -11
        a.bind(forward).unwrap();
        a.bind(alias).unwrap();
        a.jmp(alias).unwrap(); // next=16, target=11, -5
        a.trap().unwrap();
        assert_eq!(
            a.finish().unwrap(),
            [
                0xe9, 6, 0, 0, 0, 0x0f, 0x85, 0xf5, 0xff, 0xff, 0xff, 0xe9, 0xfb, 0xff, 0xff, 0xff,
                0x0f, 0x0b,
            ]
        );
        assert_eq!(rel32(i32::MAX as usize, 0), Ok(i32::MAX));
        assert_eq!(rel32(0, i32::MAX as usize + 1), Ok(i32::MIN));
        assert!(matches!(
            rel32(i32::MAX as usize + 1, 0),
            Err(AsmError::RelativeOutOfRange { .. })
        ));
        assert!(matches!(
            rel32(0, i32::MAX as usize + 2),
            Err(AsmError::RelativeOutOfRange { .. })
        ));
    }

    #[test]
    fn rejects_invalid_labels_and_frames_without_partial_emission() {
        assert_eq!(FrameLayout::new(257), Err(AsmError::FrameTooLarge(257)));
        let maximum = FrameLayout::new(256).unwrap();
        assert_eq!(maximum.frame_bytes(), 2048);
        assert!(matches!(
            maximum.slot(256),
            Err(AsmError::InvalidSlot { .. })
        ));
        let tiny = FrameLayout::new(1).unwrap();
        let zero = FrameLayout::new(0).unwrap();

        let mut a = Assembler::new();
        assert_eq!(
            a.load(Rax, tiny.slot(0).unwrap()),
            Err(AsmError::MissingFrame)
        );
        assert_eq!(a.epilogue(), Err(AsmError::MissingFrame));
        assert_eq!(a.jmp(Label(0)), Err(AsmError::UnknownLabel(0)));
        assert!(a.text.is_empty());
        a.prologue(tiny).unwrap();
        assert_eq!(a.prologue(tiny), Err(AsmError::FrameNotAtStart));
        assert_eq!(
            a.store(maximum.slot(255).unwrap(), Rax),
            Err(AsmError::SlotFrameMismatch)
        );
        a.epilogue().unwrap();
        assert_eq!(
            a.finish().unwrap(),
            [
                0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0x10, 0, 0, 0, 0x48, 0x89, 0xec, 0x5d,
                0xc3,
            ]
        );

        let mut a = Assembler::new();
        a.prologue(zero).unwrap();
        a.epilogue().unwrap();
        assert_eq!(
            a.finish().unwrap(),
            [0x55, 0x48, 0x89, 0xe5, 0x48, 0x89, 0xec, 0x5d, 0xc3]
        );

        let mut a = Assembler::new();
        let unbound = a.new_label().unwrap();
        a.jmp(unbound).unwrap();
        assert_eq!(a.finish(), Err(AsmError::UnboundLabel(0)));

        let mut a = Assembler::new();
        let outside = a.new_label().unwrap();
        a.jmp(outside).unwrap();
        a.bind(outside).unwrap();
        assert_eq!(a.bind(outside), Err(AsmError::DuplicateLabel(0)));
        assert_eq!(a.finish(), Err(AsmError::InvalidBranchTarget(0)));

        let mut a = Assembler::new();
        assert_eq!(
            a.emit(&vec![0; MAX_TEXT_BYTES + 1]),
            Err(AsmError::TextTooLarge)
        );
        assert!(a.text.is_empty());
        for _ in 0..MAX_LABELS {
            a.new_label().unwrap();
        }
        assert_eq!(a.new_label(), Err(AsmError::TooManyLabels));
        assert_eq!(a.finish(), Err(AsmError::EmptyText));
    }

    #[test]
    fn exact_six_argument_register_frame_transfers() {
        use Register::{R8, R9, Rdi, Rdx, Rsi};

        let frame = FrameLayout::new(6).unwrap();
        let mut a = Assembler::new();
        a.prologue(frame).unwrap();
        // Full-width transfers into independent fixed slots, then copies
        // back out. Low and high register prefixes have independent goldens.
        for (i, expected) in [Rdi, Rsi, Rdx, Rcx, R8, R9].into_iter().enumerate() {
            let reg = Register::sysv_argument(i).unwrap();
            assert_eq!(reg, expected);
            a.store(frame.slot(i).unwrap(), reg).unwrap();
        }
        for i in 0..6 {
            a.load(Register::sysv_argument(i).unwrap(), frame.slot(i).unwrap())
                .unwrap();
        }
        assert_eq!(
            Register::sysv_argument(6),
            Err(AsmError::InvalidArgumentRegister(6))
        );
        a.mov_reg(R8, Rax).unwrap();
        a.mov_reg(Rax, R8).unwrap();
        a.mov_reg(R9, R8).unwrap();
        a.mov_reg(Rdi, R9).unwrap();
        let before = a.text.len();
        assert_eq!(
            a.add(R8, Rax),
            Err(AsmError::UnsupportedScratchRegister(R8))
        );
        assert_eq!(
            a.imul(Rax, R9),
            Err(AsmError::UnsupportedScratchRegister(R9))
        );
        assert_eq!(
            a.setcc(Rsi, Condition::Eq),
            Err(AsmError::UnsupportedScratchRegister(Rsi))
        );
        assert_eq!(
            a.mov_imm(Rdx, 1),
            Err(AsmError::UnsupportedScratchRegister(Rdx))
        );
        assert_eq!(a.text.len(), before);
        a.epilogue().unwrap();
        assert_eq!(
            a.finish().unwrap(),
            [
                0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0x30, 0, 0, 0, 0x48, 0x89, 0xbd, 0xf8,
                0xff, 0xff, 0xff, 0x48, 0x89, 0xb5, 0xf0, 0xff, 0xff, 0xff, 0x48, 0x89, 0x95, 0xe8,
                0xff, 0xff, 0xff, 0x48, 0x89, 0x8d, 0xe0, 0xff, 0xff, 0xff, 0x4c, 0x89, 0x85, 0xd8,
                0xff, 0xff, 0xff, 0x4c, 0x89, 0x8d, 0xd0, 0xff, 0xff, 0xff, 0x48, 0x8b, 0xbd, 0xf8,
                0xff, 0xff, 0xff, 0x48, 0x8b, 0xb5, 0xf0, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x95, 0xe8,
                0xff, 0xff, 0xff, 0x48, 0x8b, 0x8d, 0xe0, 0xff, 0xff, 0xff, 0x4c, 0x8b, 0x85, 0xd8,
                0xff, 0xff, 0xff, 0x4c, 0x8b, 0x8d, 0xd0, 0xff, 0xff, 0xff, 0x49, 0x89, 0xc0, 0x4c,
                0x89, 0xc0, 0x4d, 0x89, 0xc1, 0x4c, 0x89, 0xcf, 0x48, 0x89, 0xec, 0x5d, 0xc3,
            ]
        );
    }

    fn emit_function(identity: usize, calls: &[usize]) -> RelocatableFunction {
        let mut a = Assembler::new();
        a.prologue(FrameLayout::new(0).unwrap()).unwrap();
        for &target in calls {
            a.call_local(FunctionId::new(target)).unwrap();
        }
        a.epilogue().unwrap();
        a.finish_relocatable(FunctionId::new(identity)).unwrap()
    }

    fn emit_leaf(identity: usize) -> RelocatableFunction {
        let mut a = Assembler::new();
        a.prologue(FrameLayout::new(0).unwrap()).unwrap();
        a.mov_imm(Rax, 0x8877_6655_4433_2211).unwrap();
        a.epilogue().unwrap();
        a.finish_relocatable(FunctionId::new(identity)).unwrap()
    }

    #[test]
    fn exact_direct_calls_patch_forward_and_backward_entries_and_rebase_metadata() {
        let root = FunctionId::new(2);
        let linked = link_functions(
            vec![
                emit_function(1, &[0]),
                emit_leaf(0),
                emit_function(2, &[1, 0]),
            ],
            root,
        )
        .unwrap();
        let (bytes, ranges, calls) = linked.into_parts();
        // Root: [0,19), leaf: [19,38), helper: [38,52). E8
        // displacements relative to the next instruction: +29, +5, -28.
        assert_eq!(
            bytes,
            [
                0x55, 0x48, 0x89, 0xe5, 0xe8, 0x1d, 0, 0, 0, 0xe8, 5, 0, 0, 0, 0x48, 0x89, 0xec,
                0x5d, 0xc3, 0x55, 0x48, 0x89, 0xe5, 0x48, 0xb8, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66,
                0x77, 0x88, 0x48, 0x89, 0xec, 0x5d, 0xc3, 0x55, 0x48, 0x89, 0xe5, 0xe8, 0xe4, 0xff,
                0xff, 0xff, 0x48, 0x89, 0xec, 0x5d, 0xc3,
            ]
        );
        assert_eq!(
            ranges,
            [
                FunctionRange {
                    function: root,
                    start: 0,
                    end: 19,
                    frame_bytes: 0
                },
                FunctionRange {
                    function: FunctionId::new(0),
                    start: 19,
                    end: 38,
                    frame_bytes: 0
                },
                FunctionRange {
                    function: FunctionId::new(1),
                    start: 38,
                    end: 52,
                    frame_bytes: 0
                },
            ]
        );
        assert_eq!(
            calls,
            [
                LinkedCallSite {
                    caller: root,
                    target: FunctionId::new(1),
                    opcode_offset: 4,
                    return_offset: 9,
                    local_opcode_offset: 4,
                    local_return_offset: 9
                },
                LinkedCallSite {
                    caller: root,
                    target: FunctionId::new(0),
                    opcode_offset: 9,
                    return_offset: 14,
                    local_opcode_offset: 9,
                    local_return_offset: 14
                },
                LinkedCallSite {
                    caller: FunctionId::new(1),
                    target: FunctionId::new(0),
                    opcode_offset: 42,
                    return_offset: 47,
                    local_opcode_offset: 4,
                    local_return_offset: 9
                },
            ]
        );
        let reordered = link_functions(
            vec![
                emit_function(2, &[1, 0]),
                emit_function(1, &[0]),
                emit_leaf(0),
            ],
            root,
        )
        .unwrap()
        .into_parts();
        assert_eq!(reordered, (bytes, ranges, calls));
    }

    #[test]
    fn local_jumps_relocate_separately_and_call_continuation_remains_in_function() {
        let root = FunctionId::new(0);
        let callee = FunctionId::new(1);
        let mut a = Assembler::new();
        a.prologue(FrameLayout::new(0).unwrap()).unwrap();
        let block = a.new_label().unwrap();
        a.jmp(block).unwrap();
        a.trap().unwrap();
        a.bind(block).unwrap();
        let call = a.call_local(callee).unwrap();
        assert_eq!(
            call,
            CallSite {
                target: callee,
                opcode_offset: 11,
                return_offset: 16
            }
        );
        a.epilogue().unwrap();
        let function = a.finish_relocatable(root).unwrap();
        assert_eq!(function.text[4..11], [0xe9, 2, 0, 0, 0, 0x0f, 0x0b]);
        assert_eq!(function.text[11..16], [0xe8, 0, 0, 0, 0]);
        let (bytes, ranges, _) = link_functions(vec![emit_leaf(1), function], root)
            .unwrap()
            .into_parts();
        assert_eq!(ranges[0].end, 21);
        assert_eq!(bytes[11..16], [0xe8, 5, 0, 0, 0]);
    }

    #[test]
    fn rejects_unlinked_calls_missing_duplicate_cyclic_and_corrupt_relocations() {
        let root = FunctionId::new(0);
        let callee = FunctionId::new(1);
        let mut a = Assembler::new();
        assert_eq!(a.call_local(root), Err(AsmError::MissingFrame));
        a.prologue(FrameLayout::new(0).unwrap()).unwrap();
        let before = a.text.len();
        assert_eq!(
            a.call_local(FunctionId::new(MAX_FUNCTIONS)),
            Err(AsmError::InvalidFunctionId(FunctionId::new(MAX_FUNCTIONS)))
        );
        assert_eq!(a.text.len(), before);
        a.call_local(callee).unwrap();
        a.epilogue().unwrap();
        assert!(matches!(a.finish(), Err(AsmError::UnlinkedCalls)));

        assert!(
            matches!(link_functions(vec![emit_function(0,&[1])],root),Err(AsmError::UnknownFunction(id)) if id==callee)
        );
        assert!(
            matches!(link_functions(vec![emit_leaf(1)],root),Err(AsmError::UnknownFunction(id)) if id==root)
        );
        assert!(
            matches!(link_functions(vec![emit_leaf(0),emit_leaf(0)],root),Err(AsmError::DuplicateFunction(id)) if id==root)
        );
        assert!(matches!(
            link_functions(vec![emit_function(0, &[0])], root),
            Err(AsmError::CallCycle)
        ));
        assert!(matches!(
            link_functions(vec![emit_function(0, &[1]), emit_function(1, &[0])], root),
            Err(AsmError::CallCycle)
        ));

        for mutation in 0..7 {
            let mut function = emit_function(0, &[1]);
            match mutation {
                0 => function.text[4] = 0xe9, // wrong opcode
                1 => function.text[5] = 1,    // overwritten placeholder
                2 => function.calls[0].return_offset += 1,
                3 => function.calls[0].opcode_offset = usize::MAX,
                4 => function.calls.push(function.calls[0]), // duplicate/overlap
                5 => function.text.truncate(9),              // continuation outside
                6 => {
                    function.calls[0].opcode_offset = 5;
                    function.calls[0].return_offset = 10;
                }
                _ => unreachable!(),
            }
            assert!(
                matches!(
                    link_functions(vec![function, emit_leaf(1)], root),
                    Err(AsmError::InvalidCallRelocation)
                ),
                "mutation {mutation}"
            );
        }

        // A whole module obeys the same text and site ceilings as its
        // individual functions; no partial bytes are returned on overflow.
        let mut oversized = emit_leaf(0);
        oversized.text.resize(MAX_TEXT_BYTES, 0);
        assert!(matches!(
            link_functions(vec![oversized, emit_leaf(1)], root),
            Err(AsmError::TextTooLarge)
        ));
        let mut a = Assembler::new();
        a.prologue(FrameLayout::new(0).unwrap()).unwrap();
        for _ in 0..MAX_CALL_SITES {
            a.call_local(callee).unwrap();
        }
        let before = a.text.len();
        assert_eq!(a.call_local(callee), Err(AsmError::TooManyCallSites));
        assert_eq!(a.text.len(), before);
        a.epilogue().unwrap();
        assert!(matches!(
            link_functions(
                vec![
                    a.finish_relocatable(root).unwrap(),
                    emit_function(1, &[2]),
                    emit_leaf(2)
                ],
                root
            ),
            Err(AsmError::TooManyCallSites)
        ));
    }
}
