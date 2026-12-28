//! Small, deliberately closed x86-64 instruction encoder for the O0 backend.
//! There is no arbitrary byte insertion interface. This module owns only
//! instruction bytes, fixed frame addressing and intra-function relocations;
//! source checking, machine validation and ELF packaging are separate.

use std::fmt;

const MAX_STACK_SLOTS: usize = 256;
const MAX_TEXT_BYTES: usize = 1024 * 1024;
const MAX_LABELS: usize = 65_536;

/// Initial scalar lowering uses just these two caller-saved registers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Register {
    Rax,
    Rcx,
}

impl Register {
    const fn code(self) -> u8 {
        match self {
            Self::Rax => 0,
            Self::Rcx => 1,
        }
    }
}

/// Unsigned / equality conditions for the first scalar subset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Condition {
    Eq,
    Ne,
    Below,
    BelowEq,
    Above,
    AboveEq,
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
        }
    }
}

/// A label is a local index allocated by an assembler, never a raw address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Label(usize);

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
    InvalidSlot { index: usize, slots: usize },
    MissingFrame,
    FrameNotAtStart,
    SlotFrameMismatch,
    TextTooLarge,
    TooManyLabels,
    UnknownLabel(usize),
    DuplicateLabel(usize),
    UnboundLabel(usize),
    InvalidBranchTarget(usize),
    RelativeOutOfRange { target: usize, next: usize },
    InvalidFixup,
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
    frame: Option<FrameLayout>,
}

impl Assembler {
    pub(super) fn new() -> Self {
        Self {
            text: Vec::new(),
            labels: Vec::new(),
            fixups: Vec::new(),
            frame: None,
        }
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

    pub(super) fn mov_imm(&mut self, dst: Register, imm: u64) -> Result<(), AsmError> {
        let mut bytes = [0x48, 0xb8 + dst.code(), 0, 0, 0, 0, 0, 0, 0, 0];
        bytes[2..].copy_from_slice(&imm.to_le_bytes());
        self.emit(&bytes)
    }

    pub(super) fn mov_reg(&mut self, dst: Register, src: Register) -> Result<(), AsmError> {
        self.reg_dst(0x89, dst, src)
    }

    fn reg_dst(&mut self, opcode: u8, dst: Register, src: Register) -> Result<(), AsmError> {
        // For /r opcodes with R/M destination, the reg field is src.
        self.emit(&[0x48, opcode, 0xc0 | (src.code() << 3) | dst.code()])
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
            0x48,
            0x8b,
            0x85 | (dst.code() << 3),
            disp[0],
            disp[1],
            disp[2],
            disp[3],
        ])
    }

    pub(super) fn store(&mut self, slot: StackSlot, src: Register) -> Result<(), AsmError> {
        let disp = self.frame_disp(slot)?;
        self.emit(&[
            0x48,
            0x89,
            0x85 | (src.code() << 3),
            disp[0],
            disp[1],
            disp[2],
            disp[3],
        ])
    }

    pub(super) fn add(&mut self, dst: Register, src: Register) -> Result<(), AsmError> {
        self.reg_dst(0x01, dst, src)
    }

    pub(super) fn sub(&mut self, dst: Register, src: Register) -> Result<(), AsmError> {
        self.reg_dst(0x29, dst, src)
    }

    /// The low 64 bits agree for signed and unsigned multiplication.
    /// Any stronger source-level arithmetic requirement is checked elsewhere.
    pub(super) fn imul(&mut self, dst: Register, src: Register) -> Result<(), AsmError> {
        // 0F AF uses REG destination rather than R/M destination.
        self.emit(&[0x48, 0x0f, 0xaf, 0xc0 | (dst.code() << 3) | src.code()])
    }

    pub(super) fn and(&mut self, dst: Register, src: Register) -> Result<(), AsmError> {
        self.reg_dst(0x21, dst, src)
    }

    pub(super) fn or(&mut self, dst: Register, src: Register) -> Result<(), AsmError> {
        self.reg_dst(0x09, dst, src)
    }

    pub(super) fn xor(&mut self, dst: Register, src: Register) -> Result<(), AsmError> {
        self.reg_dst(0x31, dst, src)
    }

    pub(super) fn cmp(&mut self, lhs: Register, rhs: Register) -> Result<(), AsmError> {
        self.reg_dst(0x39, lhs, rhs)
    }

    pub(super) fn test(&mut self, lhs: Register, rhs: Register) -> Result<(), AsmError> {
        self.reg_dst(0x85, lhs, rhs)
    }

    pub(super) fn setcc(&mut self, dst: Register, condition: Condition) -> Result<(), AsmError> {
        let reg = dst.code();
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

    pub(super) fn finish(mut self) -> Result<Vec<u8>, AsmError> {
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
        for fixup in self.fixups {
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
        Ok(self.text)
    }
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
}
