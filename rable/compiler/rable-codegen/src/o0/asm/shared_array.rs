//! Narrow ascending backing capability and one fixed shared-array formal.
//! No generic raw-address, arbitrary base register, pointer store or indexing.
use super::{AsmError, Assembler, FrameLayout, StackSlot};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct AscendingArray {
    frame: FrameLayout,
    first: usize,
    len: usize,
}
impl AscendingArray {
    pub(in super::super) fn new(
        frame: FrameLayout,
        first: usize,
        len: usize,
    ) -> Result<Self, AsmError> {
        if len == 0
            || len > 256
            || first
                .checked_add(len)
                .is_none_or(|n| n > frame.slot_count())
        {
            return Err(AsmError::InvalidRegion {
                first,
                words: len,
                slots: frame.slot_count(),
            });
        }
        Ok(Self { frame, first, len })
    }
    pub(in super::super) fn cell(self, index: usize) -> Result<StackSlot, AsmError> {
        if index >= self.len {
            return Err(AsmError::InvalidProjection {
                offset: index,
                words: 1,
                extent: self.len,
            });
        }
        // Logical slot 0 occupies deepest address; every next cell is +8.
        self.frame.slot(self.first + self.len - 1 - index)
    }
}
#[derive(Clone, Copy)]
pub(in super::super) struct SharedArrayCell {
    len: usize,
    index: usize,
}
impl SharedArrayCell {
    pub(in super::super) fn new(len: usize, index: usize) -> Result<Self, AsmError> {
        if len == 0 || len > 256 || index >= len {
            return Err(AsmError::InvalidProjection {
                offset: index,
                words: 1,
                extent: len,
            });
        }
        Ok(Self { len, index })
    }
}
impl Assembler {
    /// Exact first private argument only; no pointer value exposed to caller.
    pub(in super::super) fn shared_array_argument(
        &mut self,
        owner: AscendingArray,
    ) -> Result<(), AsmError> {
        let disp = self.frame_disp(owner.cell(0)?)?;
        self.emit(&[0x48, 0x8d, 0xbd, disp[0], disp[1], disp[2], disp[3]])
    }
    /// Exact RDI fixed shared formal -> RAX one canonical source word.
    /// Authority remains with source plan and independent observer.
    pub(in super::super) fn shared_array_cell(
        &mut self,
        cell: SharedArrayCell,
    ) -> Result<(), AsmError> {
        self.frame.ok_or(AsmError::MissingFrame)?;
        if cell.index >= cell.len {
            return Err(AsmError::InvalidProjection {
                offset: cell.index,
                words: 1,
                extent: cell.len,
            });
        }
        let d = ((cell.index * 8) as i32).to_le_bytes();
        self.emit(&[0x48, 0x8b, 0x87, d[0], d[1], d[2], d[3]])
    }
}

#[cfg(any(test, feature = "own-o0-partial-shared-slice-model"))]
impl Assembler {
    /// Exact original ascending backing pointer plus the already checked
    /// runtime range offset in RAX, in units of canonical source words.
    /// No generic destination/address/register or pointer escape.
    pub(in super::super) fn partial_shared_array_argument(
        &mut self,
        owner: AscendingArray,
    ) -> Result<(), AsmError> {
        self.shared_array_argument(owner)?;
        // LEA RDI, [RDI + RAX*8]
        self.emit(&[0x48, 0x8d, 0x3c, 0xc7])
    }

    /// A separate dynamic-view read capability: the actual incoming RSI
    /// length, not a backing array's fixed extent, guards the RDI cell.
    /// Only the first private shared-slice leaf's constant source index.
    pub(in super::super) fn shared_slice_guarded_cell(
        &mut self,
        index: usize,
        trap: super::Label,
    ) -> Result<(), AsmError> {
        self.frame.ok_or(AsmError::MissingFrame)?;
        if index >= 64 {
            return Err(AsmError::InvalidProjection {
                offset: index,
                words: 1,
                extent: 64,
            });
        }
        self.mov_reg(super::Register::Rcx, super::Register::Rsi)?;
        self.mov_imm(super::Register::Rax, index as u64)?;
        self.cmp(super::Register::Rax, super::Register::Rcx)?;
        self.jcc(super::Condition::AboveEq, trap)?;
        let d = ((index * 8) as i32).to_le_bytes();
        self.emit(&[0x48, 0x8b, 0x87, d[0], d[1], d[2], d[3]])
    }
}

#[cfg(test)]
impl Assembler {
    /// One proof-bound fixed exclusive-array cell, RDI origin and RCX RHS.
    /// No arbitrary base register, displacement, or generic store permission.
    pub(in super::super) fn fixed_exclusive_array_store(
        &mut self,
        len: usize,
        index: usize,
    ) -> Result<(), AsmError> {
        self.frame.ok_or(AsmError::MissingFrame)?;
        if len == 0 || len > 64 || index >= len {
            return Err(AsmError::InvalidProjection {
                offset: index,
                words: 1,
                extent: len,
            });
        }
        let d = ((index * 8) as i32).to_le_bytes();
        self.emit(&[0x48, 0x89, 0x8f, d[0], d[1], d[2], d[3]])
    }
}

#[cfg(feature = "own-o0-dynamic-fixed-shared-model")]
impl Assembler {
    /// Exact dynamic shared fixed-array leaf: original RDI owner, RSI
    /// captured u64 index, fixed extent bound and canonical word load.
    /// No generic raw-address or index-register parameter.
    pub(in super::super) fn fixed_shared_array_dynamic_cell(
        &mut self,
        len: usize,
        trap: super::Label,
    ) -> Result<(), AsmError> {
        use super::{
            Condition,
            Register::{Rax, Rcx, Rsi},
        };
        self.frame.ok_or(AsmError::MissingFrame)?;
        if len == 0 || len > 256 {
            return Err(AsmError::InvalidProjection {
                offset: 0,
                words: 1,
                extent: len,
            });
        }
        self.mov_imm(Rax, len as u64)?;
        self.mov_reg(Rcx, Rsi)?;
        self.cmp(Rcx, Rax)?;
        self.jcc(Condition::AboveEq, trap)?;
        // MOV RAX,[RDI+RSI*8], independently checked against the exact owner.
        self.emit(&[0x48, 0x8b, 0x04, 0xf7])
    }
}
