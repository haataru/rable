//! Dedicated bound FileFold caller stack geometry. General FrameLayout::new
//! still admits at most 256 scalar slots. This adapter consumes only the
//! original sealed fold ABI, with exact owned hidden-result regions.
use super::super::file_fold_abi::{FoldAbi, FoldFrame, Region};
use super::{AsmError, Assembler, Condition, FrameLayout, Register, StackSlot};
type R<T> = Result<T, String>;
fn err(why: &str) -> String {
    format!("private fold frame: {why}")
}
fn asm<T>(r: Result<T, AsmError>) -> R<T> {
    r.map_err(|why| format!("{why:?}"))
}
pub(in super::super) struct FoldSlots<'a> {
    source: &'a FoldFrame,
    layout: FrameLayout,
}
impl<'a> FoldSlots<'a> {
    pub(in super::super) fn new(abi: &'a FoldAbi<'_>) -> R<Self> {
        let f = &abi.frame;
        if f.frame_bytes == 0
            || f.frame_bytes > 8192
            || !f.frame_bytes.is_multiple_of(16)
            || f.snapshot.active > 4096
            || f.slot_offset != f.outgoing.storage
            || f.snapshot.offset != f.slot_offset
            || f.snapshot.storage != f.snapshot.active.div_ceil(8) * 8
            || f.committed.offset != f.snapshot.offset + f.snapshot.storage
            || f.proposal.offset != f.committed.offset + f.committed.storage
            || f.committed.storage != f.proposal.storage
            || f.committed.storage != 8 * abi.state.len() as u32
            || f.roles.offset != f.slot_offset + f.slot_bytes
            || f.stages.offset != f.roles.offset + f.roles.storage
            || f.chunk.offset != f.stages.offset + f.stages.storage
            || f.chunk.offset + 24 + 64 > f.frame_bytes
        {
            return Err(err("sealed contiguous dedicated geometry differs"));
        }
        let last = f.proposal.offset + f.proposal.storage;
        if match f.report {
            Some(r) => {
                r.offset != last
                    || r.active != 24
                    || r.storage != 24
                    || r.offset + 24 != f.roles.offset
            }
            None => last != f.roles.offset,
        } {
            return Err(err("exact report region differs"));
        }
        let layout = FrameLayout {
            slots: (f.frame_bytes / 8) as usize,
            bytes: f.frame_bytes,
        };
        Ok(Self { source: f, layout })
    }
    pub(in super::super) fn layout(&self) -> FrameLayout {
        self.layout
    }
    pub(in super::super) fn slot(&self, offset: u32) -> R<StackSlot> {
        if !offset.is_multiple_of(8)
            || offset
                .checked_add(8)
                .is_none_or(|end| end > self.source.frame_bytes)
        {
            return Err(err("word outside exact frame"));
        }
        asm(self
            .layout
            .slot(((self.source.frame_bytes - offset) / 8 - 1) as usize))
    }
    pub(in super::super) fn scratch(&self, n: usize) -> R<StackSlot> {
        if n >= 8 {
            return Err(err("scratch outside eight fixed words"));
        }
        self.slot(self.source.chunk.offset + self.source.chunk.storage + 8 * n as u32)
    }
    fn check(&self, a: &Assembler) -> R<()> {
        if a.frame != Some(self.layout) {
            return Err(err("assembler frame mismatch"));
        }
        Ok(())
    }
    /// RAX receives only an owned compiler-private hidden result address.
    /// No source-level pointer or arbitrary region is accepted.
    pub(in super::super) fn hidden_address(&self, a: &mut Assembler, region: Region) -> R<()> {
        self.check(a)?;
        if region != self.source.committed
            && region != self.source.proposal
            && self.source.report != Some(region)
        {
            return Err(err("not a hidden result region"));
        }
        let disp = self.source.rbp_disp(region.offset)?;
        let mut bytes = [0x48, 0x8d, 0x85, 0, 0, 0, 0];
        bytes[3..].copy_from_slice(&disp.to_le_bytes());
        asm(a.emit(&bytes))
    }
    /// RCX is actual selected byte index; emit independent region ceiling
    /// guard before any indexed memory access. The caller additionally
    /// establishes exact initialized extent and stores/loads at it.
    fn guard_index(&self, a: &mut Assembler, cap: u32) -> R<()> {
        self.check(a)?;
        if cap == 0 || cap > 4096 {
            return Err(err("dynamic byte region outside admitted bound"));
        }
        let mut cmp = [0x48, 0x81, 0xf9, 0, 0, 0, 0];
        cmp[3..].copy_from_slice(&cap.to_le_bytes());
        asm(a.emit(&cmp))?;
        let valid = asm(a.new_label())?;
        asm(a.jcc(Condition::Below, valid))?;
        asm(a.trap())?;
        asm(a.bind(valid))
    }
    pub(in super::super) fn snapshot_store(&self, a: &mut Assembler) -> R<()> {
        self.guard_index(a, self.source.snapshot.active)?;
        let disp = self.source.rbp_disp(self.source.snapshot.offset)?;
        let mut bytes = [0x88, 0x84, 0x0d, 0, 0, 0, 0]; // AL -> [rbp+rcx+disp32]
        bytes[3..].copy_from_slice(&disp.to_le_bytes());
        asm(a.emit(&bytes))
    }
    pub(in super::super) fn snapshot_load(&self, a: &mut Assembler) -> R<()> {
        self.load_region(a, self.source.snapshot, self.source.snapshot.active)
    }
    pub(in super::super) fn report_load(&self, a: &mut Assembler) -> R<()> {
        let r = self
            .source
            .report
            .ok_or_else(|| err("report region absent"))?;
        self.load_region(a, r, 16)
    }
    fn load_region(&self, a: &mut Assembler, region: Region, cap: u32) -> R<()> {
        self.guard_index(a, cap)?;
        let disp = self.source.rbp_disp(region.offset)?;
        let mut bytes = [0x48, 0x0f, 0xb6, 0x84, 0x0d, 0, 0, 0, 0]; // movzx rax,[rbp+rcx+disp32]
        bytes[5..].copy_from_slice(&disp.to_le_bytes());
        asm(a.emit(&bytes))
    }
    /// Outgoing stack slot stays in the already-reserved ascending
    /// caller RSP area. No push/pop, dynamic stack or raw pointer.
    pub(in super::super) fn outgoing(
        &self,
        a: &mut Assembler,
        offset: u32,
        reg: Register,
    ) -> R<()> {
        self.check(a)?;
        if offset
            .checked_add(8)
            .is_none_or(|end| end > self.source.outgoing.active)
        {
            return Err(err("outgoing stack word outside reservation"));
        }
        asm(a.store(self.slot(offset)?, reg))
    }
}
