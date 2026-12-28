//! Dedicated repeated StreamReport caller frame operations. The exact
//! unchanged observer distinguishes the outgoing area and requires an
//! explicit stack deallocation before the ordinary epilogue.
use super::super::stream_report_abi::{Frame, Region};
use super::{AsmError, Assembler, Register};
type R<T> = Result<T, String>;
fn err(why: &str) -> String {
    format!("private repeated frame: {why}")
}
fn asm<T>(r: Result<T, AsmError>) -> R<T> {
    r.map_err(|why| format!("{why:?}"))
}
impl Assembler {
    fn check_repeated_frame(&self, frame: &Frame) -> R<()> {
        if self.frame != Some(frame.layout)
            || frame.layout.frame_bytes() as usize
                != frame.outgoing.end() + frame.frame_size as usize
            || frame.slot_offset != 0
            || frame.committed.start != frame.outgoing.end()
            || frame.committed.end() != frame.proposal.start
            || frame.proposal.end() - frame.committed.start != frame.slot_size as usize
        {
            return Err(err("actual repeated caller frame differs"));
        }
        Ok(())
    }
    pub(in super::super) fn repeated_hidden_address(
        &mut self,
        frame: &Frame,
        region: Region,
    ) -> R<()> {
        self.check_repeated_frame(frame)?;
        if region != frame.committed && region != frame.proposal {
            return Err(err("not an original hidden result slot"));
        }
        let disp = region.start as i32 - frame.layout.frame_bytes() as i32;
        let mut bytes = [0x48, 0x8d, 0x85, 0, 0, 0, 0]; // LEA RAX,[RBP+disp32]
        bytes[3..].copy_from_slice(&disp.to_le_bytes());
        asm(self.emit(&bytes))
    }
    pub(in super::super) fn repeated_outgoing(
        &mut self,
        frame: &Frame,
        offset: usize,
        reg: Register,
    ) -> R<()> {
        self.check_repeated_frame(frame)?;
        if offset
            .checked_add(8)
            .is_none_or(|end| end > frame.outgoing.end())
        {
            return Err(err("word outside repeated outgoing bank"));
        }
        asm(self.store(frame.slot(offset)?, reg))
    }
    pub(in super::super) fn repeated_epilogue(&mut self, frame: &Frame) -> R<()> {
        self.check_repeated_frame(frame)?;
        let mut bytes = [0x48, 0x81, 0xc4, 0, 0, 0, 0]; // ADD RSP,exact combined allocation
        bytes[3..].copy_from_slice(&frame.layout.frame_bytes().to_le_bytes());
        asm(self.emit(&bytes))?;
        asm(self.epilogue())
    }
}
