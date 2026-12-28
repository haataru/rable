//! Bounded private aggregate-result transport. Only sealed call ABI frame
//! slots, never an arbitrary source pointer or addressable source integer.
use super::{Assembler, Register, StackSlot};
use crate::o0::copy_call_abi::{CopyCallFrame, HiddenResult, ReturnKind};
use std::collections::BTreeSet;
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private O0 hidden result transport: {s}")
}
fn asm<T>(r: Result<T, super::AsmError>) -> R<T> {
    r.map_err(|why| err(&why.to_string()))
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct AddressCapture {
    pub(in super::super) lea: usize,
    pub(in super::super) store: usize,
    pub(in super::super) end: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct StoreCapture {
    pub(in super::super) lane: usize,
    pub(in super::super) start: usize,
    pub(in super::super) store: usize,
    pub(in super::super) end: usize,
}
impl Assembler {
    fn require_copy_frame(&self, frame: &CopyCallFrame<'_>) -> R<()> {
        if self.frame != Some(frame.layout()) {
            return Err(err("active frame differs from original Copy ABI"));
        }
        Ok(())
    }
    /// Address only the particular original call-site buffer. Lane zero is
    /// the deepest physical frame slot; logical result lanes ascend from it.
    pub(in super::super) fn stage_hidden_address(
        &mut self,
        frame: &CopyCallFrame<'_>,
        hidden: &HiddenResult<'_>,
    ) -> R<AddressCapture> {
        self.require_copy_frame(frame)?;
        let count = hidden.shape.word_count();
        if count > 32
            || hidden.buffer.len() != count
            || hidden.destination.len() != count
            || hidden.capture.len() != count
            || hidden.pointer_stage != frame.staging(0)?
        {
            return Err(err("original hidden buffer/staging extent differs"));
        }
        let mut occupied = BTreeSet::new();
        let mut admit = |slot: StackSlot| -> R<()> {
            asm(self.frame_disp(slot))?;
            if !occupied.insert(slot.displacement()) {
                return Err(err("hidden local role overlap"));
            }
            Ok(())
        };
        admit(hidden.pointer_stage)?;
        if count == 0 {
            admit(hidden.base)?;
        } else if hidden.buffer.first() != Some(&hidden.base) {
            return Err(err("hidden base not original first ascending lane"));
        }
        for (i, &slot) in hidden.buffer.iter().enumerate() {
            if slot.displacement() != hidden.base.displacement() + 8 * i as i32 {
                return Err(err("hidden lanes not exact ascending slots"));
            }
            admit(slot)?;
        }
        for &slot in &hidden.destination {
            admit(slot)?;
        }
        let disp = asm(self.frame_disp(hidden.base))?;
        let lea = self.position();
        let mut bytes = [0x48, 0x8d, 0x85, 0, 0, 0, 0];
        bytes[3..].copy_from_slice(&disp);
        asm(self.emit(&bytes))?;
        let store = self.position();
        asm(self.store(hidden.pointer_stage, Register::Rax))?;
        Ok(AddressCapture {
            lea,
            store,
            end: self.position(),
        })
    }
    pub(in super::super) fn spill_hidden_ingress(&mut self, frame: &CopyCallFrame<'_>) -> R<usize> {
        self.require_copy_frame(frame)?;
        if !matches!(frame.result_kind(), ReturnKind::Hidden(_)) {
            return Err(err("scalar function has no hidden ingress"));
        }
        let slot = frame.returned_pointer()?;
        let at = self.position();
        asm(self.store(slot, Register::Rdi))?;
        Ok(at)
    }
    /// The caller-owned pointer was saved in a private slot, and only the
    /// exact declared return lane can be written. Source code cannot name
    /// this pointer or manufacture a new offset. Empty result emits no store.
    pub(in super::super) fn write_hidden_result_lane(
        &mut self,
        frame: &CopyCallFrame<'_>,
        lane: usize,
    ) -> R<StoreCapture> {
        self.require_copy_frame(frame)?;
        let ReturnKind::Hidden(shape) = frame.result_kind() else {
            return Err(err("scalar function has no hidden result"));
        };
        if lane >= shape.word_count() || lane >= 32 {
            return Err(err("hidden result lane outside original nominal extent"));
        }
        let pointer = frame.returned_pointer()?;
        let capture = frame.result_capture(lane)?;
        if pointer == capture {
            return Err(err("hidden pointer and result capture overlap"));
        }
        asm(self.frame_disp(pointer))?;
        asm(self.frame_disp(capture))?;
        let start = self.position();
        asm(self.load(Register::Rdx, pointer))?;
        asm(self.load(Register::Rax, capture))?;
        let store = self.position();
        let mut bytes = [0x48, 0x89, 0x82, 0, 0, 0, 0];
        bytes[3..].copy_from_slice(&((lane * 8) as i32).to_le_bytes());
        asm(self.emit(&bytes))?;
        Ok(StoreCapture {
            lane,
            start,
            store,
            end: self.position(),
        })
    }
}
