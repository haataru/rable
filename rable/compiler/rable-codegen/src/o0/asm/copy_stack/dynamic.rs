//! Bounded finite-arm dynamic Copy selection. Every possible arm is a
//! checked constant FrameRegion; no pointer, indexed addressing mode,
//! machine address calculation, or unchecked default arm is emitted.

use super::super::{Condition, Label};
use super::{AsmError, Assembler, FrameRegion, Register, StackSlot};

use Register::{Rax, Rcx};
const MAX_ARRAY_WORDS: usize = 32;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum IndexSign {
    Signed,
    Unsigned,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct IndexedProjection {
    array: FrameRegion,
    length: usize,
    stride: usize,
    field_offset: usize,
    words: usize,
}

impl FrameRegion {
    /// Exact canonical full-word array extent and a static projection
    /// within each element. The caller separately binds nominal source
    /// identities and Bounds proof before using this machine geometry.
    pub(in super::super::super) fn indexed_projection(
        &self,
        length: usize,
        stride_words: usize,
        field_offset: usize,
        selected_words: usize,
    ) -> Result<IndexedProjection, AsmError> {
        if !(1..=MAX_ARRAY_WORDS).contains(&length)
            || stride_words == 0
            || self.word_count() > MAX_ARRAY_WORDS
            || length.checked_mul(stride_words) != Some(self.word_count())
            || field_offset > stride_words
            || selected_words > stride_words - field_offset
        {
            return Err(AsmError::InvalidIndexedProjection);
        }
        Ok(IndexedProjection {
            array: *self,
            length,
            stride: stride_words,
            field_offset,
            words: selected_words,
        })
    }
}

impl IndexedProjection {
    pub(in super::super::super) const fn length(&self) -> usize {
        self.length
    }

    pub(in super::super::super) const fn word_count(&self) -> usize {
        self.words
    }

    pub(in super::super::super) fn arm(&self, index: usize) -> Result<FrameRegion, AsmError> {
        if index >= self.length {
            return Err(AsmError::InvalidIndexedProjection);
        }
        let offset = index
            .checked_mul(self.stride)
            .and_then(|n| n.checked_add(self.field_offset))
            .ok_or(AsmError::InvalidIndexedProjection)?;
        self.array.subregion(offset, self.words)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct DispatchArm {
    pub(in super::super::super) index: usize,
    pub(in super::super::super) first_word: usize,
    pub(in super::super::super) word_count: usize,
    pub(in super::super::super) condition_start: usize,
    pub(in super::super::super) copy_start: usize,
    pub(in super::super::super) copy_end: usize,
    pub(in super::super::super) branch_end: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct DispatchSite {
    pub(in super::super::super) guard_start: usize,
    pub(in super::super::super) guard_end: usize,
    pub(in super::super::super) arms: Vec<DispatchArm>,
    pub(in super::super::super) end: usize,
}

impl Assembler {
    pub(in super::super::super) fn copy_indexed_to_stage(
        &mut self,
        dst: FrameRegion,
        projection: IndexedProjection,
        index: StackSlot,
        sign: IndexSign,
        trap: Label,
    ) -> Result<DispatchSite, AsmError> {
        self.dispatch_copy(dst, projection, index, sign, trap, true)
    }

    pub(in super::super::super) fn copy_stage_to_indexed(
        &mut self,
        projection: IndexedProjection,
        index: StackSlot,
        sign: IndexSign,
        src: FrameRegion,
        trap: Label,
    ) -> Result<DispatchSite, AsmError> {
        self.dispatch_copy(src, projection, index, sign, trap, false)
    }

    fn dispatch_copy(
        &mut self,
        stage: FrameRegion,
        projection: IndexedProjection,
        index: StackSlot,
        sign: IndexSign,
        trap: Label,
        read: bool,
    ) -> Result<DispatchSite, AsmError> {
        self.require_region_frame(stage.frame)?;
        self.require_region_frame(projection.array.frame)?;
        if stage.word_count() != projection.word_count() {
            return Err(AsmError::RegionLengthMismatch);
        }
        if !stage.disjoint(projection.array) {
            return Err(AsmError::OverlappingRegions);
        }
        if index.slots != stage.frame.slot_count() {
            return Err(AsmError::InvalidIndexSlot);
        }
        let displacement = index
            .displacement()
            .checked_neg()
            .ok_or(AsmError::InvalidIndexSlot)?;
        if displacement <= 0 || displacement % 8 != 0 {
            return Err(AsmError::InvalidIndexSlot);
        }
        let word = usize::try_from(displacement / 8 - 1).map_err(|_| AsmError::InvalidIndexSlot)?;
        if word >= stage.frame.slot_count() || stage.frame.slot(word)? != index {
            return Err(AsmError::InvalidIndexSlot);
        }
        let index_region = stage.frame.region(word, 1)?;
        if !index_region.disjoint(stage) || !index_region.disjoint(projection.array) {
            return Err(AsmError::IndexAliasesRegion);
        }
        if trap.0 >= self.labels.len() {
            return Err(AsmError::UnknownLabel(trap.0));
        }

        // All labels allocated below are fresh; the supplied trap is only
        // referenced, never rebound. A text/label budget failure must roll
        // back the entire complete machine emission, not leave half a guard.
        let checkpoint = (self.text.len(), self.labels.len(), self.fixups.len());
        let result = self.emit_dispatch_copy(stage, projection, index, sign, trap, read);
        if result.is_err() {
            self.text.truncate(checkpoint.0);
            self.labels.truncate(checkpoint.1);
            self.fixups.truncate(checkpoint.2);
        }
        result
    }

    fn emit_dispatch_copy(
        &mut self,
        stage: FrameRegion,
        projection: IndexedProjection,
        index: StackSlot,
        sign: IndexSign,
        trap: Label,
        read: bool,
    ) -> Result<DispatchSite, AsmError> {
        let guard_start = self.position();
        // Full i64/u64 word, no low-lane truncation, mask or pointer.
        // Signed negatives and every value >=length trap BEFORE an arm.
        self.load(Rcx, index)?;
        if sign == IndexSign::Signed {
            self.mov_imm(Rax, 0)?;
            self.cmp(Rcx, Rax)?;
            self.jcc(Condition::Less, trap)?;
        }
        self.mov_imm(Rax, projection.length() as u64)?;
        self.cmp(Rcx, Rax)?;
        self.jcc(Condition::AboveEq, trap)?;
        let guard_end = self.position();
        let done = self.new_label()?;
        let mut arms = Vec::new();
        for index in 0..projection.length() {
            let arm = projection.arm(index)?;
            let condition_start = self.position();
            let next = self.new_label()?;
            self.mov_imm(Rax, index as u64)?;
            self.cmp(Rcx, Rax)?;
            self.jcc(Condition::Ne, next)?;
            let copy_start = self.position();
            // The whole-lane copy only clobbers RAX, retaining the index in
            // RCX throughout selection. Empty arm copy performs no access.
            if read {
                self.copy_words(stage, arm)?;
            } else {
                self.copy_words(arm, stage)?;
            }
            let copy_end = self.position();
            self.jmp(done)?;
            let branch_end = self.position();
            self.bind(next)?;
            arms.push(DispatchArm {
                index,
                first_word: arm.first_word(),
                word_count: arm.word_count(),
                condition_start,
                copy_start,
                copy_end,
                branch_end,
            });
        }
        // Impossible after the full bound check, but no default arm.
        self.jmp(trap)?;
        self.bind(done)?;
        Ok(DispatchSite {
            guard_start,
            guard_end,
            arms,
            end: self.position(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::{
        AsmError, Assembler, DispatchArm, DispatchSite, FrameLayout, IndexSign, IndexedProjection,
        MAX_TEXT_BYTES,
    };

    #[test]
    fn exact_stride_projection_and_guard_before_finite_read_arms() {
        let frame = FrameLayout::new(6).unwrap();
        let array = frame.region(0, 4).unwrap();
        let projection: IndexedProjection = array.indexed_projection(2, 2, 1, 1).unwrap();
        assert_eq!(projection.arm(0).unwrap().first_word(), 1);
        assert_eq!(projection.arm(1).unwrap().first_word(), 3);
        assert!(projection.arm(2).is_err());
        let mut a = Assembler::new();
        a.prologue(frame).unwrap();
        let trap = a.new_label().unwrap();
        let site: DispatchSite = a
            .copy_indexed_to_stage(
                frame.region(4, 1).unwrap(),
                projection,
                frame.slot(5).unwrap(),
                IndexSign::Unsigned,
                trap,
            )
            .unwrap();
        a.epilogue().unwrap();
        a.bind(trap).unwrap();
        a.trap().unwrap();
        assert_eq!(
            site,
            DispatchSite {
                guard_start: 11,
                guard_end: 37,
                end: 118,
                arms: vec![
                    DispatchArm {
                        index: 0,
                        first_word: 1,
                        word_count: 1,
                        condition_start: 37,
                        copy_start: 56,
                        copy_end: 70,
                        branch_end: 75
                    },
                    DispatchArm {
                        index: 1,
                        first_word: 3,
                        word_count: 1,
                        condition_start: 75,
                        copy_start: 94,
                        copy_end: 108,
                        branch_end: 113
                    },
                ],
            }
        );
        let bytes = a.finish().unwrap();
        assert_eq!(
            &bytes[site.guard_start..site.guard_end],
            &[
                0x48, 0x8b, 0x8d, 0xd0, 0xff, 0xff, 0xff, 0x48, 0xb8, 2, 0, 0, 0, 0, 0, 0, 0, 0x48,
                0x39, 0xc1, 0x0f, 0x83, 0x56, 0, 0, 0,
            ]
        );
        assert_eq!(
            &bytes[37..75],
            &[
                0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0x48, 0x39, 0xc1, 0x0f, 0x85, 19, 0, 0, 0,
                0x48, 0x8b, 0x85, 0xf0, 0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0xd8, 0xff, 0xff, 0xff,
                0xe9, 43, 0, 0, 0,
            ]
        );
        assert_eq!(
            &bytes[75..113],
            &[
                0x48, 0xb8, 1, 0, 0, 0, 0, 0, 0, 0, 0x48, 0x39, 0xc1, 0x0f, 0x85, 19, 0, 0, 0,
                0x48, 0x8b, 0x85, 0xe0, 0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0xd8, 0xff, 0xff, 0xff,
                0xe9, 5, 0, 0, 0,
            ]
        );
        assert_eq!(
            &bytes[113..],
            [0xe9, 5, 0, 0, 0, 0x48, 0x89, 0xec, 0x5d, 0xc3, 0x0f, 0x0b]
        );
    }

    #[test]
    fn signed_full_word_guard_and_write_only_selected_constant_arm() {
        let frame = FrameLayout::new(6).unwrap();
        let projection = frame
            .region(0, 4)
            .unwrap()
            .indexed_projection(2, 2, 1, 1)
            .unwrap();
        let mut a = Assembler::new();
        a.prologue(frame).unwrap();
        let trap = a.new_label().unwrap();
        let site = a
            .copy_stage_to_indexed(
                projection,
                frame.slot(5).unwrap(),
                IndexSign::Signed,
                frame.region(4, 1).unwrap(),
                trap,
            )
            .unwrap();
        a.epilogue().unwrap();
        a.bind(trap).unwrap();
        let trap_offset = a.position();
        a.trap().unwrap();
        let bytes = a.finish().unwrap();
        let guard = &bytes[site.guard_start..site.guard_end];
        assert_eq!(
            &guard[..22],
            &[
                0x48, 0x8b, 0x8d, 0xd0, 0xff, 0xff, 0xff, 0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0x48,
                0x39, 0xc1, 0x0f, 0x8c,
            ]
        );
        let rel = i32::from_le_bytes(guard[22..26].try_into().unwrap());
        assert_eq!(
            (site.guard_start + 26) as i64 + i64::from(rel),
            trap_offset as i64
        );
        assert_eq!(
            &guard[26..41],
            &[
                0x48, 0xb8, 2, 0, 0, 0, 0, 0, 0, 0, 0x48, 0x39, 0xc1, 0x0f, 0x83,
            ]
        );
        let rel = i32::from_le_bytes(guard[41..45].try_into().unwrap());
        assert_eq!(
            (site.guard_start + 45) as i64 + i64::from(rel),
            trap_offset as i64
        );
        assert_eq!(
            &bytes[site.arms[0].copy_start..site.arms[0].copy_end],
            &[
                0x48, 0x8b, 0x85, 0xd8, 0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0xf0, 0xff, 0xff, 0xff
            ]
        );
        assert_eq!(
            &bytes[site.arms[1].copy_start..site.arms[1].copy_end],
            &[
                0x48, 0x8b, 0x85, 0xd8, 0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0xe0, 0xff, 0xff, 0xff
            ]
        );
    }

    #[test]
    fn invalid_projection_alias_label_and_capacity_fail_without_partial_emission() {
        let frame = FrameLayout::new(6).unwrap();
        let array = frame.region(0, 4).unwrap();
        for (len, stride, off, words) in [
            (0, 2, 0, 1),
            (3, 2, 0, 1),
            (2, 0, 0, 0),
            (2, 2, 2, 1),
            (2, 2, usize::MAX, 0),
            (usize::MAX, 2, 0, 1),
            (2, usize::MAX, 0, 1),
        ] {
            assert_eq!(
                array.indexed_projection(len, stride, off, words),
                Err(AsmError::InvalidIndexedProjection)
            );
        }
        let projection = array.indexed_projection(2, 2, 0, 1).unwrap();
        let stage = frame.region(4, 1).unwrap();
        let mut a = Assembler::new();
        a.prologue(frame).unwrap();
        let trap = a.new_label().unwrap();
        let before = (a.text.len(), a.labels.len(), a.fixups.len());
        assert_eq!(
            a.copy_indexed_to_stage(
                stage,
                projection,
                frame.slot(0).unwrap(),
                IndexSign::Unsigned,
                trap
            ),
            Err(AsmError::IndexAliasesRegion)
        );
        assert_eq!(
            a.copy_indexed_to_stage(
                stage,
                projection,
                frame.slot(4).unwrap(),
                IndexSign::Unsigned,
                trap
            ),
            Err(AsmError::IndexAliasesRegion)
        );
        assert_eq!(
            a.copy_indexed_to_stage(
                frame.region(3, 1).unwrap(),
                projection,
                frame.slot(5).unwrap(),
                IndexSign::Unsigned,
                trap
            ),
            Err(AsmError::OverlappingRegions)
        );
        assert_eq!(
            a.copy_indexed_to_stage(
                frame.region(4, 2).unwrap(),
                projection,
                frame.slot(5).unwrap(),
                IndexSign::Unsigned,
                trap
            ),
            Err(AsmError::RegionLengthMismatch)
        );
        assert_eq!(
            a.copy_indexed_to_stage(
                stage,
                projection,
                FrameLayout::new(7).unwrap().slot(5).unwrap(),
                IndexSign::Unsigned,
                trap
            ),
            Err(AsmError::InvalidIndexSlot)
        );
        assert_eq!(
            a.copy_indexed_to_stage(
                stage,
                projection,
                frame.slot(5).unwrap(),
                IndexSign::Unsigned,
                super::Label(99)
            ),
            Err(AsmError::UnknownLabel(99))
        );
        assert_eq!((a.text.len(), a.labels.len(), a.fixups.len()), before);
        // Fail after initial guard and at least one branch was emitted.
        a.emit(&vec![0; MAX_TEXT_BYTES - a.position() - 50])
            .unwrap();
        let checkpoint = (a.text.clone(), a.labels.clone(), a.fixups.len());
        assert_eq!(
            a.copy_indexed_to_stage(
                stage,
                projection,
                frame.slot(5).unwrap(),
                IndexSign::Unsigned,
                trap
            ),
            Err(AsmError::TextTooLarge)
        );
        assert_eq!((a.text, a.labels, a.fixups.len()), checkpoint);
    }

    #[test]
    fn zero_word_selected_projection_guards_but_never_copies_payload() {
        let frame = FrameLayout::new(5).unwrap();
        let projection = frame
            .region(0, 4)
            .unwrap()
            .indexed_projection(2, 2, 2, 0)
            .unwrap();
        let mut a = Assembler::new();
        a.prologue(frame).unwrap();
        let trap = a.new_label().unwrap();
        let site = a
            .copy_indexed_to_stage(
                frame.region(5, 0).unwrap(),
                projection,
                frame.slot(4).unwrap(),
                IndexSign::Unsigned,
                trap,
            )
            .unwrap();
        assert!(
            site.arms
                .iter()
                .all(|arm| arm.word_count == 0 && arm.copy_start == arm.copy_end)
        );
        a.epilogue().unwrap();
        a.bind(trap).unwrap();
        a.trap().unwrap();
        assert!(!a.finish().unwrap().is_empty());
    }
}
