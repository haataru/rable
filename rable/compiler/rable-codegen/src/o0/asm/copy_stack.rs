//! Fixed stack copy and raw-cell instruction sequences. Aggregate storage
//! follows the existing private whole-word ABI: one canonical full 8-byte
//! lane per leaf, in ascending slot order (descending RBP addresses).
//! This is not a packed struct ABI, an arbitrary pointer interface,
//! allocation, dynamic indexing, or an aggregate admission rule.

use super::{AsmError, Assembler, FrameLayout, Register, StackSlot};

#[path = "copy_stack/dynamic.rs"]
mod dynamic;
#[cfg(test)]
pub(in super::super) use dynamic::DispatchArm;
pub(in super::super) use dynamic::{DispatchSite, IndexSign, IndexedProjection};

/// A checked interval of whole logical frame slots. Empty regions are
/// allowed at a boundary and never authorize a word or byte access.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct FrameRegion {
    frame: FrameLayout,
    first: usize,
    words: usize,
}

impl FrameLayout {
    pub(in super::super) fn region(
        &self,
        first_word: usize,
        word_count: usize,
    ) -> Result<FrameRegion, AsmError> {
        if first_word > self.slot_count() || word_count > self.slot_count() - first_word {
            return Err(AsmError::InvalidRegion {
                first: first_word,
                words: word_count,
                slots: self.slot_count(),
            });
        }
        Ok(FrameRegion {
            frame: *self,
            first: first_word,
            words: word_count,
        })
    }
}

impl FrameRegion {
    pub(in super::super) const fn first_word(&self) -> usize {
        self.first
    }

    pub(in super::super) const fn word_count(&self) -> usize {
        self.words
    }

    pub(in super::super) fn subregion(
        &self,
        offset_words: usize,
        word_count: usize,
    ) -> Result<Self, AsmError> {
        if offset_words > self.words || word_count > self.words - offset_words {
            return Err(AsmError::InvalidProjection {
                offset: offset_words,
                words: word_count,
                extent: self.words,
            });
        }
        // Both components are bounded by the originating frame.
        self.frame.region(self.first + offset_words, word_count)
    }

    pub(in super::super) fn word(&self, index: usize) -> Result<StackSlot, AsmError> {
        let single = self.subregion(index, 1)?;
        self.frame.slot(single.first_word())
    }

    fn disjoint(self, other: Self) -> bool {
        self.words == 0
            || other.words == 0
            || self.first + self.words <= other.first
            || other.first + other.words <= self.first
    }

    /// Raw sublane storage is a separate machine primitive, not a way to
    /// replace canonical aggregate leaves with narrow or packed fields.
    /// One naturally aligned raw cell must remain entirely in a single
    /// existing frame lane. Byte offsets are little-endian within that lane.
    pub(in super::super) fn raw_cell(
        &self,
        word: usize,
        byte_offset: usize,
        width: CellWidth,
    ) -> Result<RawCell, AsmError> {
        let slot = self.word(word)?;
        let bytes = width.bytes();
        if byte_offset >= 8 || bytes > 8 - byte_offset || !byte_offset.is_multiple_of(bytes) {
            return Err(AsmError::InvalidRawCell {
                offset: byte_offset,
                bytes,
            });
        }
        let displacement = slot
            .displacement()
            .checked_add(
                i32::try_from(byte_offset).map_err(|_| AsmError::InvalidRawCell {
                    offset: byte_offset,
                    bytes,
                })?,
            )
            .ok_or(AsmError::InvalidRawCell {
                offset: byte_offset,
                bytes,
            })?;
        Ok(RawCell {
            frame: self.frame,
            displacement,
            width,
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CellWidth {
    #[cfg(any(test, feature = "own-o0-effects-experimental"))]
    B1,
    #[cfg(test)]
    B2,
    #[cfg(test)]
    B4,
    B8,
}

impl CellWidth {
    pub(in super::super) const fn bytes(self) -> usize {
        match self {
            #[cfg(any(test, feature = "own-o0-effects-experimental"))]
            Self::B1 => 1,
            #[cfg(test)]
            Self::B2 => 2,
            #[cfg(test)]
            Self::B4 => 4,
            Self::B8 => 8,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct RawCell {
    frame: FrameLayout,
    displacement: i32,
    width: CellWidth,
}

impl RawCell {
    pub(in super::super) const fn displacement(self) -> i32 {
        self.displacement
    }

    pub(in super::super) const fn width(self) -> CellWidth {
        self.width
    }
}

struct EncodedCell {
    bytes: [u8; 8],
    used: usize,
}

impl EncodedCell {
    fn as_slice(&self) -> &[u8] {
        &self.bytes[..self.used]
    }
}

// Encoding is closed to AL/AX/EAX/RAX and CL/CX/ECX/RCX. No raw address,
// arbitrary ModR/M selector, prefix, or register argument is exposed.
fn encode_cell(cell: RawCell, register: Register, load: bool) -> Result<EncodedCell, AsmError> {
    register.require_scratch()?;
    let modrm = 0x85 | (register.low() << 3);
    let mut bytes = [0; 8];
    let prefix: &[u8] = match (load, cell.width()) {
        #[cfg(any(test, feature = "own-o0-effects-experimental"))]
        (true, CellWidth::B1) => &[0x48, 0x0f, 0xb6, modrm],
        #[cfg(test)]
        (true, CellWidth::B2) => &[0x48, 0x0f, 0xb7, modrm],
        #[cfg(test)]
        (true, CellWidth::B4) => &[0x8b, modrm], // 32-bit write zero-extends
        (true, CellWidth::B8) => &[0x48, 0x8b, modrm],
        #[cfg(any(test, feature = "own-o0-effects-experimental"))]
        (false, CellWidth::B1) => &[0x88, modrm],
        #[cfg(test)]
        (false, CellWidth::B2) => &[0x66, 0x89, modrm],
        #[cfg(test)]
        (false, CellWidth::B4) => &[0x89, modrm],
        (false, CellWidth::B8) => &[0x48, 0x89, modrm],
    };
    bytes[..prefix.len()].copy_from_slice(prefix);
    let used = prefix.len() + 4;
    bytes[prefix.len()..used].copy_from_slice(&cell.displacement().to_le_bytes());
    Ok(EncodedCell { bytes, used })
}

impl Assembler {
    fn require_region_frame(&self, expected: FrameLayout) -> Result<(), AsmError> {
        if self.frame.ok_or(AsmError::MissingFrame)? != expected {
            return Err(AsmError::RegionFrameMismatch);
        }
        Ok(())
    }

    /// Unsigned raw cell load. Narrow reads zero-extend the exact bytes
    /// selected by the cell; this is not canonical signed scalar transport.
    #[cfg(any(test, feature = "own-o0-effects-experimental"))]
    pub(in super::super) fn load_raw_cell(
        &mut self,
        dst: Register,
        cell: RawCell,
    ) -> Result<(), AsmError> {
        self.require_region_frame(cell.frame)?;
        self.emit(encode_cell(cell, dst, true)?.as_slice())
    }

    /// Raw cell store writes exactly the selected low bytes. Do not use
    /// this to store a canonical aggregate leaf at narrow width.
    #[cfg(any(test, feature = "own-o0-effects-experimental"))]
    pub(in super::super) fn store_raw_cell(
        &mut self,
        cell: RawCell,
        src: Register,
    ) -> Result<(), AsmError> {
        self.require_region_frame(cell.frame)?;
        self.emit(encode_cell(cell, src, false)?.as_slice())
    }

    /// Fixed disjoint full-lane aggregate copy, logical lane order. Each
    /// 64-bit load/store preserves the entire canonical leaf representation.
    /// RAX is scratch, RCX and all other registers are preserved. No
    /// dynamic count, address, overlap handling or padding region is used.
    pub(in super::super) fn copy_words(
        &mut self,
        dst: FrameRegion,
        src: FrameRegion,
    ) -> Result<(), AsmError> {
        self.require_region_frame(dst.frame)?;
        self.require_region_frame(src.frame)?;
        if dst.word_count() != src.word_count() {
            return Err(AsmError::RegionLengthMismatch);
        }
        if !dst.disjoint(src) {
            return Err(AsmError::OverlappingRegions);
        }
        // Build the bounded complete sequence before attempting emission.
        // Failure at the text cap leaves the assembler unchanged.
        let mut bytes = Vec::with_capacity(dst.word_count() * 14);
        for lane in 0..dst.word_count() {
            let from = src.raw_cell(lane, 0, CellWidth::B8)?;
            let to = dst.raw_cell(lane, 0, CellWidth::B8)?;
            bytes.extend_from_slice(encode_cell(from, Register::Rax, true)?.as_slice());
            bytes.extend_from_slice(encode_cell(to, Register::Rax, false)?.as_slice());
        }
        self.emit(&bytes)
    }

    /// Zero exactly the fixed word interval, without touching neighbors,
    /// saved RBP, return address, or alignment padding. Empty is a no-op.
    /// RAX is scratch if any words are emitted.
    #[cfg(test)]
    pub(in super::super) fn zero_words(&mut self, dst: FrameRegion) -> Result<(), AsmError> {
        self.require_region_frame(dst.frame)?;
        if dst.word_count() == 0 {
            return Ok(());
        }
        let mut bytes = Vec::with_capacity(10 + dst.word_count() * 7);
        bytes.extend_from_slice(&[0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0]);
        for lane in 0..dst.word_count() {
            let cell = dst.raw_cell(lane, 0, CellWidth::B8)?;
            bytes.extend_from_slice(encode_cell(cell, Register::Rax, false)?.as_slice());
        }
        self.emit(&bytes)
    }
}

#[cfg(test)]
mod tests {
    // Exercise the same reexported types as a future aggregate lowerer.
    use super::super::{
        AsmError, Assembler, CellWidth, FrameLayout, FrameRegion, MAX_TEXT_BYTES, RawCell, Register,
    };
    use CellWidth::{B1, B2, B4, B8};
    use Register::{Rax, Rcx};

    #[test]
    fn exact_descending_word_projection_and_single_lane_cell_geometry() {
        let f = FrameLayout::new(8).unwrap();
        let whole: FrameRegion = f.region(1, 3).unwrap();
        assert_eq!((whole.first_word(), whole.word_count()), (1, 3));
        assert_eq!(whole.word(0).unwrap().displacement(), -16);
        assert_eq!(whole.word(1).unwrap().displacement(), -24);
        assert_eq!(whole.word(2).unwrap().displacement(), -32);
        let tail = whole.subregion(1, 2).unwrap();
        assert_eq!((tail.first_word(), tail.word_count()), (2, 2));
        let cell: RawCell = tail.raw_cell(0, 2, B2).unwrap();
        assert_eq!(cell.width(), B2);
        assert_eq!(cell.displacement(), -22);
        assert_eq!(whole.raw_cell(2, 7, B1).unwrap().displacement(), -25);

        assert!(matches!(
            f.region(usize::MAX, 1),
            Err(AsmError::InvalidRegion { .. })
        ));
        assert!(matches!(
            f.region(7, 2),
            Err(AsmError::InvalidRegion { .. })
        ));
        assert!(matches!(
            f.region(1, usize::MAX),
            Err(AsmError::InvalidRegion { .. })
        ));
        assert!(matches!(
            whole.subregion(usize::MAX, 1),
            Err(AsmError::InvalidProjection { .. })
        ));
        assert!(matches!(
            whole.subregion(2, 2),
            Err(AsmError::InvalidProjection { .. })
        ));
        assert!(matches!(
            whole.word(3),
            Err(AsmError::InvalidProjection { .. })
        ));
        assert!(matches!(
            whole.raw_cell(0, 7, B2),
            Err(AsmError::InvalidRawCell { .. })
        ));
        assert!(matches!(
            whole.raw_cell(0, 1, B2),
            Err(AsmError::InvalidRawCell { .. })
        ));
        assert!(matches!(
            whole.raw_cell(0, 6, B4),
            Err(AsmError::InvalidRawCell { .. })
        ));
        assert!(matches!(
            whole.raw_cell(0, usize::MAX, B1),
            Err(AsmError::InvalidRawCell { .. })
        ));
        assert!(matches!(
            whole.raw_cell(0, 1, B8),
            Err(AsmError::InvalidRawCell { .. })
        ));
        let empty = f.region(8, 0).unwrap();
        assert_eq!(empty.word_count(), 0);
        assert!(matches!(
            empty.word(0),
            Err(AsmError::InvalidProjection { .. })
        ));
    }

    #[test]
    fn exact_raw_cell_encodings_and_no_cross_lane_widening() {
        let f = FrameLayout::new(4).unwrap();
        let lane = f.region(1, 1).unwrap();
        let mut a = Assembler::new();
        a.prologue(f).unwrap();
        for (offset, width) in [(7, B1), (6, B2), (4, B4), (0, B8)] {
            let cell = lane.raw_cell(0, offset, width).unwrap();
            a.load_raw_cell(Rax, cell).unwrap();
            a.store_raw_cell(cell, Rcx).unwrap();
        }
        let before = a.position();
        assert_eq!(
            a.load_raw_cell(Register::R8, lane.raw_cell(0, 0, B8).unwrap()),
            Err(AsmError::UnsupportedScratchRegister(Register::R8))
        );
        assert_eq!(a.position(), before);
        a.epilogue().unwrap();
        assert_eq!(
            a.finish().unwrap(),
            [
                0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0x20, 0, 0, 0, 0x48, 0x0f, 0xb6, 0x85,
                0xf7, 0xff, 0xff, 0xff, 0x88, 0x8d, 0xf7, 0xff, 0xff, 0xff, 0x48, 0x0f, 0xb7, 0x85,
                0xf6, 0xff, 0xff, 0xff, 0x66, 0x89, 0x8d, 0xf6, 0xff, 0xff, 0xff, 0x8b, 0x85, 0xf4,
                0xff, 0xff, 0xff, 0x89, 0x8d, 0xf4, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0xf0, 0xff,
                0xff, 0xff, 0x48, 0x89, 0x8d, 0xf0, 0xff, 0xff, 0xff, 0x48, 0x89, 0xec, 0x5d, 0xc3,
            ]
        );
    }

    #[test]
    fn exact_fixed_disjoint_word_copy_and_zero_without_neighbor_writes() {
        let f = FrameLayout::new(6).unwrap();
        let source = f.region(0, 2).unwrap();
        let destination = f.region(2, 2).unwrap();
        let mut a = Assembler::new();
        a.prologue(f).unwrap();
        a.copy_words(destination, source).unwrap();
        a.zero_words(destination.subregion(1, 1).unwrap()).unwrap();
        let before = a.position();
        a.copy_words(f.region(6, 0).unwrap(), f.region(0, 0).unwrap())
            .unwrap();
        a.zero_words(f.region(6, 0).unwrap()).unwrap();
        assert_eq!(a.position(), before);
        a.epilogue().unwrap();
        assert_eq!(
            a.finish().unwrap(),
            [
                0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec, 0x30, 0, 0, 0, 0x48, 0x8b, 0x85, 0xf8,
                0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0xe8, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x85, 0xf0,
                0xff, 0xff, 0xff, 0x48, 0x89, 0x85, 0xe0, 0xff, 0xff, 0xff, 0x48, 0xb8, 0, 0, 0, 0,
                0, 0, 0, 0, 0x48, 0x89, 0x85, 0xe0, 0xff, 0xff, 0xff, 0x48, 0x89, 0xec, 0x5d, 0xc3,
            ]
        );
    }

    #[test]
    fn rejects_overlap_length_layout_and_text_limit_without_partial_emission() {
        let f = FrameLayout::new(6).unwrap();
        let source = f.region(0, 2).unwrap();
        let destination = f.region(2, 2).unwrap();
        let other = FrameLayout::new(7).unwrap().region(0, 2).unwrap();
        let mut a = Assembler::new();
        assert_eq!(
            a.copy_words(destination, source),
            Err(AsmError::MissingFrame)
        );
        assert_eq!(a.zero_words(destination), Err(AsmError::MissingFrame));
        a.prologue(f).unwrap();
        let before = a.position();
        assert_eq!(
            a.copy_words(f.region(1, 2).unwrap(), source),
            Err(AsmError::OverlappingRegions)
        );
        assert_eq!(
            a.copy_words(source, source),
            Err(AsmError::OverlappingRegions)
        );
        assert_eq!(
            a.copy_words(f.region(2, 1).unwrap(), source),
            Err(AsmError::RegionLengthMismatch)
        );
        assert_eq!(
            a.copy_words(other, source),
            Err(AsmError::RegionFrameMismatch)
        );
        assert_eq!(a.zero_words(other), Err(AsmError::RegionFrameMismatch));
        assert_eq!(
            a.load_raw_cell(Rax, other.raw_cell(0, 0, B8).unwrap()),
            Err(AsmError::RegionFrameMismatch)
        );
        assert_eq!(
            a.store_raw_cell(other.raw_cell(0, 0, B8).unwrap(), Rcx),
            Err(AsmError::RegionFrameMismatch)
        );
        assert_eq!(a.position(), before);

        // The private test-only capacity fill is not an output interface.
        a.emit(&vec![0; MAX_TEXT_BYTES - a.position() - 1]).unwrap();
        let before = a.position();
        assert_eq!(
            a.copy_words(destination, source),
            Err(AsmError::TextTooLarge)
        );
        assert_eq!(a.zero_words(destination), Err(AsmError::TextTooLarge));
        assert_eq!(
            a.load_raw_cell(Rax, source.raw_cell(0, 0, B1).unwrap()),
            Err(AsmError::TextTooLarge)
        );
        assert_eq!(a.position(), before);
        a.zero_words(f.region(6, 0).unwrap()).unwrap();
        assert_eq!(a.position(), before);
    }
}
