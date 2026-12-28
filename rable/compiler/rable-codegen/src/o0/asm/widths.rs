//! Closed finite scalar-width instruction sequences. This layer encodes
//! machine operations on canonical 64-bit words. It neither admits MIR nor
//! establishes checked source arithmetic preconditions.

use super::{AsmError, Assembler};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum IntegerWidth {
    W8,
    W16,
    W32,
    W64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Signedness {
    Signed,
    Unsigned,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ShiftDirection {
    Left,
    Right,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DivisionResult {
    Quotient,
    Remainder,
}

// Canonicalize a finite-width result already in RAX, not a source cast
// or checked arithmetic result. This always reads the declared low bits.
// A 32-bit write to EAX zero-extends to the full 64-bit register.
fn finite_normalization(width: IntegerWidth, signed: Signedness) -> &'static [u8] {
    use IntegerWidth::{W8, W16, W32, W64};
    use Signedness::{Signed, Unsigned};
    match (width, signed) {
        (W8, Unsigned) => &[0x48, 0x0f, 0xb6, 0xc0], // movzx rax, al
        (W8, Signed) => &[0x48, 0x0f, 0xbe, 0xc0],   // movsx rax, al
        (W16, Unsigned) => &[0x48, 0x0f, 0xb7, 0xc0], // movzx rax, ax
        (W16, Signed) => &[0x48, 0x0f, 0xbf, 0xc0],  // movsx rax, ax
        (W32, Unsigned) => &[0x89, 0xc0],            // mov eax, eax
        (W32, Signed) => &[0x48, 0x63, 0xc0],        // movsxd rax, eax
        (W64, _) => &[],
    }
}

impl Assembler {
    /// Normalize a result only when the source operation deliberately has
    /// finite-bit-pattern semantics (e.g. a truncating left shift). Never
    /// use this to repair an unproved overflowing checked add, divide,
    /// remainder, conversion, or noncanonical ABI value.
    pub(in super::super) fn normalize_rax(
        &mut self,
        width: IntegerWidth,
        signed: Signedness,
    ) -> Result<(), AsmError> {
        self.emit(finite_normalization(width, signed))
    }

    /// The input is a canonical full word in RAX, with the original count
    /// in RCX. The exact source proof must establish 0 <= count < width:
    /// the machine's implicit count masking is not a source-language guard.
    /// Left shift truncates to the declared finite width. Right shift uses
    /// sign extension for signed values and zero extension for unsigned.
    pub(in super::super) fn shift_rax(
        &mut self,
        width: IntegerWidth,
        signed: Signedness,
        direction: ShiftDirection,
    ) -> Result<(), AsmError> {
        let opcode = match (direction, signed) {
            (ShiftDirection::Left, _) => 0xe0, // shl rax, cl
            (ShiftDirection::Right, Signedness::Unsigned) => 0xe8, // shr rax, cl
            (ShiftDirection::Right, Signedness::Signed) => 0xf8, // sar rax, cl
        };
        let suffix = if direction == ShiftDirection::Left {
            finite_normalization(width, signed)
        } else {
            // Canonical inputs already produce canonical right-shift results.
            &[]
        };
        let mut bytes = [0; 7]; // one shift plus at most four normalization bytes
        bytes[..3].copy_from_slice(&[0x48, 0xd3, opcode]);
        let used = 3 + suffix.len();
        bytes[3..used].copy_from_slice(suffix);
        self.emit(&bytes[..used])
    }

    /// Divide canonical full input words in RAX (dividend) and RCX (divisor).
    /// RDX is scratch and clobbered. Exact source proof must exclude divisor
    /// zero and signed MIN/-1 for the *declared* width, for both division
    /// and remainder. In particular narrow MIN/-1 can be representable by
    /// IDIV r64 but is not a valid checked narrow source operation.
    /// Successful checked results are already canonical; no truncation is
    /// performed as a substitute for representability.
    pub(in super::super) fn divide_rax(
        &mut self,
        signed: Signedness,
        result: DivisionResult,
    ) -> Result<(), AsmError> {
        let division: &[u8] = match signed {
            Signedness::Unsigned => &[0x48, 0x31, 0xd2, 0x48, 0xf7, 0xf1], // xor rdx,rdx; div rcx
            Signedness::Signed => &[0x48, 0x99, 0x48, 0xf7, 0xf9],         // cqo; idiv rcx
        };
        let mut bytes = [0; 9];
        bytes[..division.len()].copy_from_slice(division);
        let mut used = division.len();
        if result == DivisionResult::Remainder {
            // MOV RAX,RDX preserves the full signed or unsigned remainder.
            bytes[used..used + 3].copy_from_slice(&[0x48, 0x89, 0xd0]);
            used += 3;
        }
        self.emit(&bytes[..used])
    }
}

#[cfg(test)]
mod tests {
    // Exercise the same re-exported encoding API used by a future lowerer.
    use super::super::{
        AsmError, Assembler, Condition, DivisionResult, IntegerWidth, MAX_TEXT_BYTES, Register,
        ShiftDirection, Signedness,
    };
    use IntegerWidth::{W8, W16, W32, W64};
    use Signedness::{Signed, Unsigned};

    #[test]
    fn exact_all_eight_integer_word_normalizations() {
        for (width, signed, expected) in [
            (W8, Unsigned, &[0x48, 0x0f, 0xb6, 0xc0][..]),
            (W8, Signed, &[0x48, 0x0f, 0xbe, 0xc0][..]),
            (W16, Unsigned, &[0x48, 0x0f, 0xb7, 0xc0][..]),
            (W16, Signed, &[0x48, 0x0f, 0xbf, 0xc0][..]),
            (W32, Unsigned, &[0x89, 0xc0][..]),
            (W32, Signed, &[0x48, 0x63, 0xc0][..]),
            (W64, Signed, &[][..]),
            (W64, Unsigned, &[][..]),
        ] {
            let mut a = Assembler::new();
            a.normalize_rax(width, signed).unwrap();
            // The data-only assembler requires nonempty final text. Append
            // the same known terminator and inspect the normalization bytes.
            a.trap().unwrap();
            let text = a.finish().unwrap();
            assert_eq!(text, [expected, &[0x0f, 0x0b]].concat());
        }
    }

    #[test]
    fn signed_compare_cc_and_jcc_are_the_signed_flag_conditions() {
        for (condition, set, jump) in [
            (Condition::Less, 0x9c, 0x8c),
            (Condition::LessEq, 0x9e, 0x8e),
            (Condition::Greater, 0x9f, 0x8f),
            (Condition::GreaterEq, 0x9d, 0x8d),
        ] {
            let mut a = Assembler::new();
            let label = a.new_label().unwrap();
            a.cmp(Register::Rax, Register::Rcx).unwrap();
            a.setcc(Register::Rax, condition).unwrap();
            a.jcc(condition, label).unwrap();
            a.trap().unwrap();
            a.bind(label).unwrap();
            a.trap().unwrap();
            assert_eq!(
                a.finish().unwrap(),
                [
                    0x48, 0x39, 0xc8, 0x0f, set, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x0f, jump, 2, 0, 0,
                    0, 0x0f, 0x0b, 0x0f, 0x0b,
                ],
            );
        }
    }

    #[test]
    fn finite_left_shift_normalizes_and_right_shift_uses_the_declared_sign() {
        for (width, signed, left) in [
            (
                W8,
                Unsigned,
                &[0x48, 0xd3, 0xe0, 0x48, 0x0f, 0xb6, 0xc0][..],
            ),
            (W8, Signed, &[0x48, 0xd3, 0xe0, 0x48, 0x0f, 0xbe, 0xc0][..]),
            (
                W16,
                Unsigned,
                &[0x48, 0xd3, 0xe0, 0x48, 0x0f, 0xb7, 0xc0][..],
            ),
            (W16, Signed, &[0x48, 0xd3, 0xe0, 0x48, 0x0f, 0xbf, 0xc0][..]),
            (W32, Unsigned, &[0x48, 0xd3, 0xe0, 0x89, 0xc0][..]),
            (W32, Signed, &[0x48, 0xd3, 0xe0, 0x48, 0x63, 0xc0][..]),
            (W64, Unsigned, &[0x48, 0xd3, 0xe0][..]),
            (W64, Signed, &[0x48, 0xd3, 0xe0][..]),
        ] {
            let mut a = Assembler::new();
            a.shift_rax(width, signed, ShiftDirection::Left).unwrap();
            assert_eq!(a.finish().unwrap(), left);
            let mut a = Assembler::new();
            a.shift_rax(width, signed, ShiftDirection::Right).unwrap();
            let right = if signed == Signed { 0xf8 } else { 0xe8 };
            assert_eq!(a.finish().unwrap(), [0x48, 0xd3, right]);
        }
    }

    #[test]
    fn exact_full_word_division_and_remainder_without_narrow_truncation() {
        for (signed, result, expected) in [
            (
                Unsigned,
                DivisionResult::Quotient,
                &[0x48, 0x31, 0xd2, 0x48, 0xf7, 0xf1][..],
            ),
            (
                Unsigned,
                DivisionResult::Remainder,
                &[0x48, 0x31, 0xd2, 0x48, 0xf7, 0xf1, 0x48, 0x89, 0xd0][..],
            ),
            (
                Signed,
                DivisionResult::Quotient,
                &[0x48, 0x99, 0x48, 0xf7, 0xf9][..],
            ),
            (
                Signed,
                DivisionResult::Remainder,
                &[0x48, 0x99, 0x48, 0xf7, 0xf9, 0x48, 0x89, 0xd0][..],
            ),
        ] {
            let mut a = Assembler::new();
            a.divide_rax(signed, result).unwrap();
            assert_eq!(a.finish().unwrap(), expected);
        }
    }

    #[test]
    fn multibyte_sequences_fail_without_partially_emitting_at_the_text_limit() {
        let mut a = Assembler::new();
        // Internal test-only padding: no raw byte interface is exposed.
        a.emit(&vec![0; MAX_TEXT_BYTES - 2]).unwrap();
        let before = a.text.len();
        assert_eq!(
            a.shift_rax(W8, Signed, ShiftDirection::Left),
            Err(AsmError::TextTooLarge)
        );
        assert_eq!(
            a.divide_rax(Unsigned, DivisionResult::Remainder),
            Err(AsmError::TextTooLarge)
        );
        assert_eq!(a.normalize_rax(W16, Unsigned), Err(AsmError::TextTooLarge));
        assert_eq!(a.text.len(), before);
        a.normalize_rax(W64, Signed).unwrap();
        assert_eq!(a.text.len(), before);
    }
}
