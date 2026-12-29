//! Source-only mathematical plan for extending O0's scalar word transport.
//! This is an oracle/representation helper, not an instruction emitter and
//! is deliberately not wired into the first u64/bool ABI or public route.
//! Canonical input validation is distinct from deliberate finite-word
//! truncation: validating an ABI argument must never repair its high bits.
#[cfg(any(test, feature = "own-o0-line-model"))]
use rable_mir::BinOp;
use rable_mir::Ty;
#[cfg(test)]
use rable_mir::UnOp;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Width {
    W8,
    W16,
    W32,
    W64,
}
impl Width {
    pub(super) const fn bits(self) -> u32 {
        match self {
            Self::W8 => 8,
            Self::W16 => 16,
            Self::W32 => 32,
            Self::W64 => 64,
        }
    }

    pub(super) const fn mask(self) -> u64 {
        match self {
            Self::W64 => u64::MAX,
            _ => (1u64 << self.bits()) - 1,
        }
    }

    const fn sign(self) -> u64 {
        1u64 << (self.bits() - 1)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Signedness {
    Signed,
    Unsigned,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum WordKind {
    Bool,
    Integer { width: Width, sign: Signedness },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum MathValue {
    Bool(bool),
    Integer(i128),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum WordError {
    UnsupportedType,
    TypeMismatch,
    Noncanonical,
    OutOfRange,
    #[cfg(test)]
    Undefined,
    #[cfg(any(test, feature = "own-o0-line-model"))]
    UnsupportedOperation,
}
type Result<T> = std::result::Result<T, WordError>;

impl WordKind {
    pub(super) fn from_ty(ty: &Ty) -> Result<Self> {
        use Signedness::{Signed as S, Unsigned as U};
        use Width::*;
        let (width, sign) = match ty {
            Ty::Bool => return Ok(Self::Bool),
            Ty::I8 => (W8, S),
            Ty::I16 => (W16, S),
            Ty::I32 => (W32, S),
            Ty::I64 => (W64, S),
            Ty::U8 => (W8, U),
            Ty::U16 => (W16, U),
            Ty::U32 => (W32, U),
            Ty::U64 => (W64, U),
            _ => return Err(WordError::UnsupportedType),
        };
        Ok(Self::Integer { width, sign })
    }

    pub(super) fn bounds(self) -> Result<(i128, i128)> {
        let Self::Integer { width, sign } = self else {
            return Err(WordError::TypeMismatch);
        };
        let bits = width.bits();
        Ok(match sign {
            Signedness::Unsigned => (0, (1i128 << bits) - 1),
            Signedness::Signed => (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1),
        })
    }

    /// The bit-pattern of a finite integer word, with ordinary ABI sign
    /// extension to a full machine lane. This intentionally truncates the
    /// high bits. It is only a result operation for source-defined finite
    /// word operations, never an input check or checked arithmetic/cast.
    pub(super) fn normalize_finite(self, raw: u64) -> Result<u64> {
        let Self::Integer { width, sign } = self else {
            return Err(WordError::TypeMismatch);
        };
        let low = raw & width.mask();
        Ok(if sign == Signedness::Signed && low & width.sign() != 0 {
            low | !width.mask()
        } else {
            low
        })
    }

    /// ABI validation does not normalize or silently widen a partial argument.
    pub(super) fn canonical(self, raw: u64) -> bool {
        match self {
            Self::Bool => raw <= 1,
            Self::Integer { .. } => self.normalize_finite(raw) == Ok(raw),
        }
    }

    /// Encode exact mathematical values only. Checked arithmetic or a
    /// checked cast must reject nonrepresentable values before this step.
    pub(super) fn encode(self, value: MathValue) -> Result<u64> {
        match (self, value) {
            (Self::Bool, MathValue::Bool(b)) => Ok(u64::from(b)),
            (Self::Integer { sign, .. }, MathValue::Integer(n)) => {
                let (min, max) = self.bounds()?;
                if !(min..=max).contains(&n) {
                    return Err(WordError::OutOfRange);
                }
                let raw = match sign {
                    Signedness::Signed => {
                        i64::try_from(n).map_err(|_| WordError::OutOfRange)? as u64
                    }
                    Signedness::Unsigned => u64::try_from(n).map_err(|_| WordError::OutOfRange)?,
                };
                if !self.canonical(raw) {
                    return Err(WordError::Noncanonical);
                }
                Ok(raw)
            }
            _ => Err(WordError::TypeMismatch),
        }
    }

    #[cfg(any(test, feature = "own-o0-line-model"))]
    pub(super) fn decode(self, raw: u64) -> Result<MathValue> {
        if !self.canonical(raw) {
            return Err(WordError::Noncanonical);
        }
        Ok(match self {
            Self::Bool => MathValue::Bool(raw != 0),
            Self::Integer {
                sign: Signedness::Signed,
                ..
            } => MathValue::Integer(i128::from(raw as i64)),
            Self::Integer {
                sign: Signedness::Unsigned,
                ..
            } => MathValue::Integer(i128::from(raw)),
        })
    }

    #[cfg(any(test, feature = "own-o0-line-report-model"))]
    fn integer(self, raw: u64) -> Result<i128> {
        match self.decode(raw)? {
            MathValue::Integer(n) => Ok(n),
            MathValue::Bool(_) => Err(WordError::TypeMismatch),
        }
    }

    /// Exact checked integer cast, not a C-style bit reinterpretation.
    /// Every successful cast happens to preserve the same canonical u64
    /// transport word; no mask can turn a failed checked cast into success.
    #[cfg(any(test, feature = "own-o0-line-report-model"))]
    pub(super) fn checked_cast(self, raw: u64, to: WordKind) -> Result<u64> {
        let n = self.integer(raw)?;
        to.encode(MathValue::Integer(n))
    }

    #[cfg(test)]
    pub(super) fn arithmetic(self, op: BinOp, left: u64, right: u64) -> Result<u64> {
        let (l, r) = (self.integer(left)?, self.integer(right)?);
        if matches!(op, BinOp::Div | BinOp::Rem) {
            if r == 0 {
                return Err(WordError::Undefined);
            }
            // Rable declares signed minimum / -1 and its remainder
            // undefined, for *every* signed width, not just machine i64.
            if let Self::Integer {
                sign: Signedness::Signed,
                ..
            } = self
                && l == self.bounds()?.0
                && r == -1
            {
                return Err(WordError::Undefined);
            }
        }
        // i128 overflow is itself sufficient evidence of a result outside
        // every supported 64-bit lane; never substitute a wrapping value.
        let n = match op {
            BinOp::Add => l.checked_add(r),
            BinOp::Sub => l.checked_sub(r),
            BinOp::Mul => l.checked_mul(r),
            BinOp::Div => l.checked_div(r),
            BinOp::Rem => l.checked_rem(r),
            _ => return Err(WordError::UnsupportedOperation),
        }
        .ok_or(WordError::OutOfRange)?;
        self.encode(MathValue::Integer(n))
    }

    #[cfg(test)]
    pub(super) fn unary(self, op: UnOp, raw: u64) -> Result<u64> {
        match (op, self) {
            (UnOp::Not, Self::Bool) => {
                let MathValue::Bool(b) = self.decode(raw)? else {
                    return Err(WordError::TypeMismatch);
                };
                self.encode(MathValue::Bool(!b))
            }
            (
                UnOp::Neg,
                Self::Integer {
                    sign: Signedness::Signed,
                    ..
                },
            ) => {
                let n = self
                    .integer(raw)?
                    .checked_neg()
                    .ok_or(WordError::OutOfRange)?;
                self.encode(MathValue::Integer(n))
            }
            (UnOp::BitNot, Self::Integer { .. }) => {
                self.integer(raw)?;
                self.normalize_finite(!raw)
            }
            _ => Err(WordError::UnsupportedOperation),
        }
    }

    /// Declared-width finite bitwise semantics, including truncating SHL.
    /// Right shift is arithmetic on signed words and logical on unsigned.
    /// The source shift count is a separate u64 scalar; even the hardware's
    /// masked shift semantics must not allow counts >= declared width.
    #[cfg(test)]
    pub(super) fn finite_binary(self, op: BinOp, left: u64, right: u64) -> Result<u64> {
        let Self::Integer { width, sign } = self else {
            return Err(WordError::TypeMismatch);
        };
        let l = self.integer(left)?;
        let raw = match op {
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                self.integer(right)?;
                match op {
                    BinOp::BitAnd => left & right,
                    BinOp::BitOr => left | right,
                    BinOp::BitXor => left ^ right,
                    _ => unreachable!(),
                }
            }
            BinOp::Shl | BinOp::Shr => {
                let count = u32::try_from(right).map_err(|_| WordError::Undefined)?;
                if count >= width.bits() {
                    return Err(WordError::Undefined);
                }
                match (op, sign) {
                    (BinOp::Shl, _) => left << count,
                    (BinOp::Shr, Signedness::Signed) => (l >> count) as u64,
                    (BinOp::Shr, Signedness::Unsigned) => left >> count,
                    _ => unreachable!(),
                }
            }
            _ => return Err(WordError::UnsupportedOperation),
        };
        self.normalize_finite(raw)
    }

    /// Compare mathematical source values. Integer ordering corresponds
    /// to signed or unsigned machine conditions, not whichever register's
    /// 64-bit representation is convenient. Bool allows equality only.
    #[cfg(any(test, feature = "own-o0-line-model"))]
    pub(super) fn compare(self, op: BinOp, left: u64, right: u64) -> Result<u64> {
        let result = match (self.decode(left)?, self.decode(right)?) {
            (MathValue::Bool(l), MathValue::Bool(r)) => match op {
                BinOp::Eq => l == r,
                BinOp::Ne => l != r,
                _ => return Err(WordError::UnsupportedOperation),
            },
            (MathValue::Integer(l), MathValue::Integer(r)) => match op {
                BinOp::Eq => l == r,
                BinOp::Ne => l != r,
                BinOp::Lt => l < r,
                BinOp::Le => l <= r,
                BinOp::Gt => l > r,
                BinOp::Ge => l >= r,
                _ => return Err(WordError::UnsupportedOperation),
            },
            _ => return Err(WordError::TypeMismatch),
        };
        Ok(u64::from(result))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn kind(ty: Ty) -> WordKind {
        WordKind::from_ty(&ty).unwrap()
    }
    fn enc(k: WordKind, n: i128) -> u64 {
        k.encode(MathValue::Integer(n)).unwrap()
    }

    #[test]
    fn exhaustive_narrow_transport_does_not_accept_noncanonical_high_bits() {
        for ty in [Ty::I8, Ty::U8, Ty::I16, Ty::U16] {
            let k = kind(ty);
            let (min, max) = k.bounds().unwrap();
            let WordKind::Integer { width, .. } = k else {
                panic!("not integer")
            };
            for n in min..=max {
                let raw = enc(k, n);
                assert_eq!(k.decode(raw), Ok(MathValue::Integer(n)));
                assert!(k.canonical(raw));
                let low = raw & width.mask();
                assert_eq!(k.normalize_finite(low), Ok(raw));
                // Flip one extension bit; low declared bits are unchanged,
                // but an incoming transport word may never be repaired.
                assert!(!k.canonical(raw ^ (1u64 << width.bits())));
            }
        }
        for ty in [Ty::I32, Ty::U32, Ty::I64, Ty::U64] {
            let k = kind(ty);
            let (min, max) = k.bounds().unwrap();
            for n in [min, min + 1, 0, 1, max - 1, max] {
                assert_eq!(k.decode(enc(k, n)), Ok(MathValue::Integer(n)));
            }
            assert!(k.encode(MathValue::Integer(min - 1)).is_err());
            assert!(k.encode(MathValue::Integer(max + 1)).is_err());
        }
        let signed = kind(Ty::I16);
        assert_eq!(signed.decode(0x8000), Err(WordError::Noncanonical));
        assert_eq!(signed.normalize_finite(0x8000), Ok((-32768i64) as u64));
        assert!(WordKind::from_ty(&Ty::Array(Box::new(Ty::U64), 1)).is_err());
    }

    #[test]
    fn bool_is_a_full_canonical_word_and_not_an_integer_cast() {
        let b = kind(Ty::Bool);
        assert_eq!(b.encode(MathValue::Bool(false)), Ok(0));
        assert_eq!(b.encode(MathValue::Bool(true)), Ok(1));
        for n in [2, 255, u64::MAX, 1u64 << 63] {
            assert_eq!(b.decode(n), Err(WordError::Noncanonical));
            assert!(b.unary(UnOp::Not, n).is_err());
        }
        assert_eq!(b.unary(UnOp::Not, 0), Ok(1));
        assert_eq!(b.unary(UnOp::Not, 1), Ok(0));
        assert_eq!(b.compare(BinOp::Eq, 1, 1), Ok(1));
        assert_eq!(b.compare(BinOp::Ne, 0, 1), Ok(1));
        assert!(b.compare(BinOp::Lt, 0, 1).is_err());
        assert!(b.checked_cast(1, kind(Ty::U64)).is_err());
        assert!(kind(Ty::U64).checked_cast(1, b).is_err());
    }

    #[test]
    fn exhaustive_checked_casts_distinguish_validation_from_truncation() {
        let kinds = [
            Ty::I8,
            Ty::I16,
            Ty::I32,
            Ty::I64,
            Ty::U8,
            Ty::U16,
            Ty::U32,
            Ty::U64,
        ]
        .map(kind);
        for from in [kind(Ty::I8), kind(Ty::U8)] {
            let (min, max) = from.bounds().unwrap();
            for n in min..=max {
                for to in kinds {
                    let (a, b) = to.bounds().unwrap();
                    let actual = from.checked_cast(enc(from, n), to);
                    if (a..=b).contains(&n) {
                        assert_eq!(actual, Ok(enc(from, n)));
                    } else {
                        assert_eq!(actual, Err(WordError::OutOfRange));
                    }
                }
            }
        }
        assert!(kind(Ty::U8).checked_cast(256, kind(Ty::U64)).is_err());
    }

    #[test]
    fn arithmetic_checks_every_signed_minimum_and_unsigned_maximum() {
        for ty in [Ty::I8, Ty::I16, Ty::I32, Ty::I64] {
            let k = kind(ty);
            let (min, max) = k.bounds().unwrap();
            assert_eq!(
                k.arithmetic(BinOp::Add, enc(k, max), enc(k, 1)),
                Err(WordError::OutOfRange)
            );
            assert_eq!(
                k.arithmetic(BinOp::Sub, enc(k, min), enc(k, 1)),
                Err(WordError::OutOfRange)
            );
            assert_eq!(k.unary(UnOp::Neg, enc(k, min)), Err(WordError::OutOfRange));
            assert_eq!(
                k.arithmetic(BinOp::Div, enc(k, min), enc(k, -1)),
                Err(WordError::Undefined)
            );
            assert_eq!(
                k.arithmetic(BinOp::Rem, enc(k, min), enc(k, -1)),
                Err(WordError::Undefined)
            );
            assert_eq!(
                k.arithmetic(BinOp::Div, enc(k, -7), enc(k, 3)),
                Ok(enc(k, -2))
            );
            assert_eq!(
                k.arithmetic(BinOp::Rem, enc(k, -7), enc(k, 3)),
                Ok(enc(k, -1))
            );
            assert_eq!(k.compare(BinOp::Lt, enc(k, -1), enc(k, 1)), Ok(1));
        }
        for ty in [Ty::U8, Ty::U16, Ty::U32, Ty::U64] {
            let k = kind(ty);
            let (_, max) = k.bounds().unwrap();
            assert_eq!(
                k.arithmetic(BinOp::Add, enc(k, max), 1),
                Err(WordError::OutOfRange)
            );
            assert_eq!(
                k.arithmetic(BinOp::Mul, enc(k, max), enc(k, max)),
                Err(WordError::OutOfRange)
            );
            assert_eq!(k.arithmetic(BinOp::Sub, 0, 1), Err(WordError::OutOfRange));
            assert_eq!(k.arithmetic(BinOp::Div, 1, 0), Err(WordError::Undefined));
            assert_eq!(k.compare(BinOp::Gt, enc(k, max), 1), Ok(1));
        }
        assert_eq!(
            kind(Ty::I64).arithmetic(BinOp::Mul, (-7i64) as u64, 6),
            Ok((-42i64) as u64)
        );
    }

    #[test]
    fn exhaustive_declared_width_bitwise_shifts_are_not_checked_arithmetic() {
        let si = kind(Ty::I8);
        let ui = kind(Ty::U8);
        for lane in 0..=u8::MAX {
            let signed = lane as i8;
            let l = enc(si, i128::from(signed));
            assert_eq!(si.unary(UnOp::BitNot, l), Ok(enc(si, i128::from(!signed))));
            assert_eq!(
                ui.unary(UnOp::BitNot, u64::from(lane)),
                Ok(u64::from(!lane))
            );
            for count in 0..8u32 {
                assert_eq!(
                    si.finite_binary(BinOp::Shl, l, u64::from(count)),
                    Ok(enc(si, i128::from(signed.wrapping_shl(count))))
                );
                assert_eq!(
                    si.finite_binary(BinOp::Shr, l, u64::from(count)),
                    Ok(enc(si, i128::from(signed >> count)))
                );
                assert_eq!(
                    ui.finite_binary(BinOp::Shl, u64::from(lane), u64::from(count)),
                    Ok(u64::from(lane.wrapping_shl(count)))
                );
                assert_eq!(
                    ui.finite_binary(BinOp::Shr, u64::from(lane), u64::from(count)),
                    Ok(u64::from(lane >> count))
                );
            }
            assert!(si.finite_binary(BinOp::Shl, l, 8).is_err());
        }
        for ty in [Ty::I16, Ty::U16, Ty::I32, Ty::U32, Ty::I64, Ty::U64] {
            let k = kind(ty);
            let WordKind::Integer { width, .. } = k else {
                panic!("not integer")
            };
            let (_, max) = k.bounds().unwrap();
            assert!(
                k.finite_binary(BinOp::Shr, enc(k, max), u64::from(width.bits()))
                    .is_err()
            );
        }
    }
}
