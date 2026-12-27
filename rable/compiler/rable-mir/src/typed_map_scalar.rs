//! Canonical Copy-scalar type and bit representation for typed associative models.
//! No native admission or source authority.
use crate::{Ty, owned_sequence::Value as MirCopyValue};
use rable_syntax::Type;

/// Canonical type identity, not a byte width or a caller-provided name.
/// The initial profile admits exactly these four built-in Copy scalars.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum ScalarKind {
    Bool,
    U8,
    I16,
    U64,
}

/// A typed canonical scalar; raw bit words do not carry type authority.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Scalar {
    Bool(bool),
    U8(u8),
    I16(i16),
    U64(u64),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScalarError {
    UnsupportedType,
    WrongScalar {
        expected: ScalarKind,
        actual: ScalarKind,
    },
    Noncanonical {
        kind: ScalarKind,
        bits: u64,
    },
}
impl ScalarKind {
    pub fn from_syntax(ty: &Type) -> Result<Self, ScalarError> {
        match ty {
            Type::Bool => Ok(Self::Bool),
            Type::U8 => Ok(Self::U8),
            Type::I16 => Ok(Self::I16),
            Type::U64 => Ok(Self::U64),
            _ => Err(ScalarError::UnsupportedType),
        }
    }

    /// Reject arrays, owning/borrowed values, nominal wrappers, and even
    /// other same-width scalars unless their exact canonical kind is admitted.
    pub fn from_mir(ty: &Ty) -> Result<Self, ScalarError> {
        match ty {
            Ty::Bool => Ok(Self::Bool),
            Ty::U8 => Ok(Self::U8),
            Ty::I16 => Ok(Self::I16),
            Ty::U64 => Ok(Self::U64),
            _ => Err(ScalarError::UnsupportedType),
        }
    }

    /// Exact canonical u64 lane. A bool is 0/1, u8 and i16 have zero upper
    /// bits, and i16 uses its own 16-bit two's-complement bit pattern. No
    /// sign-extension alias, implicit cast, sentinel, or truncation.
    pub fn decode(self, bits: u64) -> Result<Scalar, ScalarError> {
        let invalid = || ScalarError::Noncanonical { kind: self, bits };
        match self {
            Self::Bool => match bits {
                0 => Ok(Scalar::Bool(false)),
                1 => Ok(Scalar::Bool(true)),
                _ => Err(invalid()),
            },
            Self::U8 => u8::try_from(bits).map(Scalar::U8).map_err(|_| invalid()),
            Self::I16 => u16::try_from(bits)
                .map(|word| Scalar::I16(i16::from_le_bytes(word.to_le_bytes())))
                .map_err(|_| invalid()),
            Self::U64 => Ok(Scalar::U64(bits)),
        }
    }

    pub fn encode(self, value: Scalar) -> Result<u64, ScalarError> {
        if value.kind() != self {
            return Err(ScalarError::WrongScalar {
                expected: self,
                actual: value.kind(),
            });
        }
        Ok(match value {
            Scalar::Bool(value) => u64::from(value),
            Scalar::U8(value) => u64::from(value),
            Scalar::I16(value) => u64::from(u16::from_le_bytes(value.to_le_bytes())),
            Scalar::U64(value) => value,
        })
    }

    /// Equality in one exact admitted type. The encoding is injective in
    /// that type, so equality of canonical words is equivalent to typed
    /// value equality. Comparing different nominal/type domains is rejected.
    pub fn equal(self, left: Scalar, right: Scalar) -> Result<bool, ScalarError> {
        Ok(self.encode(left)? == self.encode(right)?)
    }

    /// First deterministic hash: identity on the canonical word. The raw
    /// store computes the cyclic home index modulo capacity; same hash never
    /// implies authority to compare across different key types.
    pub fn hash(self, key: Scalar) -> Result<u64, ScalarError> {
        self.encode(key)
    }
}

impl Scalar {
    pub const fn kind(self) -> ScalarKind {
        match self {
            Self::Bool(_) => ScalarKind::Bool,
            Self::U8(_) => ScalarKind::U8,
            Self::I16(_) => ScalarKind::I16,
            Self::U64(_) => ScalarKind::U64,
        }
    }

    /// Do not convert a nominal record, array, or another Copy width into a
    /// scalar merely because it could fit in a word.
    pub fn from_mir_copy(value: &MirCopyValue) -> Result<Self, ScalarError> {
        match value {
            MirCopyValue::Bool(x) => Ok(Self::Bool(*x)),
            MirCopyValue::U8(x) => Ok(Self::U8(*x)),
            MirCopyValue::I16(x) => Ok(Self::I16(*x)),
            MirCopyValue::U64(x) => Ok(Self::U64(*x)),
            _ => Err(ScalarError::UnsupportedType),
        }
    }
}

/// Exact collection witness associated with a minted owner identity, not
/// with a variable name, destination place, allocation, or raw byte width.
/// A set is a map engine with an inaccessible, always-zero neutral value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CollectionType {
    Map { key: ScalarKind, value: ScalarKind },
    Set { key: ScalarKind },
}
impl CollectionType {
    pub fn map(key: &Ty, value: &Ty) -> Result<Self, ScalarError> {
        Ok(Self::Map {
            key: ScalarKind::from_mir(key)?,
            value: ScalarKind::from_mir(value)?,
        })
    }
    pub fn set(key: &Ty) -> Result<Self, ScalarError> {
        Ok(Self::Set {
            key: ScalarKind::from_mir(key)?,
        })
    }
    pub const fn key(self) -> ScalarKind {
        match self {
            Self::Map { key, .. } | Self::Set { key } => key,
        }
    }
    pub const fn value(self) -> Option<ScalarKind> {
        match self {
            Self::Map { value, .. } => Some(value),
            Self::Set { .. } => None,
        }
    }
}
