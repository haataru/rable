//! Pure typed associative owner reference. This is a closed Copy-scalar
//! extension of the existing logical map store, not source lowering, a
//! native layout admission, or a new allocator/runtime.
use crate::{dynamic_map_reference as raw, resource_reference::ReserveResponse};
use rable_mir::{
    Ty,
    owned_sequence::{LoanMode, Value as MirCopyValue},
};
use std::collections::BTreeMap;

pub use raw::{Growth, GrowthResult, Limits, Place};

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
pub enum Error {
    UnsupportedType,
    WrongCollection,
    WrongScalar {
        expected: ScalarKind,
        actual: ScalarKind,
    },
    Noncanonical {
        kind: ScalarKind,
        bits: u64,
    },
    Store(raw::Error),
    Invariant,
}
impl From<raw::Error> for Error {
    fn from(error: raw::Error) -> Self {
        Self::Store(error)
    }
}

impl ScalarKind {
    /// Reject arrays, owning/borrowed values, nominal wrappers, and even
    /// other same-width scalars unless their exact canonical kind is admitted.
    pub fn from_mir(ty: &Ty) -> Result<Self, Error> {
        match ty {
            Ty::Bool => Ok(Self::Bool),
            Ty::U8 => Ok(Self::U8),
            Ty::I16 => Ok(Self::I16),
            Ty::U64 => Ok(Self::U64),
            _ => Err(Error::UnsupportedType),
        }
    }

    /// Exact canonical u64 lane. A bool is 0/1, u8 and i16 have zero upper
    /// bits, and i16 uses its own 16-bit two's-complement bit pattern. No
    /// sign-extension alias, implicit cast, sentinel, or truncation.
    pub fn decode(self, bits: u64) -> Result<Scalar, Error> {
        let invalid = || Error::Noncanonical { kind: self, bits };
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

    pub fn encode(self, value: Scalar) -> Result<u64, Error> {
        if value.kind() != self {
            return Err(Error::WrongScalar {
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
    pub fn equal(self, left: Scalar, right: Scalar) -> Result<bool, Error> {
        Ok(self.encode(left)? == self.encode(right)?)
    }

    /// First deterministic hash: identity on the canonical word. The raw
    /// store computes the cyclic home index modulo capacity; same hash never
    /// implies authority to compare across different key types.
    pub fn hash(self, key: Scalar) -> Result<u64, Error> {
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
    pub fn from_mir_copy(value: &MirCopyValue) -> Result<Self, Error> {
        match value {
            MirCopyValue::Bool(x) => Ok(Self::Bool(*x)),
            MirCopyValue::U8(x) => Ok(Self::U8(*x)),
            MirCopyValue::I16(x) => Ok(Self::I16(*x)),
            MirCopyValue::U64(x) => Ok(Self::U64(*x)),
            _ => Err(Error::UnsupportedType),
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
    pub fn map(key: &Ty, value: &Ty) -> Result<Self, Error> {
        Ok(Self::Map {
            key: ScalarKind::from_mir(key)?,
            value: ScalarKind::from_mir(value)?,
        })
    }
    pub fn set(key: &Ty) -> Result<Self, Error> {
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
    fn decode_value(self, bits: u64) -> Result<Option<Scalar>, Error> {
        match self.value() {
            Some(kind) => kind.decode(bits).map(Some),
            None if bits == 0 => Ok(None),
            None => Err(Error::Invariant),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Put {
    Inserted { slot: usize },
    Replaced { slot: usize, previous: Scalar },
    Full { key: Scalar, value: Scalar },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SetPut {
    Inserted { slot: usize },
    AlreadyPresent,
    Full { key: Scalar },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Item {
    Map { key: Scalar, value: Scalar },
    Set { key: Scalar },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Slot {
    pub occupied: bool,
    pub key: Scalar,
    /// None is reserved for a set's inaccessible neutral value lane, not
    /// map absence. Occupancy is independent of every key/value bit pattern.
    pub value: Option<Scalar>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwnerSnapshot {
    pub place: Place,
    pub identity: u64,
    pub backing: Option<u64>,
    pub revision: u64,
    pub collection: CollectionType,
    pub slots: Vec<Slot>,
    pub len: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Snapshot {
    pub owners: Vec<OwnerSnapshot>,
    pub loans: Vec<raw::LoanSnapshot>,
    pub retired_owners: Vec<u64>,
    pub retired_backings: Vec<u64>,
    pub ended_loans: Vec<u64>,
    /// Type witness remains attached to every minted identity, including
    /// retired ones. Observations cannot install or resurrect an owner.
    pub witnesses: Vec<(u64, CollectionType)>,
    pub next_owner: u64,
    pub next_backing: u64,
    pub next_loan: u64,
}

/// Raw cursor authority is already scoped to a specific store instance,
/// owner, loan and revision. The additional immutable type witness is not
/// a constructor for an owner or a replacement for that authority.
#[derive(Debug)]
pub struct Cursor {
    raw: raw::Cursor,
    collection: CollectionType,
}

/// Reuse all allocation/move/drop/loan/cursor mechanics of the independent
/// dynamic map Store. The raw store is private: no caller can inject a
/// noncanonical key/value or bypass the typed witness of a live owner.
#[derive(Debug)]
pub struct Store {
    raw: raw::Store,
    witnesses: BTreeMap<u64, CollectionType>,
}

impl Store {
    pub fn new(limits: Limits) -> Result<Self, Error> {
        Ok(Self {
            raw: raw::Store::new(limits)?,
            witnesses: BTreeMap::new(),
        })
    }

    pub fn snapshot(&self) -> Result<Snapshot, Error> {
        self.raw.check()?;
        let s = self.raw.snapshot();
        // Identity frontiers in the raw model already partition live and
        // retired IDs. The parallel witness namespace must cover exactly
        // those minted IDs, with no gaps, replacement, or future identities.
        if !self.witnesses.keys().copied().eq(0..s.next_owner) {
            return Err(Error::Invariant);
        }
        let mut owners = Vec::with_capacity(s.owners.len());
        for owner in s.owners {
            let collection = self
                .witnesses
                .get(&owner.identity)
                .copied()
                .ok_or(Error::Invariant)?;
            let mut slots = Vec::with_capacity(owner.initialized.len());
            // Decode even stale vacant lanes: they remain initialized and
            // canonical, but are never returned as logical members.
            for entry in owner.initialized {
                slots.push(Slot {
                    occupied: entry.occupied,
                    key: collection.key().decode(entry.key)?,
                    value: collection.decode_value(entry.value)?,
                });
            }
            owners.push(OwnerSnapshot {
                place: owner.place,
                identity: owner.identity,
                backing: owner.backing,
                revision: owner.revision,
                collection,
                slots,
                len: owner.len,
            });
        }
        Ok(Snapshot {
            owners,
            loans: s.loans,
            retired_owners: s.retired_owners,
            retired_backings: s.retired_backings,
            ended_loans: s.ended_loans,
            witnesses: self.witnesses.iter().map(|(&id, &ty)| (id, ty)).collect(),
            next_owner: s.next_owner,
            next_backing: s.next_backing,
            next_loan: s.next_loan,
        })
    }

    pub fn check(&self) -> Result<(), Error> {
        self.snapshot().map(|_| ())
    }

    pub fn create(&mut self, place: Place, collection: CollectionType) -> Result<u64, Error> {
        // This precheck ensures the subsequent witness installation cannot
        // overwrite an existing identity. The raw transaction mints exactly
        // its frontier; all ordinary failure paths return before installation.
        self.check()?;
        let next = self.raw.snapshot().next_owner;
        if self.witnesses.contains_key(&next) {
            return Err(Error::Invariant);
        }
        let identity = self.raw.create(place)?;
        assert_eq!(identity, next, "raw map minted non-frontier identity");
        assert!(self.witnesses.insert(identity, collection).is_none());
        Ok(identity)
    }

    pub fn move_owner(&mut self, from: Place, to: Place) -> Result<(), Error> {
        self.check()?;
        self.raw.move_owner(from, to)?;
        Ok(())
    }
    pub fn drop_owner(&mut self, place: Place) -> Result<(), Error> {
        self.check()?;
        self.raw.drop_owner(place)?;
        Ok(())
    }
    pub fn borrow(&mut self, lender: Place, holder: Place, mode: LoanMode) -> Result<u64, Error> {
        self.check()?;
        Ok(self.raw.borrow(lender, holder, mode)?)
    }
    pub fn end_loan(&mut self, holder: Place) -> Result<(), Error> {
        self.check()?;
        self.raw.end_loan(holder)?;
        Ok(())
    }

    /// Resolve type only through actual owner identity or live loan. Repeat
    /// the conservative scoped-access rule before even a duplicate set
    /// insertion, since an idempotent write must not become shared authority.
    fn access(&self, place: Place, write: bool) -> Result<CollectionType, Error> {
        let s = self.snapshot()?;
        let id = if let Some(loan) = s.loans.iter().find(|l| l.holder == place) {
            if write && loan.mode != LoanMode::Exclusive {
                return Err(raw::Error::Permission.into());
            }
            loan.identity
        } else {
            let owner = s
                .owners
                .iter()
                .find(|o| o.place == place)
                .ok_or(raw::Error::UnknownPlace)?;
            if s.loans.iter().any(|loan| loan.lender == place) {
                return Err(raw::Error::Permission.into());
            }
            owner.identity
        };
        self.witnesses.get(&id).copied().ok_or(Error::Invariant)
    }

    pub fn try_reserve(
        &mut self,
        place: Place,
        requested: u64,
        response: Option<ReserveResponse>,
    ) -> Result<GrowthResult, Error> {
        self.access(place, true)?;
        Ok(self.raw.try_reserve(place, requested, response)?)
    }

    pub fn get(&self, place: Place, key: Scalar) -> Result<Option<Scalar>, Error> {
        let CollectionType::Map { key: k, value: v } = self.access(place, false)? else {
            return Err(Error::WrongCollection);
        };
        self.raw
            .get(place, k.hash(key)?)?
            .map(|bits| v.decode(bits))
            .transpose()
    }

    pub fn put(&mut self, place: Place, key: Scalar, value: Scalar) -> Result<Put, Error> {
        let CollectionType::Map { key: k, value: v } = self.access(place, true)? else {
            return Err(Error::WrongCollection);
        };
        let key_bits = k.hash(key)?;
        let value_bits = v.encode(value)?;
        match self.raw.put(place, key_bits, value_bits)? {
            raw::Put::Inserted { slot } => Ok(Put::Inserted { slot }),
            raw::Put::Replaced { slot, previous } => Ok(Put::Replaced {
                slot,
                previous: v.decode(previous)?,
            }),
            raw::Put::Full {
                key: returned_key,
                value: returned_value,
            } => {
                if (returned_key, returned_value) != (key_bits, value_bits) {
                    return Err(Error::Invariant);
                }
                Ok(Put::Full { key, value })
            }
        }
    }

    pub fn remove(&mut self, place: Place, key: Scalar) -> Result<Option<Scalar>, Error> {
        let CollectionType::Map { key: k, value: v } = self.access(place, true)? else {
            return Err(Error::WrongCollection);
        };
        self.raw
            .remove(place, k.hash(key)?)?
            .map(|bits| v.decode(bits))
            .transpose()
    }

    pub fn set_contains(&self, place: Place, key: Scalar) -> Result<bool, Error> {
        let CollectionType::Set { key: k } = self.access(place, false)? else {
            return Err(Error::WrongCollection);
        };
        match self.raw.get(place, k.hash(key)?)? {
            Some(0) => Ok(true),
            None => Ok(false),
            Some(_) => Err(Error::Invariant),
        }
    }

    pub fn set_insert(&mut self, place: Place, key: Scalar) -> Result<SetPut, Error> {
        let CollectionType::Set { key: k } = self.access(place, true)? else {
            return Err(Error::WrongCollection);
        };
        let bits = k.hash(key)?;
        // A duplicate set insertion preserves the whole previous snapshot,
        // including revision; don't call the map's replacing Put in that case.
        match self.raw.get(place, bits)? {
            Some(0) => return Ok(SetPut::AlreadyPresent),
            Some(_) => return Err(Error::Invariant),
            None => (),
        }
        match self.raw.put(place, bits, 0)? {
            raw::Put::Inserted { slot } => Ok(SetPut::Inserted { slot }),
            raw::Put::Full {
                key: returned,
                value: 0,
            } if returned == bits => Ok(SetPut::Full { key }),
            _ => Err(Error::Invariant),
        }
    }

    pub fn set_remove(&mut self, place: Place, key: Scalar) -> Result<bool, Error> {
        let CollectionType::Set { key: k } = self.access(place, true)? else {
            return Err(Error::WrongCollection);
        };
        match self.raw.remove(place, k.hash(key)?)? {
            Some(0) => Ok(true),
            None => Ok(false),
            Some(_) => Err(Error::Invariant),
        }
    }

    pub fn cursor(&self, holder: Place) -> Result<Cursor, Error> {
        let collection = self.access(holder, false)?;
        Ok(Cursor {
            raw: self.raw.cursor(holder)?,
            collection,
        })
    }
    pub fn next(&self, cursor: &mut Cursor) -> Result<Option<Item>, Error> {
        self.check()?;
        self.raw
            .next(&mut cursor.raw)?
            .map(|(key, value)| {
                let key = cursor.collection.key().decode(key)?;
                Ok(match cursor.collection.decode_value(value)? {
                    Some(value) => Item::Map { key, value },
                    None => Item::Set { key },
                })
            })
            .transpose()
    }
}
