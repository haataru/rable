//! Ownership-only abstract state for a *declared* set of direct MIR locals.
//!
//! This component does not infer non-Copy types, allocate storage, execute
//! destructors, or admit source programs. It models linear use of the slots
//! chosen by its caller. No pointer, index, sum payload or dereference projects
//! a slot. Arrays are indivisible. See `docs/ownership-state.md`.
use crate::{Local, LocalId, Ty};
use std::collections::{BTreeMap, BTreeSet};

pub mod byte_buffer;
pub mod cfg;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwnedPlace {
    local: LocalId,
    fields: Vec<usize>,
}

impl OwnedPlace {
    pub fn local(local: LocalId) -> Self {
        Self {
            local,
            fields: Vec::new(),
        }
    }

    pub fn field(mut self, field: usize) -> Self {
        self.fields.push(field);
        self
    }

    /// Accept only MIR destinations that denote an unambiguous static slot.
    /// The frame validates the local and field types when the slot is used.
    pub fn from_mir(place: &crate::Place) -> Result<Self> {
        match place {
            crate::Place::Local(id) => Ok(Self::local(*id)),
            crate::Place::Field { local, path } if !path.is_empty() => Ok(Self {
                local: *local,
                fields: path.clone(),
            }),
            crate::Place::Field { .. }
            | crate::Place::Index { .. }
            | crate::Place::FieldIndex { .. }
            | crate::Place::DerefIndex { .. } => Err(OwnershipError::InvalidProjection),
        }
    }

    fn contains(&self, other: &Self) -> bool {
        self.local == other.local && other.fields.starts_with(&self.fields)
    }

    fn overlaps(&self, other: &Self) -> bool {
        self.contains(other) || other.contains(self)
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct LoanId(pub usize);

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum Access {
    Shared,
    Exclusive,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum OwnershipError {
    UnknownLocal,
    InvalidProjection,
    UnsupportedType,
    TypeMismatch,
    NotDefinitelyLive,
    NotDefinitelyEmpty,
    OverlappingMove,
    LoanConflict,
    LoanIdInUse,
    NoDefiniteLoan,
    OutsideLoan,
    Immutable,
    DifferentFrames,
    IncompatibleLoanSites,
    LoopInvariant,
    OutstandingOwners,
    OutstandingLoans,
}

type Result<T> = std::result::Result<T, OwnershipError>;

/// Each leaf represents one independently transferable ownership obligation.
/// Empty records and zero-length arrays also occupy a slot: their zero storage
/// size is not permission to move or drop the same value twice.
pub struct Frame<'a> {
    locals: &'a [Local],
    leaves: Vec<OwnedPlace>,
    tracked: BTreeSet<LocalId>,
}

fn owned_type(ty: &Ty) -> bool {
    match ty {
        Ty::Record { fields, .. } => fields.iter().all(|(_, t)| owned_type(t)),
        Ty::Array(t, _) => owned_type(t),
        Ty::Slice(_) | Ty::Ref { .. } | Ty::Sum { .. } => false,
        Ty::Unit
        | Ty::Bool
        | Ty::Enum { .. }
        | Ty::I8
        | Ty::I16
        | Ty::I32
        | Ty::I64
        | Ty::U8
        | Ty::U16
        | Ty::U32
        | Ty::U64 => true,
    }
}

impl<'a> Frame<'a> {
    pub fn new(locals: &'a [Local]) -> Result<Self> {
        Self::selected(locals, (0..locals.len()).collect())
    }

    /// Keep real MIR LocalId numbering even when some locals are ordinary
    /// copy values or non-owning references outside this analysis.
    pub fn selected(locals: &'a [Local], tracked: BTreeSet<LocalId>) -> Result<Self> {
        fn collect(ty: &Ty, at: OwnedPlace, out: &mut Vec<OwnedPlace>) {
            match ty {
                Ty::Record { fields, .. } if !fields.is_empty() => {
                    for (n, (_, field)) in fields.iter().enumerate() {
                        collect(field, at.clone().field(n), out);
                    }
                }
                _ => out.push(at),
            }
        }
        let mut leaves = Vec::new();
        for &i in &tracked {
            let local = locals.get(i).ok_or(OwnershipError::UnknownLocal)?;
            if !owned_type(&local.ty) {
                return Err(OwnershipError::UnsupportedType);
            }
            collect(&local.ty, OwnedPlace::local(i), &mut leaves);
        }
        Ok(Self {
            locals,
            leaves,
            tracked,
        })
    }

    pub fn ty(&self, p: &OwnedPlace) -> Result<&Ty> {
        if !self.tracked.contains(&p.local) {
            return Err(OwnershipError::UnknownLocal);
        }
        let local = self
            .locals
            .get(p.local)
            .ok_or(OwnershipError::UnknownLocal)?;
        let mut ty = &local.ty;
        for &idx in &p.fields {
            let Ty::Record { fields, .. } = ty else {
                return Err(OwnershipError::InvalidProjection);
            };
            ty = &fields.get(idx).ok_or(OwnershipError::InvalidProjection)?.1;
        }
        Ok(ty)
    }

    pub fn empty(&self) -> State<'_> {
        State {
            frame: self,
            slots: vec![Slot::Empty; self.leaves.len()],
            loans: BTreeMap::new(),
        }
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
enum Slot {
    Empty,
    Live,
    Maybe,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Loan {
    place: OwnedPlace,
    mode: Access,
    definite: bool,
}

#[derive(Clone)]
pub struct State<'a> {
    frame: &'a Frame<'a>,
    slots: Vec<Slot>,
    loans: BTreeMap<LoanId, Loan>,
}

impl State<'_> {
    fn require(&self, p: &OwnedPlace, status: Slot) -> Result<()> {
        self.frame.ty(p)?;
        if self
            .frame
            .leaves
            .iter()
            .zip(&self.slots)
            .any(|(leaf, &s)| p.contains(leaf) && s != status)
        {
            return Err(if status == Slot::Live {
                OwnershipError::NotDefinitelyLive
            } else {
                OwnershipError::NotDefinitelyEmpty
            });
        }
        Ok(())
    }

    fn assign(&mut self, p: &OwnedPlace, status: Slot) {
        for (leaf, slot) in self.frame.leaves.iter().zip(&mut self.slots) {
            if p.contains(leaf) {
                *slot = status;
            }
        }
    }

    fn conflicts(&self, p: &OwnedPlace, access: Access) -> Result<()> {
        if self.loans.values().any(|loan| {
            loan.place.overlaps(p)
                && (access == Access::Exclusive || loan.mode == Access::Exclusive)
        }) {
            return Err(OwnershipError::LoanConflict);
        }
        Ok(())
    }

    pub fn access(&self, p: &OwnedPlace, mode: Access) -> Result<()> {
        self.require(p, Slot::Live)?;
        if mode == Access::Exclusive && !self.frame.locals[p.local].mutable {
            return Err(OwnershipError::Immutable);
        }
        self.conflicts(p, mode)
    }

    /// Initialize from a fresh value, never from another tracked owner.
    /// Use transfer for the latter. Binding/reassignment rules are separate.
    pub fn initialize(&mut self, p: &OwnedPlace) -> Result<()> {
        self.require(p, Slot::Empty)?;
        self.conflicts(p, Access::Exclusive)?;
        self.assign(p, Slot::Live);
        Ok(())
    }

    /// All preconditions precede either mutation, including type equality.
    pub fn transfer(&mut self, from: &OwnedPlace, to: &OwnedPlace) -> Result<()> {
        if self.frame.ty(from)? != self.frame.ty(to)? {
            return Err(OwnershipError::TypeMismatch);
        }
        if from.overlaps(to) {
            return Err(OwnershipError::OverlappingMove);
        }
        self.require(from, Slot::Live)?;
        self.require(to, Slot::Empty)?;
        self.conflicts(from, Access::Exclusive)?;
        self.conflicts(to, Access::Exclusive)?;
        self.assign(from, Slot::Empty);
        self.assign(to, Slot::Live);
        Ok(())
    }

    pub fn drop_value(&mut self, p: &OwnedPlace) -> Result<()> {
        self.require(p, Slot::Live)?;
        self.conflicts(p, Access::Exclusive)?;
        self.assign(p, Slot::Empty);
        Ok(())
    }

    pub fn borrow(&mut self, id: LoanId, p: &OwnedPlace, mode: Access) -> Result<()> {
        if self.loans.contains_key(&id) {
            return Err(OwnershipError::LoanIdInUse);
        }
        self.access(p, mode)?;
        self.loans.insert(
            id,
            Loan {
                place: p.clone(),
                mode,
                definite: true,
            },
        );
        Ok(())
    }

    pub fn through_loan(&self, id: LoanId, p: &OwnedPlace, mode: Access) -> Result<()> {
        let loan = self
            .loans
            .get(&id)
            .filter(|l| l.definite)
            .ok_or(OwnershipError::NoDefiniteLoan)?;
        if !loan.place.contains(p) {
            return Err(OwnershipError::OutsideLoan);
        }
        if loan.mode == Access::Shared && mode == Access::Exclusive {
            return Err(OwnershipError::LoanConflict);
        }
        self.require(p, Slot::Live)
    }

    pub fn end_loan(&mut self, id: LoanId) -> Result<()> {
        if !self.loans.get(&id).is_some_and(|l| l.definite) {
            return Err(OwnershipError::NoDefiniteLoan);
        }
        self.loans.remove(&id);
        Ok(())
    }

    /// Least representable upper bound. An id names one static borrow site
    /// with one target/mode; reject joins outside this abstraction.
    pub fn join(&self, other: &Self) -> Result<Self> {
        if !std::ptr::eq(self.frame, other.frame) {
            return Err(OwnershipError::DifferentFrames);
        }
        let mut joined = self.clone();
        for (a, b) in joined.slots.iter_mut().zip(&other.slots) {
            if *a != *b {
                *a = Slot::Maybe;
            }
        }
        for (id, loan) in &mut joined.loans {
            match other.loans.get(id) {
                Some(r) if r.place != loan.place || r.mode != loan.mode => {
                    return Err(OwnershipError::IncompatibleLoanSites);
                }
                Some(r) => loan.definite &= r.definite,
                None => loan.definite = false,
            }
        }
        for (id, r) in &other.loans {
            joined.loans.entry(*id).or_insert_with(|| Loan {
                definite: false,
                ..r.clone()
            });
        }
        Ok(joined)
    }

    /// The caller checks entry and every continue/back-edge against the same
    /// head, and analyzes the body under that head. Never assume a loop ran.
    pub fn accepts_edge(&self, edge: &Self) -> Result<()> {
        let widened = self.join(edge)?;
        if widened.slots != self.slots || widened.loans != self.loans {
            return Err(OwnershipError::LoopInvariant);
        }
        Ok(())
    }

    /// No implicit destructor/conditional cleanup is synthesized.
    pub fn finish(&self) -> Result<()> {
        if !self.loans.is_empty() {
            return Err(OwnershipError::OutstandingLoans);
        }
        if self.slots.iter().any(|s| *s != Slot::Empty) {
            return Err(OwnershipError::OutstandingOwners);
        }
        Ok(())
    }
}
