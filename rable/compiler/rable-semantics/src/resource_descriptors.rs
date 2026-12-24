//! Pure descriptor-table model for the first compositional resource profile.
//!
//! The fixed table and byte arrays are mathematical storage for observations,
//! not an allocation implementation or a source-visible value representation.
//! No target operation, address, or external effect is modeled here.

use rable_mir::LocalId;
use rable_mir::resource_program::{MAX_CAPACITY, MAX_LIVE_OWNERS, MAX_LOCALS, MAX_PARAMS};

const BYTE_LIMIT: usize = MAX_CAPACITY as usize;

/// Internal binding identity, assigned by a separate logical call evaluator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Place {
    pub frame: u64,
    pub local: LocalId,
}

impl Place {
    fn valid(self) -> bool {
        self.local < MAX_LOCALS
    }
}

/// A table slot can be reused; its issued generation never can.
/// Neither field is a Rable scalar or an executable contract observation.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct DescriptorId {
    slot: usize,
    generation: u64,
}

/// First-unused generation at a logical procedure entry.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Epoch(u64);

impl DescriptorId {
    pub fn is_fresh_since(self, epoch: Epoch) -> bool {
        self.generation >= epoch.0
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Binding {
    Local(Place),
    Returning(u64),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Role {
    Shared,
    Exclusive,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Loan {
    pub borrower: Place,
    pub role: Role,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Reservation {
    Available,
    Denied,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ReserveResult {
    pub success: bool,
    /// Only actual growth consumes an abstract response.
    pub used_response: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    InvalidPlace,
    Occupied,
    UnknownPlace,
    WrongRole,
    SuspendedOwner,
    ReadOnly,
    BorrowConflict,
    LoanLimit,
    TableFull,
    GenerationExhausted,
    PendingReturn,
    MissingReturn,
    OutsideProfile,
    IndexOutsidePrefix,
}

/// A mathematical copy of exactly the initialized extent and bindings.
/// It carries no authority to make a later state transition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Snapshot {
    pub id: DescriptorId,
    pub binding: Binding,
    pub capacity: u64,
    pub bytes: Vec<u8>,
    pub loans: Vec<Loan>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Descriptor {
    id: DescriptorId,
    binding: Binding,
    capacity: usize,
    len: usize,
    bytes: [u8; BYTE_LIMIT],
    loans: [Option<Loan>; MAX_PARAMS],
}

impl Descriptor {
    fn empty(id: DescriptorId, place: Place) -> Self {
        Self {
            id,
            binding: Binding::Local(place),
            capacity: 0,
            len: 0,
            bytes: [0; BYTE_LIMIT],
            loans: [None; MAX_PARAMS],
        }
    }

    fn has_loans(&self) -> bool {
        self.loans.iter().any(Option::is_some)
    }

    fn snapshot(&self) -> Snapshot {
        Snapshot {
            id: self.id,
            binding: self.binding,
            capacity: self.capacity as u64,
            bytes: self.bytes[..self.len].to_vec(),
            loans: self.loans.iter().flatten().copied().collect(),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Access {
    Owner,
    Loan(usize, Role),
}

/// Independent bounded context. No source-program admission is implied by
/// successfully manipulating this abstract value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Table {
    slots: [Option<Descriptor>; MAX_LIVE_OWNERS],
    next: u64,
}

impl Default for Table {
    fn default() -> Self {
        Self::new()
    }
}

impl Table {
    pub fn new() -> Self {
        Self {
            slots: std::array::from_fn(|_| None),
            next: 0,
        }
    }

    pub fn epoch(&self) -> Epoch {
        Epoch(self.next)
    }

    pub fn live_count(&self) -> usize {
        self.slots.iter().flatten().count()
    }

    pub fn capacity_sum(&self) -> u64 {
        self.slots
            .iter()
            .flatten()
            .map(|entry| entry.capacity as u64)
            .sum()
    }

    /// Mathematical observations include suspended owning places.
    pub fn observe(&self, id: DescriptorId) -> Option<Snapshot> {
        self.slots
            .get(id.slot)?
            .as_ref()
            .filter(|entry| entry.id == id)
            .map(Descriptor::snapshot)
    }

    pub fn observe_all(&self) -> impl Iterator<Item = Snapshot> + '_ {
        self.slots.iter().flatten().map(Descriptor::snapshot)
    }

    pub fn identity(&self, place: Place) -> Option<DescriptorId> {
        self.lookup(place)
            .ok()
            .map(|(index, _)| self.entry(index).id)
    }

    pub fn local_bindings(&self, frame: u64) -> usize {
        self.slots
            .iter()
            .flatten()
            .map(|entry| {
                usize::from(matches!(entry.binding, Binding::Local(p) if p.frame == frame))
                    + entry
                        .loans
                        .iter()
                        .flatten()
                        .filter(|loan| loan.borrower.frame == frame)
                        .count()
            })
            .sum()
    }

    pub fn has_pending_return(&self, frame: u64) -> bool {
        self.return_index(frame).is_some()
    }

    fn lookup(&self, place: Place) -> Result<(usize, Access), Error> {
        if !place.valid() {
            return Err(Error::InvalidPlace);
        }
        for (index, entry) in self.slots.iter().enumerate() {
            let Some(entry) = entry else { continue };
            if entry.binding == Binding::Local(place) {
                return Ok((index, Access::Owner));
            }
            if let Some((loan, role)) = entry.loans.iter().enumerate().find_map(|(i, loan)| {
                let loan = loan.as_ref()?;
                (loan.borrower == place).then_some((i, loan.role))
            }) {
                return Ok((index, Access::Loan(loan, role)));
            }
        }
        Err(Error::UnknownPlace)
    }

    fn vacant(&self, place: Place) -> Result<(), Error> {
        match self.lookup(place) {
            Err(Error::UnknownPlace) => Ok(()),
            Ok(_) => Err(Error::Occupied),
            Err(error) => Err(error),
        }
    }

    fn owner_index(&self, place: Place) -> Result<usize, Error> {
        match self.lookup(place)? {
            (index, Access::Owner) => Ok(index),
            (_, Access::Loan(..)) => Err(Error::WrongRole),
        }
    }

    fn access_index(&self, place: Place, write: bool) -> Result<usize, Error> {
        let (index, access) = self.lookup(place)?;
        match access {
            Access::Owner if self.entry(index).has_loans() => Err(Error::SuspendedOwner),
            Access::Loan(_, Role::Shared) if write => Err(Error::ReadOnly),
            _ => Ok(index),
        }
    }

    fn return_index(&self, frame: u64) -> Option<usize> {
        self.slots.iter().position(|entry| {
            entry
                .as_ref()
                .is_some_and(|entry| entry.binding == Binding::Returning(frame))
        })
    }

    // These indexes are obtained exclusively by scanning the live table.
    fn entry(&self, index: usize) -> &Descriptor {
        self.slots[index].as_ref().expect("located descriptor")
    }

    fn entry_mut(&mut self, index: usize) -> &mut Descriptor {
        self.slots[index].as_mut().expect("located descriptor")
    }

    pub fn create(&mut self, place: Place) -> Result<DescriptorId, Error> {
        self.vacant(place)?;
        let slot = self
            .slots
            .iter()
            .position(Option::is_none)
            .ok_or(Error::TableFull)?;
        let next = self.next.checked_add(1).ok_or(Error::GenerationExhausted)?;
        let id = DescriptorId {
            slot,
            generation: self.next,
        };
        self.slots[slot] = Some(Descriptor::empty(id, place));
        self.next = next;
        Ok(id)
    }

    /// Owning moves and Take arguments transfer one identity, never bytes.
    pub fn transfer(&mut self, source: Place, dest: Place) -> Result<DescriptorId, Error> {
        let index = self.owner_index(source)?;
        if self.entry(index).has_loans() {
            return Err(Error::SuspendedOwner);
        }
        self.vacant(dest)?;
        let entry = self.entry_mut(index);
        entry.binding = Binding::Local(dest);
        Ok(entry.id)
    }

    pub fn begin_return(&mut self, source: Place) -> Result<DescriptorId, Error> {
        let index = self.owner_index(source)?;
        if self.entry(index).has_loans() {
            return Err(Error::SuspendedOwner);
        }
        if self.has_pending_return(source.frame) {
            return Err(Error::PendingReturn);
        }
        let entry = self.entry_mut(index);
        entry.binding = Binding::Returning(source.frame);
        Ok(entry.id)
    }

    pub fn accept_return(&mut self, frame: u64, dest: Place) -> Result<DescriptorId, Error> {
        if frame == dest.frame {
            return Err(Error::WrongRole);
        }
        let index = self.return_index(frame).ok_or(Error::MissingReturn)?;
        self.vacant(dest)?;
        let entry = self.entry_mut(index);
        entry.binding = Binding::Local(dest);
        Ok(entry.id)
    }

    /// Shared aliases may be acquired from the same owning origin into
    /// the same call frame, even after its first shared reservation.
    /// No borrowed formal can serve as an origin of another call.
    pub fn borrow(
        &mut self,
        owner: Place,
        borrower: Place,
        role: Role,
    ) -> Result<DescriptorId, Error> {
        let index = self.owner_index(owner)?;
        self.vacant(borrower)?;
        if owner.frame == borrower.frame {
            return Err(Error::WrongRole);
        }
        let entry = self.entry(index);
        if entry.loans.iter().flatten().any(|loan| {
            loan.role != Role::Shared
                || role != Role::Shared
                || loan.borrower.frame != borrower.frame
        }) {
            return Err(Error::BorrowConflict);
        }
        let loan_index = entry
            .loans
            .iter()
            .position(Option::is_none)
            .ok_or(Error::LoanLimit)?;
        let entry = self.entry_mut(index);
        entry.loans[loan_index] = Some(Loan { borrower, role });
        Ok(entry.id)
    }

    pub fn end_borrow(&mut self, borrower: Place) -> Result<DescriptorId, Error> {
        let (index, access) = self.lookup(borrower)?;
        let Access::Loan(loan_index, _) = access else {
            return Err(Error::WrongRole);
        };
        let entry = self.entry_mut(index);
        entry.loans[loan_index] = None;
        Ok(entry.id)
    }

    pub fn drop_owner(&mut self, owner: Place) -> Result<DescriptorId, Error> {
        let index = self.owner_index(owner)?;
        if self.entry(index).has_loans() {
            return Err(Error::SuspendedOwner);
        }
        let id = self.entry(index).id;
        self.slots[index] = None;
        Ok(id)
    }

    /// Capacity is internal geometry. The source primitive Len exposes
    /// only the initialized extent, not the spare bytes.
    pub fn capacity(&self, place: Place) -> Result<u64, Error> {
        let index = self.access_index(place, false)?;
        Ok(self.entry(index).capacity as u64)
    }

    pub fn len(&self, place: Place) -> Result<u64, Error> {
        let index = self.access_index(place, false)?;
        Ok(self.entry(index).len as u64)
    }

    pub fn at(&self, place: Place, index: u64) -> Result<u8, Error> {
        let entry = self.entry(self.access_index(place, false)?);
        if index >= entry.len as u64 {
            return Err(Error::IndexOutsidePrefix);
        }
        Ok(entry.bytes[index as usize])
    }

    pub fn reserve_to(
        &mut self,
        place: Place,
        target: u64,
        response: Reservation,
    ) -> Result<ReserveResult, Error> {
        let index = self.access_index(place, true)?;
        if target > MAX_CAPACITY {
            return Err(Error::OutsideProfile);
        }
        let entry = self.entry_mut(index);
        if target <= entry.capacity as u64 {
            return Ok(ReserveResult {
                success: true,
                used_response: false,
            });
        }
        let success = response == Reservation::Available;
        if success {
            entry.capacity = target as usize;
        }
        Ok(ReserveResult {
            success,
            used_response: true,
        })
    }

    pub fn push(&mut self, place: Place, byte: u8) -> Result<bool, Error> {
        let index = self.access_index(place, true)?;
        let entry = self.entry_mut(index);
        if entry.len == entry.capacity {
            return Ok(false);
        }
        entry.bytes[entry.len] = byte;
        entry.len += 1;
        Ok(true)
    }

    /// An independent invariant observation for model checks. All mutation
    /// fields are private; ordinary operations preserve these conditions.
    pub fn well_formed(&self) -> bool {
        let mut places = Vec::new();
        let mut generations = Vec::new();
        let mut packets = Vec::new();
        for (slot, entry) in self.slots.iter().enumerate() {
            let Some(entry) = entry else { continue };
            if entry.id.slot != slot
                || entry.id.generation >= self.next
                || generations.contains(&entry.id.generation)
                || entry.len > entry.capacity
                || entry.capacity > BYTE_LIMIT
            {
                return false;
            }
            generations.push(entry.id.generation);
            match entry.binding {
                Binding::Local(owner) => {
                    if !owner.valid() || places.contains(&owner) {
                        return false;
                    }
                    places.push(owner);
                    let mut first: Option<Loan> = None;
                    for loan in entry.loans.iter().flatten() {
                        if !loan.borrower.valid()
                            || loan.borrower.frame == owner.frame
                            || places.contains(&loan.borrower)
                            || first.is_some_and(|old| {
                                old.role != Role::Shared
                                    || loan.role != Role::Shared
                                    || old.borrower.frame != loan.borrower.frame
                            })
                        {
                            return false;
                        }
                        places.push(loan.borrower);
                        first.get_or_insert(*loan);
                    }
                }
                Binding::Returning(frame) => {
                    if entry.has_loans() || packets.contains(&frame) {
                        return false;
                    }
                    packets.push(frame);
                }
            }
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generation_exhaustion_is_atomic() {
        let mut table = Table {
            next: u64::MAX - 1,
            ..Table::new()
        };
        let place = Place { frame: 0, local: 0 };
        let old = table.create(place).unwrap();
        table.drop_owner(place).unwrap();
        let before = table.clone();
        assert_eq!(table.create(place), Err(Error::GenerationExhausted));
        assert_eq!(table, before);
        assert!(table.observe(old).is_none());
        assert!(table.well_formed());
    }
}
