//! Pure bounded-work reference for dynamic logical `Vec<Entry>` ownership.
//! No target allocator, source lowering, byte-layout admission, or native
//! execution. Host Vecs are mathematical simulation data, not target storage.
use crate::resource_reference::ReserveResponse;
use rable_mir::owned_sequence::LoanMode;
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

pub type Place = usize;
/// Proposed packed Copy entry: initialized bool tag and two u64 lanes. This
/// is the model's byte-size arithmetic, not an emitted target ABI guarantee.
pub const ENTRY_BYTES: u64 = 17;
const MAX_TABLE_SLOTS: u64 = 4096;
const MAX_TOTAL_SLOTS: u64 = 16384;
const MAX_OWNERS: usize = 64;
const MAX_LOANS: usize = 128;
const MAX_GENERATIONS: u64 = 65536;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Limits {
    pub table_slots: u64,
    /// All live backing slots plus the proposed temporary rehash table.
    pub live_and_temporary_slots: u64,
    pub owners: usize,
    pub loans: usize,
    /// Independent monotonically minted owner, allocation and loan IDs.
    pub generations: u64,
}
impl Limits {
    fn valid(self) -> bool {
        self.table_slots <= MAX_TABLE_SLOTS
            && self.live_and_temporary_slots <= MAX_TOTAL_SLOTS
            && (1..=MAX_OWNERS).contains(&self.owners)
            && self.loans <= MAX_LOANS
            && (1..=MAX_GENERATIONS).contains(&self.generations)
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    UnknownPlace,
    OccupiedPlace,
    Permission,
    MissingResponse,
    /// Model horizon only, never OOM or successful ordinary execution.
    OutsideProfile,
    StaleCursor,
    Invariant,
}
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Entry {
    pub occupied: bool,
    pub key: u64,
    pub value: u64,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Put {
    Inserted { slot: usize },
    Replaced { slot: usize, previous: u64 },
    Full { key: u64, value: u64 },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Growth {
    AlreadySufficient,
    CapacityOverflow,
    AllocationDenied,
    Grown,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GrowthResult {
    pub outcome: Growth,
    pub consumed: bool,
}
/// Copied observations convey no authority. No API installs a snapshot as
/// a live owner or manufactures an active allocation/loan identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwnerSnapshot {
    pub place: Place,
    pub identity: u64,
    pub backing: Option<u64>,
    pub revision: u64,
    pub initialized: Vec<Entry>,
    pub len: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LoanSnapshot {
    pub id: u64,
    pub holder: Place,
    pub lender: Place,
    pub identity: u64,
    pub mode: LoanMode,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Snapshot {
    pub owners: Vec<OwnerSnapshot>,
    pub loans: Vec<LoanSnapshot>,
    pub retired_owners: Vec<u64>,
    pub retired_backings: Vec<u64>,
    pub ended_loans: Vec<u64>,
    pub next_owner: u64,
    pub next_backing: u64,
    pub next_loan: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Table {
    id: u64,
    backing: Option<u64>,
    revision: u64,
    // All slots contain a valid bool tag and initialized Copy lanes. Vacant
    // lanes may be stale but are not members and cannot be returned by lookup.
    slots: Vec<Entry>,
    len: usize,
}
impl Table {
    fn capacity(&self) -> u64 {
        self.slots.len() as u64
    }
    fn snapshot(&self, place: Place) -> OwnerSnapshot {
        OwnerSnapshot {
            place,
            identity: self.id,
            backing: self.backing,
            revision: self.revision,
            initialized: self.slots.clone(),
            len: self.len,
        }
    }
    fn empty(id: u64) -> Self {
        Self {
            id,
            backing: None,
            revision: 0,
            slots: vec![],
            len: 0,
        }
    }
    fn members(&self) -> Result<BTreeMap<u64, u64>, Error> {
        let mut entries = BTreeMap::new();
        for entry in self.slots.iter().filter(|e| e.occupied) {
            if entries.insert(entry.key, entry.value).is_some() {
                return Err(Error::Invariant);
            }
        }
        if entries.len() != self.len {
            return Err(Error::Invariant);
        }
        Ok(entries)
    }
    fn check(&self, limits: Limits) -> Result<(), Error> {
        if self.capacity() > limits.table_slots
            || self.capacity().checked_mul(ENTRY_BYTES).is_none()
            || self.slots.is_empty() != self.backing.is_none()
        {
            return Err(Error::Invariant);
        }
        self.members()?;
        Ok(())
    }
    fn position(&self, key: u64) -> Option<usize> {
        self.slots.iter().position(|e| e.occupied && e.key == key)
    }
    fn vacancy(&self, key: u64) -> Option<usize> {
        let n = self.slots.len();
        if n == 0 {
            return None;
        }
        let home = (key % n as u64) as usize;
        (home..n).chain(0..home).find(|&i| !self.slots[i].occupied)
    }
    fn bump(&mut self) -> Result<(), Error> {
        self.revision = self.revision.checked_add(1).ok_or(Error::OutsideProfile)?;
        Ok(())
    }
    /// No implicit allocation. Replacing a key is permitted even if full.
    fn put(&mut self, key: u64, value: u64) -> Result<Put, Error> {
        if let Some(slot) = self.position(key) {
            let previous = self.slots[slot].value;
            self.bump()?;
            self.slots[slot].value = value;
            return Ok(Put::Replaced { slot, previous });
        }
        let Some(slot) = self.vacancy(key) else {
            return Ok(Put::Full { key, value });
        };
        self.bump()?;
        self.slots[slot] = Entry {
            occupied: true,
            key,
            value,
        };
        self.len += 1;
        Ok(Put::Inserted { slot })
    }
    fn remove(&mut self, key: u64) -> Result<Option<u64>, Error> {
        let Some(slot) = self.position(key) else {
            return Ok(None);
        };
        let previous = self.slots[slot].value;
        self.bump()?;
        self.slots[slot].occupied = false;
        self.len -= 1;
        Ok(Some(previous))
    }
}
#[derive(Clone, Debug)]
struct Loan {
    id: u64,
    lender: Place,
    identity: u64,
    mode: LoanMode,
    // Shared borrowed contents and backing are immutable until this exact
    // loan ends. Exclusive loans may mutate while preserving owner identity.
    frozen: Option<Table>,
}

// State can be copied only internally as mathematical transaction scratch.
// A Store is not Clone and there is no public constructor from observations.
#[derive(Clone, Debug)]
struct State {
    limits: Limits,
    owners: BTreeMap<Place, Table>,
    loans: BTreeMap<Place, Loan>,
    retired_owners: BTreeSet<u64>,
    retired_backings: BTreeSet<u64>,
    ended_loans: BTreeSet<u64>,
    next_owner: u64,
    next_backing: u64,
    next_loan: u64,
}
impl State {
    fn total_slots(&self) -> Result<u64, Error> {
        self.owners.values().try_fold(0u64, |sum, table| {
            sum.checked_add(table.capacity()).ok_or(Error::Invariant)
        })
    }
    fn vacant(&self, place: Place) -> bool {
        !self.owners.contains_key(&place) && !self.loans.contains_key(&place)
    }
    fn borrowed(&self, lender: Place) -> bool {
        self.loans.values().any(|l| l.lender == lender)
    }
    fn live(&self, place: Place, write: bool) -> Result<Place, Error> {
        if let Some(loan) = self.loans.get(&place) {
            if write && loan.mode != LoanMode::Exclusive {
                return Err(Error::Permission);
            }
            let table = self.owners.get(&loan.lender).ok_or(Error::Invariant)?;
            if table.id != loan.identity {
                return Err(Error::Invariant);
            }
            return Ok(loan.lender);
        }
        if !self.owners.contains_key(&place) {
            return Err(Error::UnknownPlace);
        }
        // Conservative scoped whole-table model: direct lender use is
        // suspended even during shared loans. No forwarding/reborrow.
        if self.borrowed(place) {
            return Err(Error::Permission);
        }
        Ok(place)
    }
    fn direct(&self, place: Place) -> Result<(), Error> {
        if self.loans.contains_key(&place) || self.borrowed(place) {
            return Err(Error::Permission);
        }
        if !self.owners.contains_key(&place) {
            return Err(Error::UnknownPlace);
        }
        Ok(())
    }
    fn mint(frontier: &mut u64, limits: Limits) -> Result<u64, Error> {
        if *frontier >= limits.generations {
            return Err(Error::OutsideProfile);
        }
        let id = *frontier;
        *frontier += 1;
        Ok(id)
    }
    fn check_ids(
        mut all: BTreeSet<u64>,
        live: impl Iterator<Item = u64>,
        next: u64,
    ) -> Result<(), Error> {
        for id in live {
            if !all.insert(id) {
                return Err(Error::Invariant);
            }
        }
        if all.len() as u64 != next || all.iter().any(|&id| id >= next) {
            return Err(Error::Invariant);
        }
        Ok(())
    }
    fn check(&self) -> Result<(), Error> {
        if !self.limits.valid()
            || self.owners.len() > self.limits.owners
            || self.loans.len() > self.limits.loans
            || self.total_slots()? > self.limits.live_and_temporary_slots
            || [self.next_owner, self.next_backing, self.next_loan]
                .into_iter()
                .any(|n| n > self.limits.generations)
        {
            return Err(Error::Invariant);
        }
        Self::check_ids(
            self.retired_owners.clone(),
            self.owners.values().map(|t| t.id),
            self.next_owner,
        )?;
        Self::check_ids(
            self.retired_backings.clone(),
            self.owners.values().filter_map(|t| t.backing),
            self.next_backing,
        )?;
        Self::check_ids(
            self.ended_loans.clone(),
            self.loans.values().map(|l| l.id),
            self.next_loan,
        )?;
        for table in self.owners.values() {
            table.check(self.limits)?;
        }
        for (&holder, loan) in &self.loans {
            let table = self.owners.get(&loan.lender).ok_or(Error::Invariant)?;
            if self.owners.contains_key(&holder)
                || holder == loan.lender
                || table.id != loan.identity
                || (loan.mode == LoanMode::Shared && loan.frozen.as_ref() != Some(table))
                || (loan.mode == LoanMode::Exclusive
                    && (loan.frozen.is_some()
                        || self
                            .loans
                            .values()
                            .filter(|l| l.lender == loan.lender)
                            .count()
                            != 1))
            {
                return Err(Error::Invariant);
            }
        }
        Ok(())
    }
    fn snapshot(&self) -> Snapshot {
        Snapshot {
            owners: self
                .owners
                .iter()
                .map(|(&place, t)| t.snapshot(place))
                .collect(),
            loans: self
                .loans
                .iter()
                .map(|(&holder, l)| LoanSnapshot {
                    id: l.id,
                    holder,
                    lender: l.lender,
                    identity: l.identity,
                    mode: l.mode,
                })
                .collect(),
            retired_owners: self.retired_owners.iter().copied().collect(),
            retired_backings: self.retired_backings.iter().copied().collect(),
            ended_loans: self.ended_loans.iter().copied().collect(),
            next_owner: self.next_owner,
            next_backing: self.next_backing,
            next_loan: self.next_loan,
        }
    }
}

/// Stable read-only cursor, valid only during the specific shared loan that
/// created it, in the same store. The private active loan ID prevents
/// re-use after end/reborrow; a store-instance token excludes equal local
/// numeric identities from independent stores.
#[derive(Debug)]
pub struct Cursor {
    instance: Arc<()>,
    holder: Place,
    loan_id: u64,
    identity: u64,
    revision: u64,
    next: usize,
}
/// Mathematical map owner store; no native authority or allocator object.
#[derive(Debug)]
pub struct Store {
    // Host-only opaque model instance identity, outside transaction scratch.
    // Arc pointer identity (not equality of unit contents) binds cursors.
    // A surviving cursor keeps the token alive even if its store is dropped.
    instance: Arc<()>,
    state: State,
}
impl Store {
    pub fn new(limits: Limits) -> Result<Self, Error> {
        if !limits.valid() {
            return Err(Error::OutsideProfile);
        }
        Ok(Self {
            instance: Arc::new(()),
            state: State {
                limits,
                owners: BTreeMap::new(),
                loans: BTreeMap::new(),
                retired_owners: BTreeSet::new(),
                retired_backings: BTreeSet::new(),
                ended_loans: BTreeSet::new(),
                next_owner: 0,
                next_backing: 0,
                next_loan: 0,
            },
        })
    }
    pub fn snapshot(&self) -> Snapshot {
        self.state.snapshot()
    }
    pub fn check(&self) -> Result<(), Error> {
        self.state.check()
    }
    // Commit mathematical scratch only after all invariants pass. Every
    // rejected transition leaves the complete old domain state intact.
    fn transaction<T>(
        &mut self,
        f: impl FnOnce(&mut State) -> Result<T, Error>,
    ) -> Result<T, Error> {
        self.state.check()?;
        let mut proposed = self.state.clone();
        let value = f(&mut proposed)?;
        proposed.check()?;
        self.state = proposed;
        Ok(value)
    }
    pub fn create(&mut self, place: Place) -> Result<u64, Error> {
        self.transaction(|s| {
            if !s.vacant(place) {
                return Err(Error::OccupiedPlace);
            }
            if s.owners.len() >= s.limits.owners {
                return Err(Error::OutsideProfile);
            }
            let id = State::mint(&mut s.next_owner, s.limits)?;
            s.owners.insert(place, Table::empty(id));
            Ok(id)
        })
    }
    pub fn move_owner(&mut self, from: Place, to: Place) -> Result<(), Error> {
        self.transaction(|s| {
            s.direct(from)?;
            if !s.vacant(to) {
                return Err(Error::OccupiedPlace);
            }
            let table = s.owners.remove(&from).ok_or(Error::Invariant)?;
            s.owners.insert(to, table);
            Ok(())
        })
    }
    pub fn drop_owner(&mut self, place: Place) -> Result<(), Error> {
        self.transaction(|s| {
            s.direct(place)?;
            let table = s.owners.remove(&place).ok_or(Error::Invariant)?;
            if !s.retired_owners.insert(table.id)
                || table
                    .backing
                    .is_some_and(|id| !s.retired_backings.insert(id))
            {
                return Err(Error::Invariant);
            }
            Ok(())
        })
    }
    pub fn borrow(&mut self, lender: Place, holder: Place, mode: LoanMode) -> Result<u64, Error> {
        self.transaction(|s| {
            if s.loans.contains_key(&lender) {
                return Err(Error::Permission);
            }
            let table = s.owners.get(&lender).ok_or(Error::UnknownPlace)?;
            if !s.vacant(holder) {
                return Err(Error::OccupiedPlace);
            }
            if s.loans.len() >= s.limits.loans {
                return Err(Error::OutsideProfile);
            }
            if s.loans.values().any(|l| {
                l.lender == lender && (mode == LoanMode::Exclusive || l.mode == LoanMode::Exclusive)
            }) {
                return Err(Error::Permission);
            }
            let id = State::mint(&mut s.next_loan, s.limits)?;
            s.loans.insert(
                holder,
                Loan {
                    id,
                    lender,
                    identity: table.id,
                    mode,
                    frozen: (mode == LoanMode::Shared).then(|| table.clone()),
                },
            );
            Ok(id)
        })
    }
    pub fn end_loan(&mut self, holder: Place) -> Result<(), Error> {
        self.transaction(|s| {
            let loan = s.loans.remove(&holder).ok_or(Error::UnknownPlace)?;
            // Pre-transition check has already enforced exact shared contents.
            if !s.ended_loans.insert(loan.id) {
                return Err(Error::Invariant);
            }
            Ok(())
        })
    }
    pub fn get(&self, place: Place, key: u64) -> Result<Option<u64>, Error> {
        self.state.check()?;
        let lender = self.state.live(place, false)?;
        let table = &self.state.owners[&lender];
        Ok(table.position(key).map(|i| table.slots[i].value))
    }
    pub fn put(&mut self, place: Place, key: u64, value: u64) -> Result<Put, Error> {
        self.transaction(|s| {
            let lender = s.live(place, true)?;
            s.owners
                .get_mut(&lender)
                .ok_or(Error::Invariant)?
                .put(key, value)
        })
    }
    pub fn remove(&mut self, place: Place, key: u64) -> Result<Option<u64>, Error> {
        self.transaction(|s| {
            let lender = s.live(place, true)?;
            s.owners
                .get_mut(&lender)
                .ok_or(Error::Invariant)?
                .remove(key)
        })
    }
    /// Reserve a requested absolute slot capacity. Old backing remains live
    /// until a full rehash succeeds. A missing response is inconclusive; a
    /// modeled limit is not an allocation denial, and overflow precedes it.
    pub fn try_reserve(
        &mut self,
        place: Place,
        requested: u64,
        response: Option<ReserveResponse>,
    ) -> Result<GrowthResult, Error> {
        self.transaction(|s| {
            let lender = s.live(place, true)?;
            let old = s.owners.get(&lender).ok_or(Error::Invariant)?;
            let result = |outcome, consumed| Ok(GrowthResult { outcome, consumed });
            if requested <= old.capacity() {
                return result(Growth::AlreadySufficient, false);
            }
            if requested.checked_mul(ENTRY_BYTES).is_none() {
                return result(Growth::CapacityOverflow, false);
            }
            if requested > s.limits.table_slots
                || s.total_slots()?
                    .checked_add(requested)
                    .is_none_or(|n| n > s.limits.live_and_temporary_slots)
                || s.next_backing >= s.limits.generations
            {
                return Err(Error::OutsideProfile);
            }
            match response.ok_or(Error::MissingResponse)? {
                ReserveResponse::Denied => return result(Growth::AllocationDenied, true),
                ReserveResponse::Available => (),
            }
            let old_members = old.members()?;
            let new_backing = State::mint(&mut s.next_backing, s.limits)?;
            let n = usize::try_from(requested).map_err(|_| Error::OutsideProfile)?;
            // All temporary lanes initialized before placement. This does
            // not call a modeled physical allocator. It is an abstract table.
            let mut next = Table {
                id: old.id,
                backing: Some(new_backing),
                revision: old.revision,
                slots: vec![Entry::default(); n],
                len: 0,
            };
            for entry in old.slots.iter().filter(|e| e.occupied) {
                let slot = next.vacancy(entry.key).ok_or(Error::Invariant)?;
                next.slots[slot] = *entry;
                next.len += 1;
            }
            next.bump()?;
            if next.members() != Ok(old_members) || next.len != old.len {
                return Err(Error::Invariant);
            }
            next.check(s.limits)?;
            if old.backing.is_some_and(|id| !s.retired_backings.insert(id)) {
                return Err(Error::Invariant);
            }
            s.owners.insert(lender, next);
            result(Growth::Grown, true)
        })
    }
    pub fn cursor(&self, holder: Place) -> Result<Cursor, Error> {
        self.state.check()?;
        let loan = self.state.loans.get(&holder).ok_or(Error::Permission)?;
        if loan.mode != LoanMode::Shared {
            return Err(Error::Permission);
        }
        let table = self
            .state
            .owners
            .get(&loan.lender)
            .ok_or(Error::Invariant)?;
        Ok(Cursor {
            instance: Arc::clone(&self.instance),
            holder,
            loan_id: loan.id,
            identity: table.id,
            revision: table.revision,
            next: 0,
        })
    }
    pub fn next(&self, cursor: &mut Cursor) -> Result<Option<(u64, u64)>, Error> {
        if !Arc::ptr_eq(&self.instance, &cursor.instance) {
            return Err(Error::StaleCursor);
        }
        self.state.check()?;
        let loan = self
            .state
            .loans
            .get(&cursor.holder)
            .ok_or(Error::StaleCursor)?;
        if loan.id != cursor.loan_id
            || loan.mode != LoanMode::Shared
            || loan.identity != cursor.identity
        {
            return Err(Error::StaleCursor);
        }
        let table = self
            .state
            .owners
            .get(&loan.lender)
            .ok_or(Error::Invariant)?;
        if table.id != cursor.identity
            || table.revision != cursor.revision
            || cursor.next > table.slots.len()
        {
            return Err(Error::StaleCursor);
        }
        if let Some((i, entry)) = table
            .slots
            .iter()
            .enumerate()
            .skip(cursor.next)
            .find(|(_, e)| e.occupied)
        {
            cursor.next = i + 1;
            Ok(Some((entry.key, entry.value)))
        } else {
            cursor.next = table.slots.len();
            Ok(None)
        }
    }
}
