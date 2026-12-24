//! Independent, bounded reference transitions for Stage 1. This is not a MIR
//! instruction set and passing a trace here never authorizes native execution.
use std::collections::BTreeMap;
use std::ops::Range;

/// A place is a variable slot, not a persistent handle to its previous value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Place(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Allocation(u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Loan(u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Element {
    Unit,
    Byte,
    Word,
}

impl Element {
    fn width(self) -> u64 {
        match self {
            Self::Unit => 0,
            Self::Byte => 1,
            Self::Word => 8,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cell {
    Unit,
    Byte(u8),
    Word(u64),
}

impl Cell {
    fn element(self) -> Element {
        match self {
            Self::Unit => Element::Unit,
            Self::Byte(_) => Element::Byte,
            Self::Word(_) => Element::Word,
        }
    }
}

/// A per-trace environment: a per-allocation element bound and a global live
/// byte bound. Neither permits a nonrepresentable target (x86-64) layout.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    pub elements_per_allocation: u64,
    pub bytes: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reservation {
    Available,
    Denied,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Shared,
    Exclusive,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    Owner(Place),
    View(Loan),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Op {
    New(Place, Element, u64, Reservation),
    Grow(Place, u64, Reservation),
    Push(Place, Cell),
    Move(Place, Place),
    Drop(Place),
    Borrow(Place, Range<u64>, Mode),
    End(Loan),
    Read(Access, u64),
    Write(Access, u64, Cell),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    Done,
    Allocated(Allocation),
    Borrowed(Loan),
    Value(Cell),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    NoOwner,
    AliasedOwner,
    Occupied,
    DeadLoan,
    DisallowedBorrow,
    ReadOnly,
    WrongType,
    OutOfBounds,
    Uninitialized,
    Full,
    Shrink,
    LayoutOverflow,
    OutOfMemory,
    /// Interpreter resource exhausted, not a program memory failure.
    IdentityExhausted,
    /// Host scratch allocation exhausted, not a guest reservation outcome.
    ModelMemoryExhausted,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Buffer {
    id: Allocation,
    element: Element,
    capacity: u64,
    initialized: Vec<Cell>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct View {
    owner: Place,
    range: Range<u64>,
    mode: Mode,
}

/// Equality compares all observations *and* future identity supplies. Logical
/// capacity is a number; only successful pushes materialize host values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Memory {
    limits: Limits,
    buffers: BTreeMap<Place, Buffer>,
    loans: BTreeMap<Loan, View>,
    next_allocation: u64,
    next_loan: u64,
}

/// Read-only debugger observation, not an access path for interpreted code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Snapshot<'a> {
    pub id: Allocation,
    pub element: Element,
    pub capacity: u64,
    pub initialized: &'a [Cell],
}

fn overlaps(a: &Range<u64>, b: &Range<u64>) -> bool {
    a.start.max(b.start) < a.end.min(b.end)
}

impl Memory {
    pub fn new(limits: Limits) -> Self {
        Self {
            limits,
            buffers: BTreeMap::new(),
            loans: BTreeMap::new(),
            next_allocation: 0,
            next_loan: 0,
        }
    }

    pub fn observe(&self, place: Place) -> Option<Snapshot<'_>> {
        self.buffers.get(&place).map(|b| Snapshot {
            id: b.id,
            element: b.element,
            capacity: b.capacity,
            initialized: &b.initialized,
        })
    }

    fn owner(&self, place: Place) -> Result<&Buffer, Error> {
        self.buffers.get(&place).ok_or(Error::NoOwner)
    }

    fn unloaned(&self, place: Place) -> Result<(), Error> {
        if self.loans.values().any(|v| v.owner == place) {
            Err(Error::DisallowedBorrow)
        } else {
            Ok(())
        }
    }

    fn vacant(&self, place: Place) -> Result<(), Error> {
        if self.buffers.contains_key(&place) {
            Err(Error::Occupied)
        } else {
            Ok(())
        }
    }

    fn reserve(
        &self,
        kind: Element,
        old: u64,
        new: u64,
        decision: Reservation,
    ) -> Result<(), Error> {
        if new < old {
            return Err(Error::Shrink);
        }
        let size = new
            .checked_mul(kind.width())
            .filter(|n| *n <= i64::MAX as u64)
            .ok_or(Error::LayoutOverflow)?;
        if new > self.limits.elements_per_allocation {
            return Err(Error::OutOfMemory);
        }
        let delta = size - old * kind.width();
        if delta == 0 {
            return Ok(());
        }
        // Induction on successful reservations: used <= limits.bytes.
        let used: u64 = self
            .buffers
            .values()
            .map(|b| b.capacity * b.element.width())
            .sum();
        if decision == Reservation::Denied || delta > self.limits.bytes - used {
            return Err(Error::OutOfMemory);
        }
        Ok(())
    }

    /// Append an explicit external byte observation into already reserved
    /// spare capacity. All validation and fallible model storage reservation
    /// precede the logical mutation. Never grow the logical allocation.
    pub(crate) fn append_bytes(&mut self, place: Place, data: &[u8]) -> Result<(), Error> {
        let b = self.owner(place)?;
        self.unloaned(place)?;
        if b.element != Element::Byte {
            return Err(Error::WrongType);
        }
        let total = b
            .initialized
            .len()
            .checked_add(data.len())
            .ok_or(Error::LayoutOverflow)?;
        if u64::try_from(total).map_err(|_| Error::LayoutOverflow)? > b.capacity {
            return Err(Error::Full);
        }
        let b = self.buffers.get_mut(&place).ok_or(Error::NoOwner)?;
        b.initialized
            .try_reserve_exact(data.len())
            .map_err(|_| Error::ModelMemoryExhausted)?;
        b.initialized.extend(data.iter().copied().map(Cell::Byte));
        Ok(())
    }

    /// Atomically append the entire initialized prefix of another unloaned
    /// same-element owner. This is a private logical helper for the staged
    /// owner frame, not an admitted raw memory instruction. Failed growth or
    /// model scratch allocation cannot expose a partial append.
    pub(crate) fn append(
        &mut self,
        dst: Place,
        src: Place,
        decision: Reservation,
    ) -> Result<(), Error> {
        if dst == src {
            return Err(Error::AliasedOwner);
        }
        let d = self.owner(dst)?;
        let s = self.owner(src)?;
        self.unloaned(dst)?;
        self.unloaned(src)?;
        if d.element != s.element {
            return Err(Error::WrongType);
        }
        let len = d
            .initialized
            .len()
            .checked_add(s.initialized.len())
            .ok_or(Error::LayoutOverflow)?;
        let capacity = d
            .capacity
            .max(u64::try_from(len).map_err(|_| Error::LayoutOverflow)?);
        self.reserve(d.element, d.capacity, capacity, decision)?;
        if s.initialized.is_empty() {
            return Ok(());
        }
        let mut joined = Vec::new();
        joined
            .try_reserve_exact(len)
            .map_err(|_| Error::ModelMemoryExhausted)?;
        joined.extend_from_slice(&d.initialized);
        joined.extend_from_slice(&s.initialized);
        let dst = self.buffers.get_mut(&dst).ok_or(Error::NoOwner)?;
        dst.capacity = capacity;
        dst.initialized = joined;
        Ok(())
    }

    /// Resolve a view-relative or owner-relative index into an initialized
    /// host slot. A view can never outlive a move, resize or drop.
    fn locate(&self, access: Access, index: u64, write: bool) -> Result<(Place, usize), Error> {
        let (place, index) = match access {
            Access::Owner(p) => {
                let b = self.owner(p)?;
                if index >= b.capacity {
                    return Err(Error::OutOfBounds);
                }
                if index >= b.initialized.len() as u64 {
                    return Err(Error::Uninitialized);
                }
                if self.loans.values().any(|v| {
                    v.owner == p && v.range.contains(&index) && (write || v.mode == Mode::Exclusive)
                }) {
                    return Err(Error::DisallowedBorrow);
                }
                (p, index)
            }
            Access::View(id) => {
                let v = self.loans.get(&id).ok_or(Error::DeadLoan)?;
                if write && v.mode != Mode::Exclusive {
                    return Err(Error::ReadOnly);
                }
                if index >= v.range.end - v.range.start {
                    return Err(Error::OutOfBounds);
                }
                (v.owner, v.range.start + index)
            }
        };
        // Restricted to the initialized (usize-length) prefix above or at borrow time.
        Ok((place, index as usize))
    }

    /// One transition. An Err leaves the entire logical state unchanged.
    pub fn step(&mut self, op: &Op) -> Result<Event, Error> {
        match *op {
            Op::New(p, element, capacity, decision) => {
                self.vacant(p)?;
                self.reserve(element, 0, capacity, decision)?;
                let id = Allocation(self.next_allocation);
                self.next_allocation = id.0.checked_add(1).ok_or(Error::IdentityExhausted)?;
                self.buffers.insert(
                    p,
                    Buffer {
                        id,
                        element,
                        capacity,
                        initialized: Vec::new(),
                    },
                );
                Ok(Event::Allocated(id))
            }
            Op::Grow(p, capacity, decision) => {
                let b = self.owner(p)?;
                self.unloaned(p)?;
                self.reserve(b.element, b.capacity, capacity, decision)?;
                self.buffers.get_mut(&p).unwrap().capacity = capacity;
                Ok(Event::Done)
            }
            Op::Push(p, cell) => {
                let b = self.owner(p)?;
                self.unloaned(p)?;
                if cell.element() != b.element {
                    return Err(Error::WrongType);
                }
                if b.initialized.len() as u64 == b.capacity {
                    return Err(Error::Full);
                }
                self.buffers.get_mut(&p).unwrap().initialized.push(cell);
                Ok(Event::Done)
            }
            Op::Move(from, to) => {
                self.owner(from)?;
                self.vacant(to)?;
                self.unloaned(from)?;
                let b = self.buffers.remove(&from).unwrap();
                self.buffers.insert(to, b);
                Ok(Event::Done)
            }
            Op::Drop(p) => {
                self.owner(p)?;
                self.unloaned(p)?;
                self.buffers.remove(&p);
                Ok(Event::Done)
            }
            Op::Borrow(p, ref range, mode) => {
                let b = self.owner(p)?;
                if range.start > range.end || range.end > b.initialized.len() as u64 {
                    return Err(Error::OutOfBounds);
                }
                if self.loans.values().any(|v| {
                    v.owner == p
                        && overlaps(range, &v.range)
                        && (v.mode == Mode::Exclusive || mode == Mode::Exclusive)
                }) {
                    return Err(Error::DisallowedBorrow);
                }
                let id = Loan(self.next_loan);
                self.next_loan = id.0.checked_add(1).ok_or(Error::IdentityExhausted)?;
                self.loans.insert(
                    id,
                    View {
                        owner: p,
                        range: range.clone(),
                        mode,
                    },
                );
                Ok(Event::Borrowed(id))
            }
            Op::End(id) => self
                .loans
                .remove(&id)
                .map(|_| Event::Done)
                .ok_or(Error::DeadLoan),
            Op::Read(access, i) => {
                let (p, i) = self.locate(access, i, false)?;
                Ok(Event::Value(self.buffers[&p].initialized[i]))
            }
            Op::Write(access, i, cell) => {
                let (p, i) = self.locate(access, i, true)?;
                let b = self.buffers.get_mut(&p).unwrap();
                if cell.element() != b.element {
                    return Err(Error::WrongType);
                }
                b.initialized[i] = cell;
                Ok(Event::Done)
            }
        }
    }

    /// Consume at most `fuel` operations, stopping on first fault. Fuel is
    /// external to the program store. Exhaustion is inconclusive, not success.
    pub fn run(&mut self, ops: &[Op], fuel: usize) -> Trace {
        for (index, op) in ops.iter().take(fuel).enumerate() {
            if let Err(error) = self.step(op) {
                return Trace::Stopped { index, error };
            }
        }
        if fuel < ops.len() {
            Trace::FuelExhausted { executed: fuel }
        } else {
            Trace::Complete
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Trace {
    Complete,
    Stopped { index: usize, error: Error },
    FuelExhausted { executed: usize },
}
