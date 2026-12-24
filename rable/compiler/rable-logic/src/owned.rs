//! Replay of finite owned-buffer *shape* obligations for future MIR operations.
//! Starts from the empty heap. Does not certify payloads, native pointers, or
//! control flow; no result of this module is a program admission token.
use std::collections::BTreeMap;

#[path = "owned_bounds.rs"]
pub mod bounds;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Allocation(pub u64);
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Place(pub u32);
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Ticket(pub u64);

/// Distinct scalar kinds must not be interchanged even for equal widths.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Element {
    Bool,
    I8,
    U8,
    I16,
    U16,
    I32,
    U32,
    I64,
    U64,
}

impl Element {
    fn width(self) -> u64 {
        match self {
            Self::Bool | Self::I8 | Self::U8 => 1,
            Self::I16 | Self::U16 => 2,
            Self::I32 | Self::U32 => 4,
            Self::I64 | Self::U64 => 8,
        }
    }

    fn fits(self, capacity: u64) -> bool {
        // Fixed x86-64 layout, independent of the checker's host usize.
        capacity <= (i64::MAX as u64) / self.width()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Shared,
    Exclusive,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub lo: u64,
    pub hi: u64,
}

impl Span {
    fn overlaps(self, rhs: Self) -> bool {
        self.lo.max(rhs.lo) < self.hi.min(rhs.hi)
    }

    fn contains(self, index: u64) -> bool {
        self.lo <= index && index < self.hi
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Loan {
    pub span: Span,
    pub mode: Mode,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Via {
    Owner(Place),
    Loan(Ticket),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Buffer {
    pub owner: Place,
    pub element: Element,
    pub initialized: u64,
    pub capacity: u64,
    pub loans: BTreeMap<Ticket, Loan>,
}

/// Monotone logical freshness counters, never native addresses. A trace uses
/// the first issued IDs 0, 1, ... (a producer using another convention must
/// consistently rename identities). Empty buffers are live identities too.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Shape {
    pub next_alloc: u64,
    pub next_loan: u64,
    pub buffers: BTreeMap<Allocation, Buffer>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Success,
    AllocationFailure,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Allocate {
        owner: Place,
        element: Element,
        capacity: u64,
        outcome: Outcome,
    },
    Grow {
        id: Allocation,
        owner: Place,
        capacity: u64,
        outcome: Outcome,
    },
    Move {
        id: Allocation,
        from: Place,
        to: Place,
    },
    Release {
        id: Allocation,
        owner: Place,
    },
    Borrow {
        id: Allocation,
        owner: Place,
        loan: Loan,
    },
    End {
        id: Allocation,
        ticket: Ticket,
    },
    Append {
        element: Element,
        id: Allocation,
        owner: Place,
    },
    /// An element index relative to the selected owner or loan, not a byte offset.
    Access {
        element: Element,
        id: Allocation,
        via: Via,
        index: u64,
        write: bool,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    StaleAllocation,
    StaleLoan,
    WrongOwner,
    WrongElement,
    OccupiedPlace,
    LiveLoan,
    LoanConflict,
    Bounds,
    Layout,
    Shrink,
    NoGrowth,
    Freshness,
    PostState,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// This concrete observation contradicts the contract at this step.
    Refuted { step: usize, violation: Violation },
    /// The replay budget was exhausted; no conclusion, including success.
    Unknown { step: usize },
}

impl Shape {
    fn owned(&mut self, id: Allocation, owner: Place) -> Result<&mut Buffer, Violation> {
        let b = self
            .buffers
            .get_mut(&id)
            .ok_or(Violation::StaleAllocation)?;
        if b.owner != owner {
            return Err(Violation::WrongOwner);
        }
        Ok(b)
    }

    fn vacant(&self, p: Place) -> Result<(), Violation> {
        if self.buffers.values().any(|b| b.owner == p) {
            return Err(Violation::OccupiedPlace);
        }
        Ok(())
    }

    fn apply(&mut self, op: Op) -> Result<(), Violation> {
        match op {
            Op::Allocate {
                owner,
                element,
                capacity,
                outcome,
            } => {
                self.vacant(owner)?;
                if !element.fits(capacity) {
                    return Err(Violation::Layout);
                }
                if capacity == 0 && outcome == Outcome::AllocationFailure {
                    return Err(Violation::NoGrowth);
                }
                if outcome == Outcome::Success {
                    let id = Allocation(self.next_alloc);
                    self.next_alloc = self.next_alloc.checked_add(1).ok_or(Violation::Freshness)?;
                    self.buffers.insert(
                        id,
                        Buffer {
                            owner,
                            element,
                            initialized: 0,
                            capacity,
                            loans: BTreeMap::new(),
                        },
                    );
                }
            }
            Op::Grow {
                id,
                owner,
                capacity,
                outcome,
            } => {
                let b = self.owned(id, owner)?;
                b.unborrowed()?;
                if capacity < b.capacity {
                    return Err(Violation::Shrink);
                }
                if !b.element.fits(capacity) {
                    return Err(Violation::Layout);
                }
                if capacity == b.capacity && outcome == Outcome::AllocationFailure {
                    return Err(Violation::NoGrowth);
                }
                if outcome == Outcome::Success {
                    b.capacity = capacity;
                }
            }
            Op::Move { id, from, to } => {
                self.vacant(to)?;
                let b = self.owned(id, from)?;
                b.unborrowed()?;
                b.owner = to;
            }
            Op::Release { id, owner } => {
                self.owned(id, owner)?.unborrowed()?;
                self.buffers.remove(&id);
            }
            Op::Borrow { id, owner, loan } => {
                let ticket = Ticket(self.next_loan);
                let b = self.owned(id, owner)?;
                if loan.span.lo > loan.span.hi || loan.span.hi > b.initialized {
                    return Err(Violation::Bounds);
                }
                if b.loans.values().any(|other| {
                    other.span.overlaps(loan.span)
                        && (other.mode == Mode::Exclusive || loan.mode == Mode::Exclusive)
                }) {
                    return Err(Violation::LoanConflict);
                }
                b.loans.insert(ticket, loan);
                self.next_loan = self.next_loan.checked_add(1).ok_or(Violation::Freshness)?;
            }
            Op::End { id, ticket } => {
                self.buffers
                    .get_mut(&id)
                    .ok_or(Violation::StaleAllocation)?
                    .loans
                    .remove(&ticket)
                    .ok_or(Violation::StaleLoan)?;
            }
            Op::Append { id, owner, element } => {
                let b = self.owned(id, owner)?;
                if element != b.element {
                    return Err(Violation::WrongElement);
                }
                b.unborrowed()?;
                if b.initialized >= b.capacity {
                    return Err(Violation::Bounds);
                }
                b.initialized += 1;
            }
            Op::Access {
                element,
                id,
                via,
                index,
                write,
            } => {
                let b = self.buffers.get(&id).ok_or(Violation::StaleAllocation)?;
                if element != b.element {
                    return Err(Violation::WrongElement);
                }
                match via {
                    Via::Owner(place) => {
                        if place != b.owner {
                            return Err(Violation::WrongOwner);
                        }
                        if index >= b.initialized {
                            return Err(Violation::Bounds);
                        }
                        if b.loans.values().any(|loan| {
                            loan.span.contains(index) && (write || loan.mode == Mode::Exclusive)
                        }) {
                            return Err(Violation::LoanConflict);
                        }
                    }
                    Via::Loan(ticket) => {
                        let loan = b.loans.get(&ticket).ok_or(Violation::StaleLoan)?;
                        if index >= loan.span.hi - loan.span.lo {
                            return Err(Violation::Bounds);
                        }
                        if write && loan.mode != Mode::Exclusive {
                            return Err(Violation::LoanConflict);
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

impl Buffer {
    fn unborrowed(&self) -> Result<(), Violation> {
        if self.loans.is_empty() {
            Ok(())
        } else {
            Err(Violation::LiveLoan)
        }
    }
}

/// Check independently predicted shape against each observed post-state,
/// including untouched buffers and freshness counters. An allocation failure
/// checks the *entire* frame. The producer's ability to report a real OOM is
/// external; it cannot use failure to excuse a wrong owner or active loan.
/// The bound limits both time and auxiliary state (at most one new item/step).
pub fn check_trace<'a>(steps: impl IntoIterator<Item = (Op, &'a Shape)>) -> Result<(), Error> {
    let mut predicted = Shape::default();
    for (step, (op, observed)) in steps.into_iter().enumerate() {
        if step >= 1024 {
            return Err(Error::Unknown { step });
        }
        predicted
            .apply(op)
            .map_err(|violation| Error::Refuted { step, violation })?;
        if predicted != *observed {
            return Err(Error::Refuted {
                step,
                violation: Violation::PostState,
            });
        }
    }
    Ok(())
}
