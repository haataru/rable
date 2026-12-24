//! Executable specification for the proposed single-owner byte-buffer profile.
//! This is an IR-neutral evaluator, not source/MIR admission or native linkage.
use crate::memory_model::{
    Access, Cell, Element, Error, Event, Limits, Memory, Op, Place, Reservation, Snapshot,
};

pub const CAPACITY_LIMIT: u64 = 1024 * 1024;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReserveOutcome {
    Available,
    /// The host refused a valid reservation, including token/slot exhaustion.
    Denied,
    /// Unexpected failure while replacing an existing mapping; abort.
    ReleaseFailed,
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReleaseOutcome {
    Released,
    Failed,
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VecOp {
    Empty(Place),
    ReserveTo(Place, u64, ReserveOutcome),
    Push(Place, u8),
    Len(Place),
    At(Place, u64),
    Drop(Place, ReleaseOutcome),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Value {
    Unit,
    Bool(bool),
    U8(u8),
    U64(u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    WrongPlace,
    AlreadyOwned,
    NoOwner,
    MissingDrop,
    IndexOutsidePrefix,
    MappingReleaseFailed,
    /// Unreachable on a valid execution of the specified profile.
    ModelMismatch(Error),
    UnexpectedEvent,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Inconclusive {
    Fuel,
    Reservation,
    Release,
    IdentityBudget,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    Fault(Fault),
    Inconclusive(Inconclusive),
}

/// A single owner declaration; it can be reinitialized after a successful
/// drop. Capacity zero is a logical sentinel with no native token or slot.
/// Positive capacity is related to one opaque native token. The underlying
/// logical identity has no numerical correspondence to the token.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ByteVec {
    owner: Place,
    memory: Memory,
}

fn step_error(error: Error) -> Stop {
    match error {
        Error::IdentityExhausted => Stop::Inconclusive(Inconclusive::IdentityBudget),
        Error::NoOwner => Stop::Fault(Fault::NoOwner),
        Error::Occupied => Stop::Fault(Fault::AlreadyOwned),
        error => Stop::Fault(Fault::ModelMismatch(error)),
    }
}

impl ByteVec {
    pub fn new(owner: Place) -> Self {
        Self {
            owner,
            memory: Memory::new(Limits {
                elements_per_allocation: CAPACITY_LIMIT,
                bytes: CAPACITY_LIMIT,
            }),
        }
    }

    /// Debug observation; not a source-level read.
    pub fn observe(&self) -> Option<Snapshot<'_>> {
        self.memory.observe(self.owner)
    }

    fn check(&self, place: Place) -> Result<(), Stop> {
        if place != self.owner {
            return Err(Stop::Fault(Fault::WrongPlace));
        }
        Ok(())
    }

    fn live(&self) -> Result<Snapshot<'_>, Stop> {
        self.observe().ok_or(Stop::Fault(Fault::NoOwner))
    }

    fn done(&mut self, op: Op) -> Result<(), Stop> {
        match self.memory.step(&op).map_err(step_error)? {
            Event::Done => Ok(()),
            _ => Err(Stop::Fault(Fault::UnexpectedEvent)),
        }
    }

    /// One transition. Determinate false results and inconclusive outcomes
    /// preserve the complete logical state, including identity counters.
    /// A fault terminates the trace; a caller must not treat it as a normal
    /// successor. Host decisions are inputs, never inferred from proof status.
    pub fn step(&mut self, op: VecOp) -> Result<Value, Stop> {
        match op {
            VecOp::Empty(p) => {
                self.check(p)?;
                match self
                    .memory
                    .step(&Op::New(p, Element::Byte, 0, Reservation::Available))
                    .map_err(step_error)?
                {
                    Event::Allocated(_) => Ok(Value::Unit),
                    _ => Err(Stop::Fault(Fault::UnexpectedEvent)),
                }
            }
            VecOp::ReserveTo(p, target, outcome) => {
                self.check(p)?;
                let cap = self.live()?.capacity;
                // This higher-level op is an absolute-capacity minimum, not
                // the raw ABI grow (which rejects decreasing capacity).
                if target <= cap {
                    return Ok(Value::Bool(true));
                }
                if target > CAPACITY_LIMIT {
                    return Ok(Value::Bool(false));
                }
                let reservation = match outcome {
                    ReserveOutcome::Available => Reservation::Available,
                    ReserveOutcome::Denied => Reservation::Denied,
                    ReserveOutcome::Unknown => {
                        return Err(Stop::Inconclusive(Inconclusive::Reservation));
                    }
                    ReserveOutcome::ReleaseFailed => {
                        return Err(Stop::Fault(Fault::MappingReleaseFailed));
                    }
                };
                match self.memory.step(&Op::Grow(p, target, reservation)) {
                    Ok(Event::Done) => Ok(Value::Bool(true)),
                    Err(Error::OutOfMemory) => Ok(Value::Bool(false)),
                    Err(error) => Err(step_error(error)),
                    Ok(_) => Err(Stop::Fault(Fault::UnexpectedEvent)),
                }
            }
            VecOp::Push(p, byte) => {
                self.check(p)?;
                match self.memory.step(&Op::Push(p, Cell::Byte(byte))) {
                    Ok(Event::Done) => Ok(Value::Bool(true)),
                    Err(Error::Full) => Ok(Value::Bool(false)),
                    Ok(_) => Err(Stop::Fault(Fault::UnexpectedEvent)),
                    Err(error) => Err(step_error(error)),
                }
            }
            VecOp::Len(p) => {
                self.check(p)?;
                Ok(Value::U64(self.live()?.initialized.len() as u64))
            }
            VecOp::At(p, index) => {
                self.check(p)?;
                match self.memory.step(&Op::Read(Access::Owner(p), index)) {
                    Ok(Event::Value(Cell::Byte(byte))) => Ok(Value::U8(byte)),
                    Err(Error::Uninitialized | Error::OutOfBounds) => {
                        Err(Stop::Fault(Fault::IndexOutsidePrefix))
                    }
                    Err(error) => Err(step_error(error)),
                    Ok(_) => Err(Stop::Fault(Fault::UnexpectedEvent)),
                }
            }
            VecOp::Drop(p, outcome) => {
                self.check(p)?;
                if self.live()?.capacity != 0 {
                    match outcome {
                        ReleaseOutcome::Released => (),
                        ReleaseOutcome::Failed => {
                            return Err(Stop::Fault(Fault::MappingReleaseFailed));
                        }
                        ReleaseOutcome::Unknown => {
                            return Err(Stop::Inconclusive(Inconclusive::Release));
                        }
                    }
                }
                self.done(Op::Drop(p))?;
                Ok(Value::Unit)
            }
        }
    }

    /// A normal return is allowed only after the owner has been consumed.
    pub fn finish(&self) -> Result<(), Stop> {
        if self.observe().is_some() {
            Err(Stop::Fault(Fault::MissingDrop))
        } else {
            Ok(())
        }
    }

    /// Run a finite linear trace before a normal return. A fault or unknown
    /// stops immediately, preserving any earlier successful transitions.
    pub fn run(&mut self, ops: &[VecOp], fuel: usize) -> Result<Vec<Value>, Stop> {
        let mut observations = Vec::new();
        for (i, &op) in ops.iter().enumerate() {
            if i == fuel {
                return Err(Stop::Inconclusive(Inconclusive::Fuel));
            }
            observations.push(self.step(op)?);
        }
        self.finish()?;
        Ok(observations)
    }
}
