//! Executable specification for the bounded byte-buffer owner profile.
//! This is an IR-neutral evaluator, not source/MIR admission or native linkage.
use crate::memory_model::{
    Access, Cell, Element, Error, Event, Limits, Memory, Op, Place, Reservation, Snapshot,
};

pub const CAPACITY_LIMIT: u64 = 1024 * 1024;
pub const OWNER_LIMIT: usize = 4;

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
    Utf8Valid(Place),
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
    OwnerLimit,
    DuplicateOwner,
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
    MemoryBudget,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    Fault(Fault),
    Inconclusive(Inconclusive),
}

/// A bounded set of distinct owner declarations. All owners share one
/// logical allocation identity supply and exact memory store. Each positive
/// capacity corresponds to a distinct opaque native token; an empty sentinel
/// owns no physical slot. The logical ID is not a native token or address.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ByteFrame {
    owners: Vec<Place>,
    memory: Memory,
}

/// Compatibility wrapper for the independent single-declaration profile.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ByteVec {
    owner: Place,
    frame: ByteFrame,
}

fn step_error(error: Error) -> Stop {
    match error {
        Error::IdentityExhausted => Stop::Inconclusive(Inconclusive::IdentityBudget),
        Error::NoOwner => Stop::Fault(Fault::NoOwner),
        Error::Occupied => Stop::Fault(Fault::AlreadyOwned),
        error => Stop::Fault(Fault::ModelMismatch(error)),
    }
}

impl ByteFrame {
    pub fn new(owners: &[Place]) -> Result<Self, Stop> {
        if owners.len() > OWNER_LIMIT {
            return Err(Stop::Fault(Fault::OwnerLimit));
        }
        let mut owners = owners.to_vec();
        owners.sort_unstable();
        if owners.windows(2).any(|p| p[0] == p[1]) {
            return Err(Stop::Fault(Fault::DuplicateOwner));
        }
        let limits = Limits {
            elements_per_allocation: CAPACITY_LIMIT,
            bytes: CAPACITY_LIMIT * owners.len() as u64,
        };
        Ok(Self {
            owners,
            memory: Memory::new(limits),
        })
    }

    /// Debug observation; not a source-level read.
    pub fn observe(&self, place: Place) -> Option<Snapshot<'_>> {
        self.memory.observe(place)
    }

    fn check(&self, place: Place) -> Result<(), Stop> {
        if !self.owners.contains(&place) {
            return Err(Stop::Fault(Fault::WrongPlace));
        }
        Ok(())
    }

    fn live(&self, place: Place) -> Result<Snapshot<'_>, Stop> {
        self.observe(place).ok_or(Stop::Fault(Fault::NoOwner))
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
                let cap = self.live(p)?.capacity;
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
                Ok(Value::U64(self.live(p)?.initialized.len() as u64))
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
            VecOp::Utf8Valid(p) => {
                self.check(p)?;
                let initialized = self.live(p)?.initialized;
                // The independent standard-library decoder sees exactly the
                // initialized prefix, never logical capacity or unused slack.
                // A failed model scratch allocation is inconclusive, not
                // evidence that the program's bytes are ill-formed.
                let mut bytes = Vec::new();
                bytes
                    .try_reserve_exact(initialized.len())
                    .map_err(|_| Stop::Inconclusive(Inconclusive::MemoryBudget))?;
                for &cell in initialized {
                    match cell {
                        Cell::Byte(byte) => bytes.push(byte),
                        _ => return Err(Stop::Fault(Fault::ModelMismatch(Error::WrongType))),
                    }
                }
                Ok(Value::Bool(std::str::from_utf8(&bytes).is_ok()))
            }
            VecOp::Drop(p, outcome) => {
                self.check(p)?;
                if self.live(p)?.capacity != 0 {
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
        if self.owners.iter().any(|&p| self.observe(p).is_some()) {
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

impl ByteVec {
    pub fn new(owner: Place) -> Self {
        Self {
            owner,
            frame: ByteFrame::new(&[owner]).expect("one declaration fits the frame"),
        }
    }
    pub fn observe(&self) -> Option<Snapshot<'_>> {
        self.frame.observe(self.owner)
    }
    pub fn step(&mut self, op: VecOp) -> Result<Value, Stop> {
        self.frame.step(op)
    }
    pub fn finish(&self) -> Result<(), Stop> {
        self.frame.finish()
    }
    pub fn run(&mut self, ops: &[VecOp], fuel: usize) -> Result<Vec<Value>, Stop> {
        self.frame.run(ops, fuel)
    }
}
