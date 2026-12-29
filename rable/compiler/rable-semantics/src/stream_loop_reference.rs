//! Independent, concrete oracle for the first bounded byte-stream loop.
//! The fixed typed pilot is not arbitrary effect CFG admission.
pub use crate::byte_buffer_cfg::ReadOutcome;
use crate::byte_vec::{self, ByteVec, OwnerKind, ReleaseOutcome, ReserveOutcome, Value, VecOp};
use crate::memory_model::{Allocation, Cell, Place};
use rable_mir::stream_loop::{self, PlanError, StreamLoopPlan};

pub const PILOT_MAX: u64 = stream_loop::MAX_READS;
const OWNER: Place = Place(0);

/// Bounds are claims to be checked on the actual finite execution, not assumed
/// to imply a universally valid invariant. The first pilot has one body read
/// per iteration, no writes, and no changing owner declarations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct StreamPlan {
    max_bytes: u64,
    read_bound: u64,
    iteration_bound: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Schedule<'a> {
    pub reserve: ReserveOutcome,
    pub reads: &'a [ReadOutcome],
    pub release: ReleaseOutcome,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReadObservation {
    pub response: ReadOutcome,
    pub status: u8,
    pub byte: u8,
}

impl From<ReadOutcome> for ReadObservation {
    fn from(response: ReadOutcome) -> Self {
        let (status, byte) = match response {
            ReadOutcome::Byte(byte) => (0, byte),
            ReadOutcome::Eof => (1, 0),
            ReadOutcome::Error => (2, 0),
        };
        Self {
            response,
            status,
            byte,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exit {
    BoundReached,
    Eof,
    ReadError,
    AllocationDenied,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cutpoint {
    Header,
    Exit(Exit),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Checkpoint {
    pub point: Cutpoint,
    pub reads: u64,
    pub iterations: u64,
    pub len: u64,
    pub capacity: u64,
}

/// Ghost observation of the exact last live representation, also available on
/// ordinary return after cleanup. It is not a surviving source-level owner.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Prefix {
    pub allocation: Allocation,
    pub capacity: u64,
    pub bytes: Vec<u8>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    ReadBound,
    IterationBound,
    Invariant(Cutpoint),
    UnexpectedFull,
    UnexpectedValue,
    Memory(byte_vec::Fault),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Incomplete {
    Fuel,
    MissingReadResponse,
    Memory(byte_vec::Inconclusive),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Completion {
    Returned(Exit),
    Fault(Fault),
    Incomplete(Incomplete),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rejected {
    TypedPlan(PlanError),
    OutsidePilot,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub completion: Completion,
    /// All modeled completed read requests, including EOF and error. The
    /// absent response of an incomplete schedule is never invented as EOF.
    pub reads: Vec<ReadObservation>,
    pub iterations: u64,
    pub checkpoints: Vec<Checkpoint>,
    pub prefix: Option<Prefix>,
    pub owner_live: bool,
    pub fuel_used: u64,
}

impl Report {
    pub fn returned_length(&self) -> Option<u64> {
        match self.completion {
            Completion::Returned(_) => self.prefix.as_ref().map(|p| p.bytes.len() as u64),
            _ => None,
        }
    }
}

impl From<byte_vec::Stop> for Completion {
    fn from(stop: byte_vec::Stop) -> Self {
        match stop {
            byte_vec::Stop::Fault(f) => Self::Fault(Fault::Memory(f)),
            byte_vec::Stop::Inconclusive(i) => Self::Incomplete(Incomplete::Memory(i)),
        }
    }
}

type Progress<T> = Result<T, Completion>;

/// Opt-in source observations. The owner is sampled from ByteVec at the
/// transition itself, never reconstructed from the response transcript.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OwnerBoundary {
    Empty,
    Header {
        rank: u64,
    },
    Reserved {
        granted: bool,
    },
    /// A one-byte read request, before consulting its prescribed response.
    Request {
        index: u64,
    },
    Missing {
        index: u64,
    },
    /// A completed scalar read has not pushed or modified the owner yet.
    Read {
        index: u64,
        reply: ReadObservation,
    },
    Pushed {
        index: u64,
        byte: u8,
    },
    BeforeRelease(Exit),
    Released,
}

/// The borrowed snapshot lives only during the callback. A consumer that
/// retains observations chooses its own storage bound. No visitor is called
/// by the ordinary reference API.
pub type OwnerVisitor<'a> = dyn FnMut(OwnerBoundary, Option<&Prefix>) + 'a;

struct Machine<'a> {
    visitor: Option<&'a mut OwnerVisitor<'a>>,
    plan: StreamPlan,
    buffer: ByteVec,
    reads: Vec<ReadObservation>,
    iterations: u64,
    checkpoints: Vec<Checkpoint>,
    owner_id: Option<Allocation>,
    fuel: u64,
    used: u64,
    before_drop: Option<Prefix>,
}

impl Machine<'_> {
    fn observe_owner(&mut self, point: OwnerBoundary) {
        if self.visitor.is_some() {
            let state = self.snapshot();
            if let Some(visit) = self.visitor.as_mut() {
                visit(point, state.as_ref());
            }
        }
    }

    fn charge(&mut self) -> Progress<()> {
        if self.used == self.fuel {
            return Err(Completion::Incomplete(Incomplete::Fuel));
        }
        self.used += 1;
        Ok(())
    }

    fn op(&mut self, op: VecOp) -> Progress<Value> {
        self.charge()?;
        self.buffer.step(op).map_err(Completion::from)
    }

    fn unit(&mut self, op: VecOp) -> Progress<()> {
        if self.op(op)? != Value::Unit {
            return Err(Completion::Fault(Fault::UnexpectedValue));
        }
        Ok(())
    }

    fn boolean(&mut self, op: VecOp) -> Progress<bool> {
        match self.op(op)? {
            Value::Bool(result) => Ok(result),
            _ => Err(Completion::Fault(Fault::UnexpectedValue)),
        }
    }

    fn snapshot(&self) -> Option<Prefix> {
        let state = self.buffer.observe()?;
        let bytes = state
            .initialized
            .iter()
            .map(|c| match *c {
                Cell::Byte(b) => Some(b),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Prefix {
            allocation: state.id,
            capacity: state.capacity,
            bytes,
        })
    }

    /// Check the concrete canonical invariant, independently reconstructing
    /// the exact successful prefix from the immutable read transcript. The
    /// pilot's N<=64 bounds the full relation check per cutpoint.
    fn check(&mut self, point: Cutpoint) -> Progress<()> {
        self.charge()?;
        let fault = Completion::Fault(Fault::Invariant(point));
        let state = self.snapshot().ok_or(fault)?;
        let attempts = self.reads.len() as u64;
        let len = state.bytes.len() as u64;
        let exact = self
            .reads
            .iter()
            .filter_map(|r| match r.response {
                ReadOutcome::Byte(b) => Some(b),
                ReadOutcome::Eof | ReadOutcome::Error => None,
            })
            .eq(state.bytes.iter().copied());
        if self.buffer.kind() != Some(OwnerKind::Bytes)
            || self.owner_id != Some(state.allocation)
            || attempts != self.iterations
            || attempts > self.plan.read_bound
            || self.iterations > self.plan.iteration_bound
            || !exact
            || self
                .reads
                .iter()
                .any(|r| *r != ReadObservation::from(r.response))
        {
            return Err(fault);
        }
        let normal_prefix = state.capacity == self.plan.max_bytes && len <= self.plan.max_bytes;
        let all_success = self
            .reads
            .iter()
            .all(|r| matches!(r.response, ReadOutcome::Byte(_)));
        let good = match point {
            Cutpoint::Header => normal_prefix && all_success && attempts == len,
            Cutpoint::Exit(Exit::BoundReached) => {
                normal_prefix && all_success && attempts == len && len == self.plan.max_bytes
            }
            Cutpoint::Exit(Exit::Eof) | Cutpoint::Exit(Exit::ReadError) => {
                let terminal = match point {
                    Cutpoint::Exit(Exit::Eof) => ReadOutcome::Eof,
                    _ => ReadOutcome::Error,
                };
                normal_prefix
                    && attempts == len + 1
                    && attempts <= self.plan.max_bytes
                    && self.reads.last().is_some_and(|r| r.response == terminal)
                    && self.reads[..self.reads.len() - 1]
                        .iter()
                        .all(|r| matches!(r.response, ReadOutcome::Byte(_)))
            }
            // Failed positive reservation lies outside the loop invariant,
            // but still must preserve the initial empty owner and counters.
            Cutpoint::Exit(Exit::AllocationDenied) => {
                self.plan.max_bytes > 0 && state.capacity == 0 && len == 0 && attempts == 0
            }
        };
        if !good {
            return Err(fault);
        }
        if point == Cutpoint::Header
            && let Some(visit) = self.visitor.as_mut()
        {
            visit(
                OwnerBoundary::Header {
                    rank: self.plan.max_bytes - attempts,
                },
                Some(&state),
            );
        }
        self.checkpoints.push(Checkpoint {
            point,
            reads: attempts,
            iterations: self.iterations,
            len,
            capacity: state.capacity,
        });
        Ok(())
    }

    fn execute(&mut self, schedule: Schedule<'_>) -> Progress<Exit> {
        self.unit(VecOp::Empty(OWNER))?;
        self.owner_id = self.buffer.observe().map(|s| s.id);
        self.observe_owner(OwnerBoundary::Empty);
        let reserved = self.boolean(VecOp::ReserveTo(
            OWNER,
            self.plan.max_bytes,
            schedule.reserve,
        ))?;
        self.observe_owner(OwnerBoundary::Reserved { granted: reserved });
        let exit = if !reserved {
            Exit::AllocationDenied
        } else {
            loop {
                self.check(Cutpoint::Header)?;
                // Guard is based on attempted reads. At a continuing header
                // the invariant equates this with initialized length.
                if self.iterations == self.plan.max_bytes {
                    break Exit::BoundReached;
                }
                if self.iterations >= self.plan.iteration_bound {
                    return Err(Completion::Fault(Fault::IterationBound));
                }
                let index = self.reads.len();
                if index as u64 >= self.plan.read_bound {
                    return Err(Completion::Fault(Fault::ReadBound));
                }
                self.charge()?;
                // No actual read occurs: missing prescribed normal response
                // means the next concrete transition is not known.
                let index = index as u64;
                self.observe_owner(OwnerBoundary::Request { index });
                let Some(&response) = schedule.reads.get(index as usize) else {
                    self.observe_owner(OwnerBoundary::Missing { index });
                    return Err(Completion::Incomplete(Incomplete::MissingReadResponse));
                };
                let reply = ReadObservation::from(response);
                self.reads.push(reply);
                self.observe_owner(OwnerBoundary::Read { index, reply });
                self.iterations += 1;
                match response {
                    ReadOutcome::Byte(byte) => {
                        if !self.boolean(VecOp::Push(OWNER, byte))? {
                            return Err(Completion::Fault(Fault::UnexpectedFull));
                        }
                        self.observe_owner(OwnerBoundary::Pushed { index, byte });
                    }
                    ReadOutcome::Eof => break Exit::Eof,
                    ReadOutcome::Error => break Exit::ReadError,
                }
            }
        };
        self.check(Cutpoint::Exit(exit))?;
        self.before_drop = self.snapshot();
        self.observe_owner(OwnerBoundary::BeforeRelease(exit));
        self.unit(VecOp::Drop(OWNER, schedule.release))?;
        self.observe_owner(OwnerBoundary::Released);
        self.buffer.finish().map_err(Completion::from)?;
        Ok(exit)
    }
}

/// Evaluate one prescribed finite response trace. Model fuel charges each
/// modeled operation, attempted response lookup, and cutpoint check. Declared
/// dynamic iteration/read bounds are independent and are checked before a
/// request. Unused responses after a normal stop are not consumed. Successful
/// execution is finite observation evidence only, not a proof of all schedules.
#[cfg(test)]
fn run_stream(plan: StreamPlan, schedule: Schedule<'_>, fuel: u64) -> Result<Report, Rejected> {
    run_stream_observed(plan, schedule, fuel, None)
}

fn run_stream_observed<'a>(
    plan: StreamPlan,
    schedule: Schedule<'_>,
    fuel: u64,
    visitor: Option<&'a mut OwnerVisitor<'a>>,
) -> Result<Report, Rejected> {
    if [plan.max_bytes, plan.read_bound, plan.iteration_bound]
        .into_iter()
        .any(|v| v > PILOT_MAX)
    {
        return Err(Rejected::OutsidePilot);
    }
    let mut m = Machine {
        visitor,
        plan,
        buffer: ByteVec::new(OWNER),
        reads: Vec::new(),
        iterations: 0,
        checkpoints: Vec::new(),
        owner_id: None,
        fuel,
        used: 0,
        before_drop: None,
    };
    let completion = match m.execute(schedule) {
        Ok(exit) => Completion::Returned(exit),
        Err(stop) => stop,
    };
    let prefix = m.snapshot().or(m.before_drop);
    Ok(Report {
        completion,
        reads: m.reads,
        iterations: m.iterations,
        checkpoints: m.checkpoints,
        prefix,
        owner_live: m.buffer.observe().is_some(),
        fuel_used: m.used,
    })
}

/// Execute the structurally checked canonical typed plan under one concrete
/// finite host schedule. The MIR checker compares the exact CFG, clauses,
/// variant and local types. Only after that succeeds do we derive all dynamic
/// bounds from the checked plan's limit. No second caller-supplied invariant
/// or bound can grant execution, and this result is not a proof token.
pub fn run_checked_stream(
    plan: &StreamLoopPlan,
    schedule: Schedule<'_>,
    fuel: u64,
) -> Result<Report, Rejected> {
    checked(plan, schedule, fuel, None)
}

/// Observe one original checked scalar schedule. A missing read leaves a
/// live owner and emits neither a synthetic read reply nor cleanup.
pub fn observe_checked_stream<'a>(
    plan: &StreamLoopPlan,
    schedule: Schedule<'_>,
    fuel: u64,
    visitor: &'a mut OwnerVisitor<'a>,
) -> Result<Report, Rejected> {
    checked(plan, schedule, fuel, Some(visitor))
}

fn checked<'a>(
    plan: &StreamLoopPlan,
    schedule: Schedule<'_>,
    fuel: u64,
    visitor: Option<&'a mut OwnerVisitor<'a>>,
) -> Result<Report, Rejected> {
    stream_loop::check(plan).map_err(Rejected::TypedPlan)?;
    let n = plan.limit;
    run_stream_observed(
        StreamPlan {
            max_bytes: n,
            read_bound: n,
            iteration_bound: n,
        },
        schedule,
        fuel,
        visitor,
    )
}

#[cfg(test)]
#[path = "stream_loop_reference_tests.rs"]
mod tests;
