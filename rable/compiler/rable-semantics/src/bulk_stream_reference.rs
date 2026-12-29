//! Independent concrete oracle for the checked canonical bulk-read loop.
//! No host I/O, arbitrary scheduling inference, or proof admission occurs.
use crate::byte_vec::{self, ByteVec, OwnerKind, ReleaseOutcome, ReserveOutcome, Value, VecOp};
use crate::memory_model::{Allocation, Cell, Place};
pub use crate::stream_loop_reference::{Cutpoint, Exit, Prefix};
use rable_mir::bulk_stream_loop::{self, BulkStreamPlan};
use rable_mir::stream_loop::PlanError;

const OWNER: Place = Place(0);

/// A prescribed normal response. Data must contain a positive number of
/// bytes no greater than the actual requested remaining capacity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BulkResponse<'a> {
    Data(&'a [u8]),
    Eof,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResponseKind {
    Data,
    Eof,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Schedule<'a> {
    pub reserve: ReserveOutcome,
    pub reads: &'a [BulkResponse<'a>],
    pub release: ReleaseOutcome,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReadObservation {
    pub response: ResponseKind,
    pub requested: u64,
    pub actual: u64,
    pub status: u8,
    pub bytes: Vec<u8>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Checkpoint {
    pub point: Cutpoint,
    pub requests: u64,
    pub total: u64,
    pub capacity: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    MalformedData { requested: u64, actual: u64 },
    RequestBound,
    Invariant(Cutpoint),
    UnexpectedValue,
    UnexpectedFull,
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
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub completion: Completion,
    /// Exact sequence of completed ordinary responses, including requested
    /// size, actual transfer, status and bytes. A missing/malformed response
    /// never fabricates an ordinary completed request.
    pub reads: Vec<ReadObservation>,
    pub total: u64,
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
    /// The complete remaining extent, not the eventual transfer size.
    Request {
        index: u64,
        requested: u64,
    },
    Missing {
        index: u64,
        requested: u64,
    },
    Malformed {
        index: u64,
        requested: u64,
        actual: u64,
    },
    /// Observed only after a normal read: initialized bytes have been
    /// committed atomically, including a zero-byte change on EOF/error.
    Read {
        index: u64,
        requested: u64,
        actual: u64,
        response: ResponseKind,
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
    n: u64,
    owner_id: Option<Allocation>,
    buffer: ByteVec,
    reads: Vec<ReadObservation>,
    total: u64,
    checkpoints: Vec<Checkpoint>,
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
            Value::Bool(v) => Ok(v),
            _ => Err(Completion::Fault(Fault::UnexpectedValue)),
        }
    }
    fn snapshot(&self) -> Option<Prefix> {
        let s = self.buffer.observe()?;
        let bytes = s
            .initialized
            .iter()
            .map(|cell| match *cell {
                Cell::Byte(b) => Some(b),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Prefix {
            allocation: s.id,
            capacity: s.capacity,
            bytes,
        })
    }

    /// Reconstruct the entire finite relation from the immutable completed
    /// response transcript. The canonical bound limits this exact comparison.
    fn check(&mut self, point: Cutpoint) -> Progress<()> {
        self.charge()?;
        let fault = Completion::Fault(Fault::Invariant(point));
        let snap = self.snapshot().ok_or(fault)?;
        if self.buffer.kind() != Some(OwnerKind::Bytes)
            || self.owner_id != Some(snap.allocation)
            || self.total > self.n
        {
            return Err(fault);
        }
        let mut total = 0u64;
        let mut terminal = None;
        for (i, r) in self.reads.iter().enumerate() {
            if terminal.is_some()
                || r.requested == 0
                || Some(r.requested) != self.n.checked_sub(total)
            {
                return Err(fault);
            }
            match r.response {
                ResponseKind::Data => {
                    if r.status != 0
                        || r.actual == 0
                        || r.actual > r.requested
                        || r.actual != r.bytes.len() as u64
                    {
                        return Err(fault);
                    }
                    total += r.actual;
                }
                ResponseKind::Eof | ResponseKind::Error => {
                    let (status, exit) = if r.response == ResponseKind::Eof {
                        (1, Exit::Eof)
                    } else {
                        (2, Exit::ReadError)
                    };
                    if r.status != status
                        || r.actual != 0
                        || !r.bytes.is_empty()
                        || i + 1 != self.reads.len()
                    {
                        return Err(fault);
                    }
                    terminal = Some(exit);
                }
            }
        }
        let requests = self.reads.len() as u64;
        let exact = self
            .reads
            .iter()
            .flat_map(|r| r.bytes.iter().copied())
            .eq(snap.bytes.iter().copied());
        if !exact || total != self.total || total != snap.bytes.len() as u64 || requests > self.n {
            return Err(fault);
        }
        let normal = snap.capacity == self.n && total <= self.n;
        let good = match point {
            Cutpoint::Header => normal && terminal.is_none() && requests <= total,
            Cutpoint::Exit(Exit::BoundReached) => {
                normal && terminal.is_none() && total == self.n && requests <= total
            }
            Cutpoint::Exit(Exit::Eof) | Cutpoint::Exit(Exit::ReadError) => {
                let Cutpoint::Exit(exit) = point else {
                    unreachable!()
                };
                normal && terminal == Some(exit) && total < self.n && requests <= total + 1
            }
            Cutpoint::Exit(Exit::AllocationDenied) => {
                self.n > 0 && snap.capacity == 0 && total == 0 && requests == 0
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
                    rank: self.n - total,
                },
                Some(&snap),
            );
        }
        self.checkpoints.push(Checkpoint {
            point,
            requests,
            total,
            capacity: snap.capacity,
        });
        Ok(())
    }

    fn read_chunk(&mut self, schedule: Schedule<'_>) -> Progress<Option<Exit>> {
        if self.reads.len() as u64 >= self.n {
            return Err(Completion::Fault(Fault::RequestBound));
        }
        let requested = self
            .n
            .checked_sub(self.total)
            .filter(|n| *n > 0)
            .ok_or(Completion::Fault(Fault::Invariant(Cutpoint::Header)))?;
        self.charge()?;
        let index = self.reads.len() as u64;
        self.observe_owner(OwnerBoundary::Request { index, requested });
        let Some(&response) = schedule.reads.get(index as usize) else {
            self.observe_owner(OwnerBoundary::Missing { index, requested });
            return Err(Completion::Incomplete(Incomplete::MissingReadResponse));
        };
        let observation = match response {
            BulkResponse::Data(bytes) => {
                let actual = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
                if actual == 0 || actual > requested {
                    self.observe_owner(OwnerBoundary::Malformed {
                        index,
                        requested,
                        actual,
                    });
                    return Err(Completion::Fault(Fault::MalformedData {
                        requested,
                        actual,
                    }));
                }
                // Validate the entire transfer before touching the actual
                // logical state. A scratch clone permits this single normal
                // read transition to publish the complete prefix atomically.
                // ByteVec::Push never changes logical capacity; no reserve
                // or host response is consulted here.
                let mut next = self.buffer.clone();
                for &byte in bytes {
                    match next
                        .step(VecOp::Push(OWNER, byte))
                        .map_err(Completion::from)?
                    {
                        Value::Bool(true) => (),
                        Value::Bool(false) => return Err(Completion::Fault(Fault::UnexpectedFull)),
                        _ => return Err(Completion::Fault(Fault::UnexpectedValue)),
                    }
                }
                self.buffer = next;
                self.total += actual;
                ReadObservation {
                    response: ResponseKind::Data,
                    requested,
                    actual,
                    status: 0,
                    bytes: bytes.to_vec(),
                }
            }
            BulkResponse::Eof => ReadObservation {
                response: ResponseKind::Eof,
                requested,
                actual: 0,
                status: 1,
                bytes: vec![],
            },
            BulkResponse::Error => ReadObservation {
                response: ResponseKind::Error,
                requested,
                actual: 0,
                status: 2,
                bytes: vec![],
            },
        };
        let exit = match observation.response {
            ResponseKind::Data => None,
            ResponseKind::Eof => Some(Exit::Eof),
            ResponseKind::Error => Some(Exit::ReadError),
        };
        let event = OwnerBoundary::Read {
            index,
            requested,
            actual: observation.actual,
            response: observation.response,
        };
        self.reads.push(observation);
        self.observe_owner(event);
        Ok(exit)
    }

    fn execute(&mut self, schedule: Schedule<'_>) -> Progress<Exit> {
        self.unit(VecOp::Empty(OWNER))?;
        self.owner_id = self.buffer.observe().map(|s| s.id);
        self.observe_owner(OwnerBoundary::Empty);
        let reserved = self.boolean(VecOp::ReserveTo(OWNER, self.n, schedule.reserve))?;
        self.observe_owner(OwnerBoundary::Reserved { granted: reserved });
        let exit = if reserved {
            loop {
                self.check(Cutpoint::Header)?;
                if self.total == self.n {
                    break Exit::BoundReached;
                }
                if let Some(exit) = self.read_chunk(schedule)? {
                    break exit;
                }
            }
        } else {
            Exit::AllocationDenied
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

/// Validate the actual typed plan, then derive the request and byte bounds
/// from its canonical literal N. Fuel bounds concrete checking effort, not
/// dynamic requests or the proof of loop progress.
pub fn run_checked_bulk_stream(
    plan: &BulkStreamPlan,
    schedule: Schedule<'_>,
    fuel: u64,
) -> Result<Report, Rejected> {
    checked(plan, schedule, fuel, None)
}

/// Observe the actual owner before a prescribed response and immediately
/// after the checked atomic transfer. Missing and malformed responses stop
/// at the original request, retaining that same live prefix.
pub fn observe_checked_bulk_stream<'a>(
    plan: &BulkStreamPlan,
    schedule: Schedule<'_>,
    fuel: u64,
    visitor: &'a mut OwnerVisitor<'a>,
) -> Result<Report, Rejected> {
    checked(plan, schedule, fuel, Some(visitor))
}

fn checked<'a>(
    plan: &BulkStreamPlan,
    schedule: Schedule<'_>,
    fuel: u64,
    visitor: Option<&'a mut OwnerVisitor<'a>>,
) -> Result<Report, Rejected> {
    bulk_stream_loop::check(plan).map_err(Rejected::TypedPlan)?;
    let mut m = Machine {
        visitor,
        n: plan.limit,
        owner_id: None,
        buffer: ByteVec::new(OWNER),
        reads: Vec::new(),
        total: 0,
        checkpoints: Vec::new(),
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
        total: m.total,
        checkpoints: m.checkpoints,
        prefix,
        owner_live: m.buffer.observe().is_some(),
        fuel_used: m.used,
    })
}
