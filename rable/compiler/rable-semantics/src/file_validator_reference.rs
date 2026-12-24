//! Schedule-specific independent FileFrame interpretation of the checked
//! canonical bounded UTF-8 validator. This does not open a host file,
//! prove a universal property, or authorize native emission.
use crate::{
    byte_vec::{self, Value, VecOp},
    file_reference::{self, FileFrame, FilePlace, FileRef, OpenResult, ReadStatus},
    memory_model::{Allocation, Cell, Place},
};
pub use crate::{
    byte_vec::{ReleaseOutcome, ReserveOutcome},
    file_reference::{CloseResponse, CloseStatus, OpenResponse, ReadResponse},
    stream_loop_reference::Prefix,
};
use rable_mir::file_validator::{self, FileValidatorError, FileValidatorPlan};

const PATH: Place = Place(0);
const MAIN: Place = Place(1);
const PROBE: Place = Place(2);
const FILE: FilePlace = FilePlace(0);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Schedule<'a> {
    pub path_reserve: ReserveOutcome,
    pub open: OpenResponse,
    pub main_reserve: ReserveOutcome,
    pub probe_reserve: ReserveOutcome,
    pub reads: &'a [ReadResponse<'a>],
    pub close: CloseResponse,
    pub release: ReleaseOutcome,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Primary {
    ValidUtf8,
    InvalidUtf8,
    ReadError,
    OpenDenied,
    TooLong,
    AllocationDenied,
    InvalidPath,
}

impl Primary {
    pub fn code(self) -> u8 {
        match self {
            Self::ValidUtf8 => 0,
            Self::InvalidUtf8 => 1,
            Self::ReadError => 2,
            Self::OpenDenied => 3,
            Self::TooLong => 4,
            Self::AllocationDenied => 5,
            Self::InvalidPath => 6,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpenOutcome {
    Opened,
    Denied,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenObservation {
    pub path: Vec<u8>,
    pub outcome: OpenOutcome,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Region {
    Main,
    Probe,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReadObservation {
    pub region: Region,
    pub requested: u64,
    pub actual: u64,
    pub status: u8,
    pub bytes: Vec<u8>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Point {
    Header,
    BackEdge,
    LoopExit,
    Probe,
    Classification,
    Cleanup,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    Invariant(Point),
    UnexpectedValue,
    UnexpectedOpen,
    MalformedData { requested: u64, actual: u64 },
    File(file_reference::Fault),
    Buffer(byte_vec::Fault),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Incomplete {
    Fuel,
    MissingReadResponse,
    File(file_reference::Inconclusive),
    Buffer(byte_vec::Inconclusive),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Completion {
    Returned(u8),
    Fault(Fault),
    Incomplete(Incomplete),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rejected {
    TypedPlan(FileValidatorError),
    Profile(file_reference::Stop),
}

impl From<file_reference::Stop> for Completion {
    fn from(stop: file_reference::Stop) -> Self {
        match stop {
            file_reference::Stop::Fault(f) => Self::Fault(Fault::File(f)),
            file_reference::Stop::Inconclusive(i) => Self::Incomplete(Incomplete::File(i)),
            file_reference::Stop::Buffer(byte_vec::Stop::Fault(f)) => Self::Fault(Fault::Buffer(f)),
            file_reference::Stop::Buffer(byte_vec::Stop::Inconclusive(i)) => {
                Self::Incomplete(Incomplete::Buffer(i))
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Checkpoint {
    pub point: Point,
    pub total: u64,
    pub main_requests: u64,
    pub probe_requests: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiveResources {
    pub path: bool,
    pub main: bool,
    pub probe: bool,
    pub files: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub completion: Completion,
    pub path_reserved: Option<bool>,
    pub path_prefix: Option<Prefix>,
    pub path_valid: Option<bool>,
    pub open: Option<OpenObservation>,
    pub main_reserved: Option<bool>,
    pub probe_reserved: Option<bool>,
    pub reads: Vec<ReadObservation>,
    pub checkpoints: Vec<Checkpoint>,
    pub primary: Option<Primary>,
    pub close: Option<CloseStatus>,
    /// Snapshots of the exact last initialized bytes, including before drop.
    pub main_prefix: Option<Prefix>,
    pub probe_prefix: Option<Prefix>,
    pub live_resources: LiveResources,
    pub fuel_used: u64,
}

impl Report {
    pub fn returned(&self) -> Option<u8> {
        match self.completion {
            Completion::Returned(value) => Some(value),
            _ => None,
        }
    }
}

type Progress<T> = Result<T, Completion>;

struct Machine<'a> {
    path: &'a [u8],
    n: u64,
    frame: FileFrame,
    file: Option<FileRef>,
    schedule: Schedule<'a>,
    fuel: u64,
    used: u64,
    path_reserved: Option<bool>,
    path_prefix: Option<Prefix>,
    path_valid: Option<bool>,
    open: Option<OpenObservation>,
    main_reserved: Option<bool>,
    probe_reserved: Option<bool>,
    main_id: Option<Allocation>,
    probe_id: Option<Allocation>,
    reads: Vec<ReadObservation>,
    checkpoints: Vec<Checkpoint>,
    total: u64,
    primary: Option<Primary>,
    close: Option<CloseStatus>,
    main_prefix: Option<Prefix>,
    probe_prefix: Option<Prefix>,
}

impl Machine<'_> {
    fn charge(&mut self) -> Progress<()> {
        if self.used == self.fuel {
            return Err(Completion::Incomplete(Incomplete::Fuel));
        }
        self.used += 1;
        Ok(())
    }

    fn op(&mut self, op: VecOp) -> Progress<Value> {
        self.charge()?;
        self.frame.buffer_step(op).map_err(Completion::from)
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

    fn snapshot(&self, place: Place) -> Option<Prefix> {
        let s = self.frame.observe_buffer(place)?;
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

    fn drop(&mut self, place: Place) -> Progress<()> {
        let snapshot = self
            .snapshot(place)
            .ok_or(Completion::Fault(Fault::UnexpectedValue))?;
        match place {
            PATH => self.path_prefix = Some(snapshot),
            MAIN => self.main_prefix = Some(snapshot),
            PROBE => self.probe_prefix = Some(snapshot),
            _ => return Err(Completion::Fault(Fault::UnexpectedValue)),
        }
        self.unit(VecOp::Drop(place, self.schedule.release))
    }

    fn close_file(&mut self) -> Progress<()> {
        self.charge()?;
        let file = self
            .file
            .as_ref()
            .ok_or(Completion::Fault(Fault::UnexpectedOpen))?;
        let result = self.frame.close(file, self.schedule.close)?;
        self.file = None;
        self.close = Some(result);
        Ok(())
    }

    fn normal_finish(&self) -> Progress<u8> {
        self.frame.finish()?;
        if self.file.is_some() {
            return Err(Completion::Fault(Fault::UnexpectedOpen));
        }
        let primary = self
            .primary
            .ok_or(Completion::Fault(Fault::UnexpectedValue))?;
        Ok(if self.close == Some(CloseStatus::Error) {
            7
        } else {
            primary.code()
        })
    }

    fn read(&mut self, region: Region, requested: u64) -> Progress<ReadObservation> {
        self.charge()?;
        if requested == 0 || self.reads.len() as u64 > self.n {
            return Err(Completion::Fault(Fault::Invariant(Point::LoopExit)));
        }
        let response = self
            .schedule
            .reads
            .get(self.reads.len())
            .copied()
            .ok_or(Completion::Incomplete(Incomplete::MissingReadResponse))?;
        if let ReadResponse::Data(bytes) = response
            && (bytes.is_empty() || bytes.len() as u64 > requested)
        {
            return Err(Completion::Fault(Fault::MalformedData {
                requested,
                actual: bytes.len() as u64,
            }));
        }
        let file = self
            .file
            .as_ref()
            .ok_or(Completion::Fault(Fault::UnexpectedOpen))?;
        let target = match region {
            Region::Main => MAIN,
            Region::Probe => PROBE,
        };
        let got = self.frame.read_into(file, target, requested, response)?;
        let status = match got.status {
            ReadStatus::Data => 0,
            ReadStatus::Eof => 1,
            ReadStatus::Error => 2,
            ReadStatus::EmptyRequest => {
                return Err(Completion::Fault(Fault::Invariant(Point::LoopExit)));
            }
        };
        let observed = ReadObservation {
            region,
            requested,
            actual: got.actual,
            status,
            bytes: got.bytes,
        };
        self.reads.push(observed.clone());
        Ok(observed)
    }

    /// Check exact relation using only the recorded completed response
    /// transcript, independent of the tracked scalar progress. The bound
    /// limits reconstruction to at most 4097 acknowledged bytes.
    fn relation(&self, point: Point) -> Progress<(u64, u64, bool)> {
        let fail = Completion::Fault(Fault::Invariant(point));
        let main = self.snapshot(MAIN).ok_or(fail)?;
        let probe = self.snapshot(PROBE).ok_or(fail)?;
        if Some(main.allocation) != self.main_id
            || Some(probe.allocation) != self.probe_id
            || main.allocation == probe.allocation
            || self.frame.buffer_kind(MAIN) != Some(byte_vec::OwnerKind::Bytes)
            || self.frame.buffer_kind(PROBE) != Some(byte_vec::OwnerKind::Bytes)
            || main.capacity != self.n
            || probe.capacity != 1
            || self.frame.observe_buffer(PATH).is_some()
            || self.frame.live_files() != 1
        {
            return Err(fail);
        }
        let file = self.file.as_ref().ok_or(fail)?;
        let file_obs = self.frame.observe_file(file)?;
        if file_obs.path != self.path || file_obs.positive_requests != self.reads.len() as u64 {
            return Err(fail);
        }
        let mut main_bytes = Vec::new();
        let mut probe_bytes = Vec::new();
        let mut main_requests = 0;
        let mut probe_requests = 0;
        let mut terminal = false;
        let mut error = false;
        for r in &self.reads {
            if terminal {
                return Err(fail);
            }
            let expected = match r.region {
                Region::Main => {
                    if probe_requests != 0 {
                        return Err(fail);
                    }
                    main_requests += 1;
                    self.n.checked_sub(main_bytes.len() as u64).ok_or(fail)?
                }
                Region::Probe => {
                    if main_bytes.len() as u64 != self.n || probe_requests != 0 {
                        return Err(fail);
                    }
                    probe_requests += 1;
                    1
                }
            };
            if expected == 0 || r.requested != expected {
                return Err(fail);
            }
            match r.status {
                0 if r.actual > 0 && r.actual <= expected && r.actual == r.bytes.len() as u64 => {
                    match r.region {
                        Region::Main => main_bytes.extend_from_slice(&r.bytes),
                        Region::Probe => probe_bytes.extend_from_slice(&r.bytes),
                    }
                }
                1 | 2 if r.actual == 0 && r.bytes.is_empty() => {
                    terminal = true;
                    error = r.status == 2;
                }
                _ => return Err(fail),
            }
            if r.region == Region::Probe {
                terminal = true; // positive probe also ends classification
            }
        }
        let total = main_bytes.len() as u64;
        if main.bytes != main_bytes
            || probe.bytes != probe_bytes
            || self.total != total
            || total > self.n
            || self.reads.len() as u64 > self.n + 1
        {
            return Err(fail);
        }
        let expected_offset = if error {
            None
        } else {
            Some(total + probe_bytes.len() as u64)
        };
        if file_obs.offset != expected_offset {
            return Err(fail);
        }
        Ok((main_requests, probe_requests, terminal))
    }

    fn checkpoint(&mut self, point: Point) -> Progress<()> {
        self.charge()?;
        let (main_requests, probe_requests, terminal) = self.relation(point)?;
        let fail = Completion::Fault(Fault::Invariant(point));
        if matches!(point, Point::Header | Point::BackEdge | Point::Probe)
            && (terminal
                || probe_requests != 0
                || main_requests > self.total
                || self.primary.is_some())
        {
            return Err(fail);
        }
        if point == Point::Probe && self.total != self.n {
            return Err(fail);
        }
        if point == Point::LoopExit && self.total < self.n && !terminal {
            return Err(fail);
        }
        if point == Point::Classification && !self.reads.last().is_some_and(|r| r.status == 1) {
            return Err(fail);
        }
        if point == Point::Cleanup {
            let last = self.reads.last().ok_or(fail)?;
            let expected = match (last.region, last.status) {
                (Region::Probe, 0) => Primary::TooLong,
                (_, 2) => Primary::ReadError,
                (_, 1) => {
                    let main = self.snapshot(MAIN).ok_or(fail)?;
                    if std::str::from_utf8(&main.bytes).is_ok() {
                        Primary::ValidUtf8
                    } else {
                        Primary::InvalidUtf8
                    }
                }
                _ => return Err(fail),
            };
            if !terminal || self.primary != Some(expected) {
                return Err(fail);
            }
        }
        self.checkpoints.push(Checkpoint {
            point,
            total: self.total,
            main_requests,
            probe_requests,
        });
        Ok(())
    }

    fn run(&mut self) -> Progress<u8> {
        self.unit(VecOp::Empty(PATH))?;
        let reserved = self.boolean(VecOp::ReserveTo(
            PATH,
            self.path.len() as u64,
            self.schedule.path_reserve,
        ))?;
        self.path_reserved = Some(reserved);
        if !reserved {
            self.primary = Some(Primary::AllocationDenied);
            self.drop(PATH)?;
            return self.normal_finish();
        }
        for &byte in self.path {
            if !self.boolean(VecOp::Push(PATH, byte))? {
                return Err(Completion::Fault(Fault::UnexpectedValue));
            }
        }
        self.charge()?;
        let path = self
            .snapshot(PATH)
            .ok_or(Completion::Fault(Fault::UnexpectedValue))?;
        if path.bytes != self.path || path.capacity != self.path.len() as u64 {
            return Err(Completion::Fault(Fault::UnexpectedValue));
        }
        let valid = !path.bytes.is_empty()
            && !path.bytes.contains(&0)
            && std::str::from_utf8(&path.bytes).is_ok();
        self.path_valid = Some(valid);
        if !valid {
            self.primary = Some(Primary::InvalidPath);
            self.drop(PATH)?;
            return self.normal_finish();
        }
        self.charge()?;
        match self.frame.open(FILE, PATH, self.schedule.open)? {
            OpenResult::Denied => {
                self.open = Some(OpenObservation {
                    path: path.bytes,
                    outcome: OpenOutcome::Denied,
                });
                self.primary = Some(Primary::OpenDenied);
                self.drop(PATH)?;
                return self.normal_finish();
            }
            OpenResult::Opened(handle) => {
                self.open = Some(OpenObservation {
                    path: path.bytes,
                    outcome: OpenOutcome::Opened,
                });
                self.file = Some(handle);
            }
            // Strictly validated path, one fresh file slot/generation.
            _ => return Err(Completion::Fault(Fault::UnexpectedOpen)),
        }
        self.drop(PATH)?;
        self.unit(VecOp::Empty(MAIN))?;
        self.main_id = self.snapshot(MAIN).map(|p| p.allocation);
        let reserved = self.boolean(VecOp::ReserveTo(MAIN, self.n, self.schedule.main_reserve))?;
        self.main_reserved = Some(reserved);
        if !reserved {
            self.primary = Some(Primary::AllocationDenied);
            self.close_file()?;
            self.drop(MAIN)?;
            return self.normal_finish();
        }
        self.unit(VecOp::Empty(PROBE))?;
        self.probe_id = self.snapshot(PROBE).map(|p| p.allocation);
        let reserved = self.boolean(VecOp::ReserveTo(PROBE, 1, self.schedule.probe_reserve))?;
        self.probe_reserved = Some(reserved);
        if !reserved {
            self.primary = Some(Primary::AllocationDenied);
            self.close_file()?;
            self.drop(PROBE)?;
            self.drop(MAIN)?;
            return self.normal_finish();
        }

        let mut eof = false;
        loop {
            self.checkpoint(Point::Header)?;
            if self.total == self.n {
                break;
            }
            let remaining = self.n - self.total;
            let response = self.read(Region::Main, remaining)?;
            match response.status {
                0 => {
                    self.total = self
                        .total
                        .checked_add(response.actual)
                        .ok_or(Completion::Fault(Fault::Invariant(Point::BackEdge)))?;
                    self.checkpoint(Point::BackEdge)?;
                }
                1 => {
                    eof = true;
                    break;
                }
                2 => {
                    self.primary = Some(Primary::ReadError);
                    break;
                }
                _ => return Err(Completion::Fault(Fault::Invariant(Point::LoopExit))),
            }
        }
        self.checkpoint(Point::LoopExit)?;
        if self.total == self.n {
            self.checkpoint(Point::Probe)?;
            let response = self.read(Region::Probe, 1)?;
            match response.status {
                0 => self.primary = Some(Primary::TooLong),
                1 => eof = true,
                2 => self.primary = Some(Primary::ReadError),
                _ => return Err(Completion::Fault(Fault::Invariant(Point::Probe))),
            }
        }
        if eof {
            self.checkpoint(Point::Classification)?;
            let main = self
                .snapshot(MAIN)
                .ok_or(Completion::Fault(Fault::Invariant(Point::Classification)))?;
            self.primary = Some(if std::str::from_utf8(&main.bytes).is_ok() {
                Primary::ValidUtf8
            } else {
                Primary::InvalidUtf8
            });
        }
        self.checkpoint(Point::Cleanup)?;
        self.close_file()?;
        self.drop(PROBE)?;
        self.drop(MAIN)?;
        self.normal_finish()
    }

    fn report(self, completion: Completion) -> Report {
        let path = self.snapshot(PATH);
        let main = self.snapshot(MAIN);
        let probe = self.snapshot(PROBE);
        Report {
            completion,
            path_reserved: self.path_reserved,
            path_prefix: self.path_prefix.or(path),
            path_valid: self.path_valid,
            open: self.open,
            main_reserved: self.main_reserved,
            probe_reserved: self.probe_reserved,
            reads: self.reads,
            checkpoints: self.checkpoints,
            primary: self.primary,
            close: self.close,
            main_prefix: self.main_prefix.or(main),
            probe_prefix: self.probe_prefix.or(probe),
            live_resources: LiveResources {
                path: self.frame.observe_buffer(PATH).is_some(),
                main: self.frame.observe_buffer(MAIN).is_some(),
                probe: self.frame.observe_buffer(PROBE).is_some(),
                files: self.frame.live_files(),
            },
            fuel_used: self.used,
        }
    }
}

/// Interpret only an independently rechecked canonical typed graph. Any
/// mutated relationship or unrecognized plan is rejected before execution.
pub fn run_checked_file_validator<'a>(
    plan: &'a FileValidatorPlan,
    schedule: Schedule<'a>,
    fuel: u64,
) -> Result<Report, Rejected> {
    file_validator::check(plan).map_err(Rejected::TypedPlan)?;
    // Fixed distinct places are private to the checked canonical schema.
    let frame = FileFrame::new(&[PATH, MAIN, PROBE], &[FILE]).map_err(Rejected::Profile)?;
    let mut machine = Machine {
        path: &plan.path,
        n: plan.limit,
        frame,
        file: None,
        schedule,
        fuel,
        used: 0,
        path_reserved: None,
        path_prefix: None,
        path_valid: None,
        open: None,
        main_reserved: None,
        probe_reserved: None,
        main_id: None,
        probe_id: None,
        reads: Vec::new(),
        checkpoints: Vec::new(),
        total: 0,
        primary: None,
        close: None,
        main_prefix: None,
        probe_prefix: None,
    };
    let completion = match machine.run() {
        Ok(code) => Completion::Returned(code),
        Err(stop) => stop,
    };
    Ok(machine.report(completion))
}
