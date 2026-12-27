//! Mathematical file-fold observation over the existing exact bounded
//! acquisition graph. Callbacks are abstract computations, not verified
//! Rable functions or executable authority. A later source-bound adapter
//! must invoke actual independently interpreted, verified ordinary functions.
use crate::file_validator_reference::{
    self as acquisition, CloseStatus, Completion as ReadCompletion, LiveResources, OpenOutcome,
    Primary, ReadResponse, Region, Schedule,
};
use rable_mir::file_validator::{FileValidatorPlan, MAX_VALIDATOR_BYTES};

pub const FIXED_PATH: &[u8] = b"input.txt";
pub const CHUNK_BYTES: usize = 16;
pub const MAX_CHUNKS: usize = MAX_VALIDATOR_BYTES as usize / CHUNK_BYTES;
pub const MAX_APPLICATION_STATUS: u8 = 127;

/// Only an independently acquired, complete chunk is passed to the abstract
/// step. Inactive bytes are always zero and the offset is a file byte count.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Chunk {
    pub offset: u64,
    pub lo: u64,
    pub hi: u64,
    pub used: u64,
}

impl Chunk {
    pub fn bytes(self) -> [u8; CHUNK_BYTES] {
        let mut bytes = [0; CHUNK_BYTES];
        bytes[..8].copy_from_slice(&self.lo.to_le_bytes());
        bytes[8..].copy_from_slice(&self.hi.to_le_bytes());
        bytes
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Transport {
    ReadError,
    OpenDenied,
    TooLong,
    AllocationDenied,
    InvalidPath,
    CloseError,
}

impl Transport {
    pub fn code(self) -> u8 {
        match self {
            Self::ReadError => 130,
            Self::OpenDenied => 131,
            Self::TooLong => 132,
            Self::AllocationDenied => 133,
            Self::InvalidPath => 134,
            Self::CloseError => 135,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Stage {
    Init,
    Step { offset: u64 },
    Finish,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Completion<E> {
    Application(u8),
    Transport(Transport),
    AcquisitionFault(acquisition::Fault),
    AcquisitionIncomplete(acquisition::Incomplete),
    Callback { stage: Stage, error: E },
    InvalidApplicationStatus(u8),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Transition<S> {
    pub chunk: Chunk,
    pub before: S,
    pub after: S,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Report<S, E> {
    pub acquisition: acquisition::Report,
    pub completion: Completion<E>,
    pub initial: Option<S>,
    pub transitions: Vec<Transition<S>>,
    /// Last completed state, absent if initialization did not complete.
    pub final_state: Option<S>,
    /// Actual attempted callbacks, including a failed callback.
    pub attempted: Vec<Stage>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rejected {
    Path,
    Bound,
    ScheduleBound,
    Acquisition(acquisition::Rejected),
    Trace(&'static str),
    ChunkBound,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Terminal {
    Eof,
    Error,
    TooLong,
}

/// Independently reconstruct the completed read transcript. Short reads
/// change only the accumulated byte extent, never the chunk boundaries.
fn read_transcript(
    plan: &FileValidatorPlan,
    schedule: Schedule<'_>,
    report: &acquisition::Report,
) -> Result<(Vec<u8>, Option<Terminal>), Rejected> {
    let bad = Rejected::Trace("acquisition read transcript differs");
    let mut prefix = Vec::new();
    let mut terminal = None;
    for (index, row) in report.reads.iter().enumerate() {
        let used = prefix.len() as u64;
        if terminal.is_some() || used > plan.limit {
            return Err(bad);
        }
        let (region, requested) = if used == plan.limit {
            (Region::Probe, 1)
        } else {
            (Region::Main, plan.limit - used)
        };
        if row.region != region || row.requested != requested {
            return Err(bad);
        }
        match schedule.reads.get(index) {
            Some(ReadResponse::Data(bytes))
                if !bytes.is_empty()
                    && bytes.len() as u64 <= requested
                    && row.status == 0
                    && row.actual == bytes.len() as u64
                    && row.bytes.as_slice() == *bytes =>
            {
                if region == Region::Main {
                    prefix.extend_from_slice(bytes);
                } else {
                    terminal = Some(Terminal::TooLong);
                }
            }
            Some(ReadResponse::Eof)
                if row.status == 1 && row.actual == 0 && row.bytes.is_empty() =>
            {
                terminal = Some(Terminal::Eof);
            }
            Some(ReadResponse::Error)
                if row.status == 2 && row.actual == 0 && row.bytes.is_empty() =>
            {
                terminal = Some(Terminal::Error);
            }
            _ => return Err(bad),
        }
    }
    Ok((prefix, terminal))
}

fn empty_resources(report: &acquisition::Report) -> bool {
    report.live_resources
        == LiveResources {
            path: false,
            main: false,
            probe: false,
            files: 0,
        }
}

fn classify(
    plan: &FileValidatorPlan,
    report: &acquisition::Report,
    prefix: &[u8],
    terminal: Option<Terminal>,
    returned: u8,
) -> Result<Option<Transport>, Rejected> {
    let bad = Rejected::Trace("ordinary acquisition terminal differs");
    if !empty_resources(report) {
        return Err(bad);
    }
    let primary = report.primary.ok_or(bad)?;
    if returned
        != if report.close == Some(CloseStatus::Error) {
            7
        } else {
            primary.code()
        }
    {
        return Err(bad);
    }
    let opened = report
        .open
        .as_ref()
        .is_some_and(|o| o.path == plan.path && o.outcome == OpenOutcome::Opened);
    if report.close.is_some() != opened {
        return Err(bad);
    }
    let observed_terminal = match primary {
        Primary::ValidUtf8 | Primary::InvalidUtf8 => Some(Terminal::Eof),
        Primary::ReadError => Some(Terminal::Error),
        Primary::TooLong => Some(Terminal::TooLong),
        Primary::OpenDenied | Primary::AllocationDenied | Primary::InvalidPath => None,
    };
    if terminal != observed_terminal {
        return Err(bad);
    }
    if primary == Primary::InvalidPath {
        // The fixed literal is a valid path; this ordinary branch cannot
        // arise without violating the exact acquisition relation.
        return Err(bad);
    }
    if observed_terminal.is_none() {
        let path_ready = report.path_reserved == Some(true)
            && report.path_valid == Some(true)
            && report
                .path_prefix
                .as_ref()
                .is_some_and(|p| p.bytes == plan.path && p.capacity == plan.path.len() as u64);
        let empty_at = |p: &Option<acquisition::Prefix>, capacity| {
            p.as_ref()
                .is_some_and(|p| p.capacity == capacity && p.bytes.is_empty())
        };
        let early = match primary {
            Primary::OpenDenied => {
                path_ready
                    && report
                        .open
                        .as_ref()
                        .is_some_and(|o| o.path == plan.path && o.outcome == OpenOutcome::Denied)
                    && report.main_reserved.is_none()
                    && report.probe_reserved.is_none()
                    && report.main_prefix.is_none()
                    && report.probe_prefix.is_none()
            }
            Primary::AllocationDenied => {
                match (
                    report.path_reserved,
                    report.main_reserved,
                    report.probe_reserved,
                ) {
                    (Some(false), None, None) => {
                        report.path_valid.is_none()
                            && report.open.is_none()
                            && empty_at(&report.path_prefix, 0)
                            && report.main_prefix.is_none()
                            && report.probe_prefix.is_none()
                    }
                    (Some(true), Some(false), None) => {
                        path_ready
                            && opened
                            && empty_at(&report.main_prefix, 0)
                            && report.probe_prefix.is_none()
                    }
                    (Some(true), Some(true), Some(false)) => {
                        path_ready
                            && opened
                            && empty_at(&report.main_prefix, plan.limit)
                            && empty_at(&report.probe_prefix, 0)
                    }
                    _ => false,
                }
            }
            _ => false,
        };
        if !early || !report.reads.is_empty() || !prefix.is_empty() {
            return Err(bad);
        }
    }
    if observed_terminal.is_some() {
        let (Some(path), Some(main), Some(probe)) = (
            &report.path_prefix,
            &report.main_prefix,
            &report.probe_prefix,
        ) else {
            return Err(bad);
        };
        let expected_probe = if terminal == Some(Terminal::TooLong) {
            report.reads.last().ok_or(bad)?.bytes.as_slice()
        } else {
            &[]
        };
        if !opened
            || report.path_reserved != Some(true)
            || report.path_valid != Some(true)
            || report.main_reserved != Some(true)
            || report.probe_reserved != Some(true)
            || path.bytes != plan.path
            || path.capacity != plan.path.len() as u64
            || main.capacity != plan.limit
            || main.bytes != prefix
            || probe.capacity != 1
            || probe.bytes != expected_probe
            || path.allocation == main.allocation
            || path.allocation == probe.allocation
            || main.allocation == probe.allocation
        {
            return Err(bad);
        }
    }
    if report.close == Some(CloseStatus::Error) {
        return Ok(Some(Transport::CloseError));
    }
    Ok(match primary {
        Primary::ValidUtf8 | Primary::InvalidUtf8 => {
            if report.close != Some(CloseStatus::Closed)
                || (primary == Primary::ValidUtf8) != std::str::from_utf8(prefix).is_ok()
            {
                return Err(bad);
            }
            None
        }
        Primary::ReadError => Some(Transport::ReadError),
        Primary::OpenDenied => Some(Transport::OpenDenied),
        Primary::TooLong => Some(Transport::TooLong),
        Primary::AllocationDenied => Some(Transport::AllocationDenied),
        Primary::InvalidPath => return Err(bad),
    })
}

fn pack(prefix: &[u8], offset: usize) -> Result<Chunk, Rejected> {
    let available = prefix
        .len()
        .checked_sub(offset)
        .ok_or(Rejected::ChunkBound)?;
    let used = available.min(CHUNK_BYTES);
    if used == 0 {
        return Err(Rejected::ChunkBound);
    }
    let end = offset.checked_add(used).ok_or(Rejected::ChunkBound)?;
    let mut bytes = [0; CHUNK_BYTES];
    bytes[..used].copy_from_slice(prefix.get(offset..end).ok_or(Rejected::ChunkBound)?);
    let lo = u64::from_le_bytes(bytes[..8].try_into().map_err(|_| Rejected::ChunkBound)?);
    let hi = u64::from_le_bytes(bytes[8..].try_into().map_err(|_| Rejected::ChunkBound)?);
    let chunk = Chunk {
        offset: offset as u64,
        lo,
        hi,
        used: used as u64,
    };
    if chunk.bytes() != bytes || bytes[used..].iter().any(|&b| b != 0) {
        return Err(Rejected::ChunkBound);
    }
    Ok(chunk)
}

/// Partial reference progress is deliberately separate from a completed
/// report: no sentinel application status is used on an unfinished path.
struct Progress<S> {
    acquisition: acquisition::Report,
    initial: Option<S>,
    transitions: Vec<Transition<S>>,
    final_state: Option<S>,
    attempted: Vec<Stage>,
}

impl<S> Progress<S> {
    fn complete<E>(self, completion: Completion<E>) -> Report<S, E> {
        Report {
            acquisition: self.acquisition,
            completion,
            initial: self.initial,
            transitions: self.transitions,
            final_state: self.final_state,
            attempted: self.attempted,
        }
    }
}

/// Fold actual complete acquired bytes, not a caller-provided Ready snapshot.
/// Reuses the independent validator's exact acquisition protocol; the validator
/// classifies UTF-8 but *both* classifications mean acquisition succeeded.
/// No host access occurs. Callbacks run only after successful close and cleanup;
/// unlike a future machine implementation this mathematical model owns the
/// retained immutable byte snapshot, not a live resource handle.
pub fn try_observe<S: Clone, E>(
    plan: &FileValidatorPlan,
    schedule: Schedule<'_>,
    acquisition_fuel: u64,
    init: impl FnOnce() -> Result<S, E>,
    mut step: impl FnMut(&S, Chunk) -> Result<S, E>,
    finish: impl FnOnce(&S) -> Result<u8, E>,
) -> Result<Report<S, E>, Rejected> {
    if plan.path != FIXED_PATH {
        return Err(Rejected::Path);
    }
    if plan.limit > MAX_VALIDATOR_BYTES {
        return Err(Rejected::Bound);
    }
    // A finite schedule may include unused suffix responses, but bound their
    // total input storage too. Missing/unknown responses remain incomplete.
    if schedule.reads.len() as u64 > MAX_VALIDATOR_BYTES + 1
        || schedule
            .reads
            .iter()
            .try_fold(0usize, |n, response| {
                if let ReadResponse::Data(bytes) = response {
                    n.checked_add(bytes.len())
                } else {
                    Some(n)
                }
            })
            .is_none_or(|n| n as u64 > MAX_VALIDATOR_BYTES + 1)
    {
        return Err(Rejected::ScheduleBound);
    }
    let acquired = acquisition::run_checked_file_validator(plan, schedule, acquisition_fuel)
        .map_err(Rejected::Acquisition)?;
    let (prefix, terminal) = read_transcript(plan, schedule, &acquired)?;
    let transport = match acquired.completion {
        ReadCompletion::Returned(value) => {
            classify(plan, &acquired, &prefix, terminal, value)?.map(Completion::Transport)
        }
        ReadCompletion::Fault(fault) => Some(Completion::AcquisitionFault(fault)),
        ReadCompletion::Incomplete(incomplete) => {
            Some(Completion::AcquisitionIncomplete(incomplete))
        }
    };
    let mut report = Progress {
        acquisition: acquired,
        initial: None,
        transitions: Vec::new(),
        final_state: None,
        attempted: Vec::new(),
    };
    if let Some(completion) = transport {
        return Ok(report.complete(completion));
    }
    if prefix.len() as u64 > plan.limit || terminal != Some(Terminal::Eof) {
        return Err(Rejected::ChunkBound);
    }
    report.attempted.push(Stage::Init);
    let mut state = match init() {
        Ok(state) => state,
        Err(error) => {
            return Ok(report.complete(Completion::Callback {
                stage: Stage::Init,
                error,
            }));
        }
    };
    report.initial = Some(state.clone());
    report.final_state = Some(state.clone());
    let mut offset = 0usize;
    while offset < prefix.len() {
        if report.transitions.len() == MAX_CHUNKS {
            return Err(Rejected::ChunkBound);
        }
        let chunk = pack(&prefix, offset)?;
        let stage = Stage::Step {
            offset: chunk.offset,
        };
        let next_offset = offset
            .checked_add(chunk.used as usize)
            .filter(|&n| n > offset && n <= prefix.len())
            .ok_or(Rejected::ChunkBound)?;
        report.attempted.push(stage);
        let next = match step(&state, chunk) {
            Ok(state) => state,
            Err(error) => {
                return Ok(report.complete(Completion::Callback { stage, error }));
            }
        };
        report.transitions.push(Transition {
            chunk,
            before: state,
            after: next.clone(),
        });
        state = next;
        report.final_state = Some(state.clone());
        offset = next_offset;
    }
    report.attempted.push(Stage::Finish);
    let completion = match finish(&state) {
        Ok(value) if value <= MAX_APPLICATION_STATUS => Completion::Application(value),
        Ok(value) => Completion::InvalidApplicationStatus(value),
        Err(error) => Completion::Callback {
            stage: Stage::Finish,
            error,
        },
    };
    Ok(report.complete(completion))
}
