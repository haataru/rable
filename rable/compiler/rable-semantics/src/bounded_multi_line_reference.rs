//! Independent finite reference for repeated bounded line input and output.
//! No compiler plan, executable, host I/O, or progress theorem is consumed.
use std::convert::Infallible;

use crate::{bounded_line_reference as read, bounded_report_write as write};

pub use read::{LineKind, ReadOutcome};
pub use write::{Completion as WriteCompletion, WriteReply};

pub const MAX_LINES: usize = 32;
pub const MAX_READS: usize = MAX_LINES * read::MAX_READS;
pub const MAX_WRITES: usize = MAX_LINES * write::CAPACITY;
pub const MAX_OUTPUT_BYTES: usize = MAX_LINES * write::CAPACITY;

/// The transition gets only the completed line's bounded data, never the
/// unused read schedule or future output responses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LineInput {
    pub kind: LineKind,
    pub lo: u64,
    pub hi: u64,
    pub used: u8,
    pub stored: [u8; read::CAPACITY],
}

/// Application-specific pure proposal. The state still has not been committed
/// until the entire active output has been observed as accepted. Status is an
/// ordinary application value, not a process-exit mapping.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Transition<S> {
    pub next: S,
    pub status: u8,
    pub stop: bool,
    pub lo: u64,
    pub hi: u64,
    pub used: u64,
}

impl<S> Transition<S> {
    pub fn bytes(&self) -> [u8; write::CAPACITY] {
        let mut bytes = [0; write::CAPACITY];
        bytes[..8].copy_from_slice(&self.lo.to_le_bytes());
        bytes[8..].copy_from_slice(&self.hi.to_le_bytes());
        bytes
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    LineLimit,
    EmptyEof,
    PartialEof,
    Overflow,
    ReadError,
    ApplicationStop,
    IncompleteRead,
    InvalidExtent { used: u64 },
    ZeroProgress,
    WriteError,
    IncompleteWrite,
    MalformedWrite { requested: usize, returned: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReadTrace<'r> {
    Completed(read::LineObservation<'r>),
    Incomplete(read::Incomplete),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WriteEvent {
    pub offset: usize,
    pub requested: Vec<u8>,
    pub reply: WriteReply,
    pub accepted: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WriteTrace {
    pub completion: WriteCompletion,
    pub delivered: Vec<u8>,
    pub events: Vec<WriteEvent>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineTrace<'r, S> {
    pub read: ReadTrace<'r>,
    pub proposed: Option<Transition<S>>,
    pub write: Option<WriteTrace>,
    pub committed: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StreamObservation<'r, 'w, S> {
    pub state: S,
    pub stop: Stop,
    /// A started line contributes one trace, including an exhausted schedule
    /// or empty EOF. No line is started after the line-attempt limit.
    pub lines: Vec<LineTrace<'r, S>>,
    pub read_attempts: usize,
    pub consumed_input_bytes: usize,
    pub write_attempts: usize,
    pub delivered: Vec<u8>,
    pub unused_reads: &'r [ReadOutcome],
    pub unused_writes: &'w [WriteReply],
}

/// Observe a finite supplied stream, repeatedly composing the existing
/// independent one-line reader and report writer. The callback is a trusted
/// deterministic pure mathematical transition over Copy values: Rust's Copy
/// and Fn traits alone cannot enforce purity or termination of arbitrary
/// callbacks. The model performs no host operations. Missing replies are
/// inconclusive, never implicit EOF/success. Terminal overlong/read-error
/// lines may propose a final diagnostic, but the next line is never started.
pub fn observe<'r, 'w, S: Copy>(
    initial: S,
    reads: &'r [ReadOutcome],
    writes: &'w [WriteReply],
    transition: impl Fn(S, LineInput) -> Transition<S>,
) -> StreamObservation<'r, 'w, S> {
    match try_observe(initial, reads, writes, |state, line| {
        Ok::<_, Infallible>(transition(state, line))
    }) {
        Ok(observation) => observation,
        Err(impossible) => match impossible {},
    }
}

/// The same finite reference with a fallible pure transition, suitable for a
/// checked interpreter whose evaluation may fail or be inconclusive. An error
/// is propagated unchanged, without returning a successful stream observation
/// or exposing partially simulated state/output as a valid result. No further
/// input, output or transitions are interpreted after a callback error. This
/// is independent of observed transport failures, which remain explicit
/// successful observations with their original stop reasons and traces.
pub fn try_observe<'r, 'w, S: Copy, E>(
    initial: S,
    reads: &'r [ReadOutcome],
    writes: &'w [WriteReply],
    transition: impl Fn(S, LineInput) -> Result<Transition<S>, E>,
) -> Result<StreamObservation<'r, 'w, S>, E> {
    let mut observation = StreamObservation {
        state: initial,
        stop: Stop::LineLimit,
        lines: Vec::new(),
        read_attempts: 0,
        consumed_input_bytes: 0,
        write_attempts: 0,
        delivered: Vec::new(),
        unused_reads: reads,
        unused_writes: writes,
    };
    for _ in 0..MAX_LINES {
        let read = match read::observe(observation.unused_reads) {
            Ok(line) => line,
            Err(incomplete) => {
                observation.read_attempts += usize::from(incomplete.attempts);
                observation.consumed_input_bytes += usize::from(incomplete.consumed);
                observation.unused_reads =
                    &observation.unused_reads[usize::from(incomplete.attempts)..];
                observation.lines.push(LineTrace {
                    read: ReadTrace::Incomplete(incomplete),
                    proposed: None,
                    write: None,
                    committed: false,
                });
                observation.stop = Stop::IncompleteRead;
                break;
            }
        };
        observation.read_attempts += usize::from(read.attempts);
        observation.consumed_input_bytes += usize::from(read.consumed);
        observation.unused_reads = read.unused;
        let mut trace = LineTrace {
            read: ReadTrace::Completed(read),
            proposed: None,
            write: None,
            committed: false,
        };
        if read.kind == LineKind::EmptyEof {
            observation.lines.push(trace);
            observation.stop = Stop::EmptyEof;
            break;
        }
        let proposed = transition(
            observation.state,
            LineInput {
                kind: read.kind,
                lo: read.lo,
                hi: read.hi,
                used: read.used,
                stored: read.stored,
            },
        )?;
        trace.proposed = Some(proposed);
        let bytes = proposed.bytes();
        let Some(target) = usize::try_from(proposed.used)
            .ok()
            .and_then(|n| bytes.get(..n))
        else {
            observation.lines.push(trace);
            observation.stop = Stop::InvalidExtent {
                used: proposed.used,
            };
            break;
        };
        // The target is a prefix of an exactly bounded backing array.
        let written =
            write::observe(target, observation.unused_writes).expect("bounded report extent");
        observation.write_attempts += written.events.len();
        observation.unused_writes = written.unused;
        observation.delivered.extend_from_slice(&written.delivered);
        trace.write = Some(WriteTrace {
            completion: written.completion,
            delivered: written.delivered,
            events: written
                .events
                .into_iter()
                .map(|event| WriteEvent {
                    offset: event.offset,
                    requested: event.requested.to_vec(),
                    reply: event.reply,
                    accepted: event.accepted.to_vec(),
                })
                .collect(),
        });
        let failure = match written.completion {
            WriteCompletion::Complete => None,
            WriteCompletion::ZeroProgress => Some(Stop::ZeroProgress),
            WriteCompletion::WriteError => Some(Stop::WriteError),
            WriteCompletion::Incomplete => Some(Stop::IncompleteWrite),
            WriteCompletion::Malformed {
                requested,
                returned,
            } => Some(Stop::MalformedWrite {
                requested,
                returned,
            }),
        };
        if let Some(reason) = failure {
            // Bytes already accepted remain observable. Application state
            // is transactional and does not commit this partial operation.
            observation.lines.push(trace);
            observation.stop = reason;
            break;
        }
        observation.state = proposed.next;
        trace.committed = true;
        observation.lines.push(trace);
        let terminal = match read.kind {
            LineKind::Lf if proposed.stop => Some(Stop::ApplicationStop),
            LineKind::Lf => None,
            LineKind::PartialEof => Some(Stop::PartialEof),
            LineKind::Overflow => Some(Stop::Overflow),
            LineKind::ReadError => Some(Stop::ReadError),
            LineKind::EmptyEof => unreachable!("handled without transition"),
        };
        if let Some(reason) = terminal {
            observation.stop = reason;
            break;
        }
    }
    Ok(observation)
}
