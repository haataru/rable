//! Independent model-only composition of a completed mathematical file
//! fold and the existing bounded fallible report writer. No host acquisition,
//! stdout operation, executable admission or arbitrary path is introduced.
use crate::{bounded_file_fold_reference as fold, bounded_report_write as write};
pub use write::{Completion as WriteCompletion, WriteReply};

/// At most 16 positive writes or a terminal failure, plus finite unconsumed
/// replies. No unbounded caller-supplied transcript is admitted.
pub const MAX_WRITE_REPLIES: usize = 32;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ReportWords {
    pub lo: u64,
    pub hi: u64,
    pub used: u64,
}
impl ReportWords {
    pub fn bytes(self) -> [u8; write::CAPACITY] {
        let mut bytes = [0; write::CAPACITY];
        bytes[..8].copy_from_slice(&self.lo.to_le_bytes());
        bytes[8..].copy_from_slice(&self.hi.to_le_bytes());
        bytes
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WriteEvent {
    pub offset: usize,
    pub requested: Vec<u8>,
    pub reply: WriteReply,
    pub accepted: Vec<u8>,
}
#[derive(Debug, PartialEq, Eq)]
pub enum Completion<E> {
    /// Full original fold reason/diagnosis is retained separately.
    FoldStopped,
    FormatterError(E),
    InvalidExtent {
        used: u64,
    },
    Write(WriteCompletion),
}
#[derive(Debug, PartialEq, Eq)]
pub struct Observation<'w, S, F, E> {
    pub fold: fold::Report<S, F>,
    pub completion: Completion<E>,
    pub formatter_attempted: bool,
    pub proposed: Option<ReportWords>,
    pub delivered: Vec<u8>,
    pub events: Vec<WriteEvent>,
    pub unused: &'w [WriteReply],
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rejected {
    WriteBound,
    MissingFinalState,
    InvalidCompletedFold,
}
/// The callback receives only the completed fold's final immutable state,
/// never a resource handle, input or output schedule. Rust's FnOnce type
/// does not by itself prove purity: a source-bound caller must prove it.
/// A stopped acquisition/fold never invokes the callback or consumes output.
pub fn observe<'w, S: PartialEq, F, E>(
    result: fold::Report<S, F>,
    replies: &'w [WriteReply],
    format: impl FnOnce(&S) -> Result<ReportWords, E>,
) -> Result<Observation<'w, S, F, E>, Rejected> {
    if replies.len() > MAX_WRITE_REPLIES {
        return Err(Rejected::WriteBound);
    }
    let mut observation = Observation {
        fold: result,
        completion: Completion::FoldStopped,
        formatter_attempted: false,
        proposed: None,
        delivered: vec![],
        events: vec![],
        unused: replies,
    };
    if !matches!(
        observation.fold.completion,
        fold::Completion::Application(_)
    ) {
        return Ok(observation);
    }
    let state = observation
        .fold
        .final_state
        .as_ref()
        .ok_or(Rejected::MissingFinalState)?;
    // Check the completed observation's boundary before handing it to the
    // report callback. This is not a trusted proof token: source admission
    // must supply the actual independently executed verified fold.
    let acquired = &observation.fold.acquisition;
    use crate::file_validator_reference::OpenOutcome;
    if !matches!(observation.fold.completion,fold::Completion::Application(v) if v<=fold::MAX_APPLICATION_STATUS)
        || acquired
            .open
            .as_ref()
            .is_none_or(|o| o.outcome != OpenOutcome::Opened || o.path != fold::FIXED_PATH)
        || acquired
            .reads
            .last()
            .is_none_or(|r| r.status != 1 || r.actual != 0 || !r.bytes.is_empty())
    {
        return Err(Rejected::InvalidCompletedFold);
    }
    if acquired.live_resources.path
        || acquired.live_resources.main
        || acquired.live_resources.probe
        || acquired.live_resources.files != 0
        || !matches!(acquired.returned(), Some(0 | 1))
        || acquired.close != Some(crate::file_validator_reference::CloseStatus::Closed)
    {
        return Err(Rejected::InvalidCompletedFold);
    }
    let prefix = acquired
        .main_prefix
        .as_ref()
        .map_or(&[][..], |p| p.bytes.as_slice());
    let mut before = observation
        .fold
        .initial
        .as_ref()
        .ok_or(Rejected::InvalidCompletedFold)?;
    let mut attempted = vec![fold::Stage::Init];
    let chunks = prefix.chunks(fold::CHUNK_BYTES);
    if prefix.len() > 4096 || chunks.len() != observation.fold.transitions.len() {
        return Err(Rejected::InvalidCompletedFold);
    }
    for (i, (chunk, transition)) in chunks.zip(&observation.fold.transitions).enumerate() {
        let mut bytes = [0; fold::CHUNK_BYTES];
        bytes[..chunk.len()].copy_from_slice(chunk);
        if transition.chunk.offset != (i * fold::CHUNK_BYTES) as u64
            || transition.chunk.used != chunk.len() as u64
            || transition.chunk.bytes() != bytes
            || &transition.before != before
        {
            return Err(Rejected::InvalidCompletedFold);
        }
        before = &transition.after;
        attempted.push(fold::Stage::Step {
            offset: transition.chunk.offset,
        });
    }
    attempted.push(fold::Stage::Finish);
    if before != state || attempted != observation.fold.attempted {
        return Err(Rejected::InvalidCompletedFold);
    }
    observation.formatter_attempted = true;
    let words = match format(state) {
        Ok(w) => w,
        Err(e) => {
            observation.completion = Completion::FormatterError(e);
            return Ok(observation);
        }
    };
    observation.proposed = Some(words);
    if words.used > write::CAPACITY as u64 {
        observation.completion = Completion::InvalidExtent { used: words.used };
        return Ok(observation);
    }
    let bytes = words.bytes();
    // Only the proved/checked active prefix is supplied to the existing
    // independent writer. Inactive backing bytes can never be offered.
    let output =
        write::observe(&bytes[..words.used as usize], replies).map_err(|_| Rejected::WriteBound)?;
    observation.completion = Completion::Write(output.completion);
    observation.delivered = output.delivered;
    observation.events = output
        .events
        .into_iter()
        .map(|e| WriteEvent {
            offset: e.offset,
            requested: e.requested.to_vec(),
            reply: e.reply,
            accepted: e.accepted.to_vec(),
        })
        .collect();
    observation.unused = output.unused;
    Ok(observation)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::file_validator_reference::{
        CloseResponse, OpenResponse, ReadResponse, ReleaseOutcome, ReserveOutcome, Schedule,
    };
    use rable_mir::file_validator::FileValidatorPlan;
    use std::cell::Cell;
    fn run(open: OpenResponse) -> fold::Report<u64, ()> {
        let plan = FileValidatorPlan::canonical(fold::FIXED_PATH, 17).unwrap();
        fold::try_observe(
            &plan,
            Schedule {
                path_reserve: ReserveOutcome::Available,
                main_reserve: ReserveOutcome::Available,
                probe_reserve: ReserveOutcome::Available,
                open,
                reads: &[ReadResponse::Eof],
                close: CloseResponse::Closed,
                release: ReleaseOutcome::Released,
            },
            100_000,
            || Ok(42),
            |s, _| Ok(*s),
            |_| Ok(3),
        )
        .unwrap()
    }
    #[test]
    fn formatter_is_gated_and_distinguishes_empty_invalid_and_fallible_report() {
        let replies = [WriteReply::Error];
        let counter = Cell::new(0);
        let stopped = observe(run(OpenResponse::Denied), &replies, |_| {
            counter.set(counter.get() + 1);
            Ok::<_, ()>(ReportWords {
                lo: 0,
                hi: 0,
                used: 1,
            })
        })
        .unwrap();
        assert_eq!(counter.get(), 0);
        assert_eq!(stopped.completion, Completion::FoldStopped);
        assert_eq!(stopped.unused, &replies);
        let mut forged = run(OpenResponse::Opened);
        forged.acquisition.live_resources.main = true;
        assert!(matches!(
            observe(forged, &replies, |_| -> Result<ReportWords, ()> {
                panic!("malformed fold must not call formatter")
            }),
            Err(Rejected::InvalidCompletedFold)
        ));
        let empty = observe(run(OpenResponse::Opened), &replies, |s| {
            assert_eq!(*s, 42);
            counter.set(counter.get() + 1);
            Ok::<_, ()>(ReportWords {
                lo: u64::MAX,
                hi: u64::MAX,
                used: 0,
            })
        })
        .unwrap();
        assert_eq!(counter.get(), 1);
        assert_eq!(
            empty.completion,
            Completion::Write(WriteCompletion::Complete)
        );
        assert!(empty.events.is_empty() && empty.delivered.is_empty());
        assert_eq!(empty.unused, &replies);
        let invalid = observe(run(OpenResponse::Opened), &replies, |_| {
            Ok::<_, ()>(ReportWords {
                lo: 0,
                hi: 0,
                used: 17,
            })
        })
        .unwrap();
        assert_eq!(invalid.completion, Completion::InvalidExtent { used: 17 });
        assert_eq!(invalid.unused, &replies);
        let error = observe(run(OpenResponse::Opened), &replies, |_| {
            Err("formatter error")
        })
        .unwrap();
        assert_eq!(
            error.completion,
            Completion::FormatterError("formatter error")
        );
        assert!(error.delivered.is_empty() && error.events.is_empty());
        assert_eq!(error.unused, &replies);
    }
}
