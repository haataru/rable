//! Staged composite reference observation: an actual checked FilePrefixPlan
//! and abstract schedule feed an independently verified ordinary continuation.
//! No source-bound driver proof, host execution, public command or executable
//! admission. In particular callers cannot submit a preconstructed Ready value.
use crate::{
    file_prefix_rule::{PackedPrefix, check_packed_snapshot},
    pure_prefix_continuation::{
        ApplicationStatus, PurePrefixReferenceError, TransportStatus,
        VerifiedPurePrefixContinuation,
    },
};
use rable_mir::file_prefix::{self, FilePrefixError, FilePrefixPlan};
use rable_semantics::file_prefix_reference::{
    self, CloseStatus, Completion, CopyPrefix, Fault, Incomplete, LiveResources, OpenOutcome,
    Report, Schedule,
};

#[derive(Debug, PartialEq, Eq)]
pub enum CompositeRejected {
    TypedPlan(FilePrefixError),
    BoundMismatch { acquisition: u64, continuation: u64 },
    ContinuationShape(String),
    Acquisition(file_prefix_reference::Rejected),
    Observation(&'static str),
}

#[derive(Debug, PartialEq, Eq)]
pub enum CompositeCompletion {
    Application(ApplicationStatus),
    Transport(TransportStatus),
    AcquisitionIncomplete(Incomplete),
    AcquisitionFault(Fault),
    /// A valid acquired snapshot reached the pure reference evaluator, but
    /// that evaluator failed or exhausted its finite observation budget.
    /// Never a successful application or an ordinary transport failure.
    ContinuationError(PurePrefixReferenceError),
}

#[derive(Debug, PartialEq, Eq)]
pub struct CompositeReport {
    pub acquisition: Report,
    pub completion: CompositeCompletion,
    /// Count of actual calls to the pure reference evaluator, not claimed
    /// machine calls. A continuation error still records the one attempt.
    pub helper_calls: u8,
    /// Only the exact independently acquired Ready lanes supplied to that
    /// call. On any non-Ready transport outcome this is absent, even if a
    /// snapshot was formed earlier and discarded on close failure.
    pub helper_input: Option<CopyPrefix>,
}

fn fully_closed(report: &Report) -> bool {
    report.live_resources
        == LiveResources {
            path: false,
            main: false,
            probe: false,
            files: 0,
        }
}

fn recheck_ready(
    plan: &FilePrefixPlan,
    report: &Report,
    input: CopyPrefix,
) -> Result<(), CompositeRejected> {
    if !fully_closed(report)
        || report.close != Some(CloseStatus::Closed)
        || !report.copied_before_cleanup
        || report.blocks.last() != Some(&plan.cutpoints.ready)
        || !report.reads.last().is_some_and(|r| r.status == 1)
        || !report
            .open
            .as_ref()
            .is_some_and(|o| o.outcome == OpenOutcome::Opened && o.path == plan.path)
        || report.path_reserved != Some(true)
        || report.path_valid != Some(true)
        || report.main_reserved != Some(true)
        || report.probe_reserved != Some(true)
    {
        return Err(CompositeRejected::Observation(
            "Ready lacks exact EOF, successful close and resource cleanup evidence",
        ));
    }
    let (Some(path), Some(main), Some(probe)) = (
        &report.path_prefix,
        &report.main_prefix,
        &report.probe_prefix,
    ) else {
        return Err(CompositeRejected::Observation(
            "missing initialized owner observations for Ready",
        ));
    };
    if path.bytes != plan.path
        || path.capacity != plan.path.len() as u64
        || main.capacity != plan.limit
        || probe.capacity != 1
        || !probe.bytes.is_empty()
        || path.allocation == main.allocation
        || path.allocation == probe.allocation
        || main.allocation == probe.allocation
        || input.used != main.bytes.len() as u64
    {
        return Err(CompositeRejected::Observation(
            "Ready owner snapshots or extent differ",
        ));
    }
    // The staged acquisition interpreter expresses packing via shifts. Check
    // the same actual initialized bytes against the independent local value
    // relation (little-endian lanes and zero inactive suffix), never against
    // an invented caller-supplied snapshot.
    check_packed_snapshot(
        plan.limit,
        &main.bytes,
        PackedPrefix {
            lo: input.lo,
            hi: input.hi,
            used: input.used,
        },
    )
    .map_err(|_| {
        CompositeRejected::Observation("Ready words differ from acquired initialized prefix")
    })
}

/// Reference-observe one supplied schedule on the actual staged typed graph.
/// Both graph and pure witness must agree on N before any schedule is used.
/// The result is a finite reference observation only, not a composed proof
/// token, I/O admission, host file access or publication.
pub fn interpret_staged_prefix_continuation<'a>(
    plan: &'a FilePrefixPlan,
    schedule: Schedule<'a>,
    continuation: &VerifiedPurePrefixContinuation,
    acquisition_fuel: u64,
) -> Result<CompositeReport, CompositeRejected> {
    file_prefix::check(plan).map_err(CompositeRejected::TypedPlan)?;
    if plan.limit != continuation.plan().limit() {
        return Err(CompositeRejected::BoundMismatch {
            acquisition: plan.limit,
            continuation: continuation.plan().limit(),
        });
    }
    continuation
        .plan()
        .checked_entries()
        .map_err(CompositeRejected::ContinuationShape)?;
    let acquisition =
        file_prefix_reference::run_checked_file_prefix(plan, schedule, acquisition_fuel)
            .map_err(CompositeRejected::Acquisition)?;
    let (completion, helper_calls, helper_input) = match acquisition.completion {
        Completion::Ready(input) => {
            recheck_ready(plan, &acquisition, input)?;
            let completion = match continuation.interpret_words(input.lo, input.hi, input.used) {
                Ok(value) => CompositeCompletion::Application(value),
                Err(error) => CompositeCompletion::ContinuationError(error),
            };
            (completion, 1, Some(input))
        }
        Completion::Failed(code) => {
            if !fully_closed(&acquisition) {
                return Err(CompositeRejected::Observation(
                    "ordinary failed acquisition retained live resources",
                ));
            }
            let status = TransportStatus::from_driver_code(code).ok_or(
                CompositeRejected::Observation("unexpected ordinary transport code"),
            )?;
            (CompositeCompletion::Transport(status), 0, None)
        }
        Completion::Incomplete(incomplete) => (
            CompositeCompletion::AcquisitionIncomplete(incomplete),
            0,
            None,
        ),
        Completion::Fault(fault) => (CompositeCompletion::AcquisitionFault(fault), 0, None),
    };
    Ok(CompositeReport {
        acquisition,
        completion,
        helper_calls,
        helper_input,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_semantics::file_prefix_reference::{
        CloseResponse, OpenResponse, ReadResponse, ReleaseOutcome, ReserveOutcome,
    };

    #[test]
    fn ready_recheck_rejects_substituted_words_or_discarded_snapshot() {
        let plan = FilePrefixPlan::canonical(1).unwrap();
        let report = file_prefix_reference::run_checked_file_prefix(
            &plan,
            Schedule {
                path_reserve: ReserveOutcome::Available,
                open: OpenResponse::Opened,
                main_reserve: ReserveOutcome::Available,
                probe_reserve: ReserveOutcome::Available,
                reads: &[ReadResponse::Data(b"x"), ReadResponse::Eof],
                close: CloseResponse::Closed,
                release: ReleaseOutcome::Released,
            },
            10_000,
        )
        .unwrap();
        let Completion::Ready(copy) = report.completion else {
            panic!("fixture must complete")
        };
        recheck_ready(&plan, &report, copy).unwrap();
        assert!(
            recheck_ready(
                &plan,
                &report,
                CopyPrefix {
                    lo: copy.lo ^ 1,
                    ..copy
                }
            )
            .is_err()
        );
        assert!(recheck_ready(&plan, &report, CopyPrefix { hi: 1, ..copy }).is_err());
        assert!(recheck_ready(&plan, &report, CopyPrefix { used: 0, ..copy }).is_err());
        let mut discarded = report;
        discarded.close = Some(CloseStatus::Error);
        assert!(recheck_ready(&plan, &discarded, copy).is_err());
    }
}
