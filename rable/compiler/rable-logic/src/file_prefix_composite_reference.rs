//! Staged composite reference observation: an actual checked FilePrefixPlan
//! and abstract schedule feed an independently verified ordinary continuation.
//! The separately sealed composition can also be reference-observed through
//! its exact retained source partitions. Neither route admits host execution,
//! a public command, a preconstructed Ready value, or an executable.
use crate::{
    file_prefix_composite::{CompositeCase, CompositeReturn, VerifiedFilePrefixComposite},
    file_prefix_rule::{CloseOutcome, PackedPrefix, Reason, check_packed_snapshot},
    pure_prefix_continuation::{
        ApplicationStatus, PurePrefixReferenceError, TransportStatus,
        VerifiedPurePrefixContinuation,
    },
};
use rable_mir::file_prefix::{self, FilePrefixError, FilePrefixPlan};
use rable_semantics::file_prefix_reference::{
    self, CloseStatus, Completion, CopyPrefix, Fault, Incomplete, LiveResources, OpenOutcome,
    Region, Report, Schedule,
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
    observe_composition(plan, schedule, continuation, acquisition_fuel, None)
}

fn observe_composition<'a>(
    plan: &'a FilePrefixPlan,
    schedule: Schedule<'a>,
    continuation: &VerifiedPurePrefixContinuation,
    acquisition_fuel: u64,
    source_proof: Option<&VerifiedFilePrefixComposite>,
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
    if let Some(proof) = source_proof {
        // Bind the actual acquisition observation to its sealed symbolic
        // terminal *before* any helper is invoked.
        let _ = checked_observed_case(proof, &acquisition)?;
    }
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

// Determine an actual terminal reason from the independently recorded
// acquisition events, not from its numeric result or the proof case list.
// This is an observation check, not another proof constructor.
fn observed_reason(report: &Report) -> Option<Reason> {
    if report.path_reserved == Some(false) {
        return Some(Reason::PathReserveDenied);
    }
    if report.open.as_ref()?.outcome == OpenOutcome::Denied {
        return Some(Reason::OpenDenied);
    }
    if report.main_reserved == Some(false) {
        return Some(Reason::MainReserveDenied);
    }
    if report.probe_reserved == Some(false) {
        return Some(Reason::ProbeReserveDenied);
    }
    let last = report.reads.last()?;
    Some(match (last.region, last.status) {
        (Region::Main, 1) => Reason::MainEof,
        (Region::Main, 2) => Reason::MainError,
        (Region::Probe, 0) => Reason::ProbeData,
        (Region::Probe, 1) => Reason::ProbeEof,
        (Region::Probe, 2) => Reason::ProbeError,
        _ => return None,
    })
}

fn checked_observed_case<'p>(
    proof: &'p VerifiedFilePrefixComposite,
    report: &Report,
) -> Result<Option<&'p CompositeCase>, CompositeRejected> {
    let mismatch = CompositeRejected::Observation(
        "actual acquisition observation differs from its sealed symbolic cases",
    );
    if matches!(
        report.completion,
        Completion::Incomplete(_) | Completion::Fault(_)
    ) {
        return Ok(None);
    }
    if !fully_closed(report) {
        return Err(mismatch);
    }
    let reason = observed_reason(report).ok_or(CompositeRejected::Observation(
        "ordinary acquisition observation lacks terminal reason",
    ))?;
    let close = report.close.map(|value| match value {
        CloseStatus::Closed => CloseOutcome::Closed,
        CloseStatus::Error => CloseOutcome::Error,
    });
    let mut matching = proof
        .cases()
        .iter()
        .filter(|case| case.reason == reason && case.close == close);
    let case = matching.next().ok_or(CompositeRejected::Observation(
        "ordinary acquisition terminal not covered by sealed proof",
    ))?;
    if matching.next().is_some() {
        return Err(mismatch);
    }
    match (case.returned, report.completion) {
        (CompositeReturn::Application { max_used, .. }, Completion::Ready(input))
            if input.used <= max_used =>
        {
            Ok(Some(case))
        }
        (CompositeReturn::Transport { code, .. }, Completion::Failed(raw)) if raw == code as u8 => {
            Ok(Some(case))
        }
        _ => Err(mismatch),
    }
}

fn recheck_proved_observation(
    proof: &VerifiedFilePrefixComposite,
    report: &CompositeReport,
) -> Result<(), CompositeRejected> {
    let mismatch = CompositeRejected::Observation(
        "actual composite observation differs from its sealed symbolic cases",
    );
    // Incomplete or abnormal observations have no ordinary return and are
    // never filled in from a symbolic case. No invocation is permitted here.
    let Some(case) = checked_observed_case(proof, &report.acquisition)? else {
        let same = match (report.acquisition.completion, &report.completion) {
            (
                Completion::Incomplete(expected),
                CompositeCompletion::AcquisitionIncomplete(actual),
            ) => expected == *actual,
            (Completion::Fault(expected), CompositeCompletion::AcquisitionFault(actual)) => {
                expected == *actual
            }
            _ => false,
        };
        return if same && report.helper_calls == 0 && report.helper_input.is_none() {
            Ok(())
        } else {
            Err(mismatch)
        };
    };
    match (
        case.returned,
        report.acquisition.completion,
        &report.completion,
    ) {
        (
            CompositeReturn::Application {
                max_used,
                max_result,
            },
            Completion::Ready(input),
            CompositeCompletion::Application(value),
        ) if input.used <= max_used
            && value.value() <= max_result
            && report.helper_calls == 1
            && report.helper_input == Some(input) =>
        {
            Ok(())
        }
        // A finite ordinary evaluation can exhaust its observation budget.
        // Keep this diagnostic distinctly non-returning even when the proof
        // established the abstract ordinary result relation.
        (
            CompositeReturn::Application { max_used, .. },
            Completion::Ready(input),
            CompositeCompletion::ContinuationError(_),
        ) if input.used <= max_used
            && report.helper_calls == 1
            && report.helper_input == Some(input) =>
        {
            Ok(())
        }
        (
            CompositeReturn::Transport { code, result },
            Completion::Failed(raw),
            CompositeCompletion::Transport(actual),
        ) if raw == code as u8
            && *actual == code
            && result == actual.tagged_code()
            && report.helper_calls == 0
            && report.helper_input.is_none() =>
        {
            Ok(())
        }
        _ => Err(mismatch),
    }
}

/// Reference-observe an actual sealed standalone composition with supplied
/// abstract responses. Both exact subproofs come from the retained whole
/// source; no independent driver, helper or acquired words are supplied.
/// The result is a finite reference observation (not a new proof or host
/// action). Ordinary observed terminal classes must agree with the sealed
/// symbolic proof; incomplete/faulted schedules retain their diagnostics.
pub fn interpret_verified_file_prefix_composite<'a>(
    proof: &'a VerifiedFilePrefixComposite,
    schedule: Schedule<'a>,
    acquisition_fuel: u64,
) -> Result<CompositeReport, CompositeRejected> {
    let plan = proof.acquisition().plan();
    if plan != proof.source().acquisition().plan()
        || proof.continuation().plan() != proof.source().continuation()
    {
        return Err(CompositeRejected::Observation(
            "sealed source partitions differ from owned proofs",
        ));
    }
    let report = observe_composition(
        plan,
        schedule,
        proof.continuation(),
        acquisition_fuel,
        Some(proof),
    )?;
    recheck_proved_observation(proof, &report)?;
    Ok(report)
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
