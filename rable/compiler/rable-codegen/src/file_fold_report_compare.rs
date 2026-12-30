//! Source/reference comparison for the private one-byte report machine
//! model. The actual observer independently supplies the completed writes,
//! formatter words and prior fold transcript. No executable can be admitted.
use rable_logic::file_fold::{FileFoldOutputObservation, WRITE_FAILURE_STATUS};
use rable_semantics::{
    FileFoldReportObservation, FileValidatorPolicy, ReportWriteReply,
    bounded_file_report_reference::{Completion, WriteCompletion, WriteReply},
};

pub(crate) fn compare_report(
    p: FileValidatorPolicy<'_>,
    reference: &FileFoldOutputObservation<'_>,
    actual: &FileFoldReportObservation,
) -> Result<(), String> {
    let (application, source_exit) =
        crate::file_fold_compare::compare_fold_trace(p, &reference.fold, &actual.fold)?;
    let proposed = reference.proposed.map(|w| [w.lo, w.hi, w.used]);
    if actual.words != proposed
        || reference.unused.len() != actual.unused_writes
        || actual.writes.len() != reference.events.len()
    {
        return Err("file fold report proposal or write schedule differs".into());
    }
    for (decoded, abstract_event) in actual.writes.iter().zip(&reference.events) {
        // The reference writer proposes the entire remaining active suffix;
        // the first machine profile actually offers only its first byte.
        // Compare only completed one-byte responses, never coerce a wider
        // positive abstract write into one native operation.
        let expected = match abstract_event.reply {
            WriteReply::Progress(1) => ReportWriteReply::Success,
            WriteReply::ZeroProgress => ReportWriteReply::ZeroProgress,
            WriteReply::Error => ReportWriteReply::Error,
            _ => return Err("non-unit abstract write outside machine report profile".into()),
        };
        let byte = abstract_event
            .requested
            .first()
            .copied()
            .ok_or("report write has empty active suffix")?;
        if expected != decoded.reply
            || byte != decoded.byte
            || (expected == ReportWriteReply::Success && abstract_event.accepted != [byte])
            || (expected != ReportWriteReply::Success && !abstract_event.accepted.is_empty())
        {
            return Err("file fold report completed write differs".into());
        }
    }
    let delivered = actual
        .writes
        .iter()
        .filter(|w| w.reply == ReportWriteReply::Success)
        .map(|w| w.byte)
        .collect::<Vec<_>>();
    if delivered != reference.delivered {
        return Err("file fold report delivered active prefix differs".into());
    }
    let exit = match &reference.completion {
        Completion::FoldStopped
            if !application
                && !reference.formatter_attempted
                && proposed.is_none()
                && actual.writes.is_empty() =>
        {
            source_exit
        }
        Completion::Write(WriteCompletion::Complete)
            if application && reference.formatter_attempted && proposed.is_some() =>
        {
            source_exit
        }
        Completion::Write(WriteCompletion::ZeroProgress | WriteCompletion::WriteError)
            if application && reference.formatter_attempted && proposed.is_some() =>
        {
            WRITE_FAILURE_STATUS
        }
        _ => {
            return Err(
                "file fold report observation incomplete, malformed or outside profile".into(),
            );
        }
    };
    if actual.fold.file.elf.exit_arg != u64::from(exit) || actual.fold.file.elf.exit != exit {
        return Err(
            "file fold report combined exit differs from reference transport/write status".into(),
        );
    }
    Ok(())
}
