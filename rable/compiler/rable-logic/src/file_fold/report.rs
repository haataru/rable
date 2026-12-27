//! Source-bound final report model. Independent checked fold and independently
//! verified formatter are composed on the exact immutable final State. This
//! yields mathematical output observations only, never native/host admission.
use super::*;
mod private_abi;
pub use private_abi::{
    FileFoldReportScratch, MAX_REPORT_SLOT_BYTES, PrivateFileFoldReportAbi, WRITE_FAILURE_STATUS,
};
use rable_mir::pure_file_fold::PureFileFoldReport;
use rable_semantics::bounded_file_report_reference::{self as output, ReportWords, WriteReply};

#[derive(Debug)]
pub enum FileFoldReportProofError {
    Fold(FileFoldProofError),
    Shape(String),
    Ordinary(Vec<Finding>),
}
#[derive(Debug, PartialEq, Eq)]
pub enum FileFoldReportEvaluationError {
    Evaluation(FileFoldEvaluationError),
    UnexpectedReturn,
    InvalidExtent,
}
#[derive(Debug, PartialEq, Eq)]
pub enum FileFoldOutputReferenceError {
    Fold(FileFoldReferenceError),
    Shape(String),
    Output(output::Rejected),
}

pub type FileFoldOutputObservation<'w> = output::Observation<
    'w,
    CopyFileFoldState,
    FileFoldEvaluationError,
    FileFoldReportEvaluationError,
>;

/// Separate model-only authority. The ordinary proof cannot be extracted or
/// used as a public report emitter. The canonical acquisition and ordinary
/// source binding are immutable across interpretation.
#[derive(Debug)]
pub struct VerifiedFileFoldReport {
    source: PureFileFoldReport,
    fold: VerifiedFileFold,
    ordinary: VerifiedProgram,
    findings: Vec<Finding>,
}

pub fn verify_fixed_file_fold_report(
    source: &PureFileFoldReport,
    limit: u64,
) -> Result<VerifiedFileFoldReport, FileFoldReportProofError> {
    let entry = source
        .checked_entry()
        .map_err(FileFoldReportProofError::Shape)?;
    let fold =
        verify_fixed_file_fold(source.fold(), limit).map_err(FileFoldReportProofError::Fold)?;
    let report = verify(source.projection());
    if !report
        .findings
        .iter()
        .all(|finding| finding.verdict == Verdict::Proved)
        || !report
            .findings
            .iter()
            .any(|finding| finding.function == entry.name)
    {
        return Err(FileFoldReportProofError::Ordinary(report.findings));
    }
    let Some(ordinary) = report.verified else {
        return Err(FileFoldReportProofError::Ordinary(report.findings));
    };
    Ok(VerifiedFileFoldReport {
        source: source.clone(),
        fold,
        ordinary,
        findings: report.findings,
    })
}

impl VerifiedFileFoldReport {
    pub fn findings(&self) -> &[Finding] {
        &self.findings
    }
    pub fn interpret<'w>(
        &self,
        reads: Schedule<'_>,
        writes: &'w [WriteReply],
    ) -> Result<FileFoldOutputObservation<'w>, FileFoldOutputReferenceError> {
        if writes.len() > output::MAX_WRITE_REPLIES {
            return Err(FileFoldOutputReferenceError::Output(
                output::Rejected::WriteBound,
            ));
        }
        let report = self
            .source
            .checked_entry()
            .map_err(FileFoldOutputReferenceError::Shape)?;
        if self.ordinary.program() != self.source.projection()
            || self.fold.pure != *self.source.fold()
            || self.findings.iter().any(|f| f.verdict != Verdict::Proved)
        {
            return Err(FileFoldOutputReferenceError::Shape(
                "file fold report proof differs from exact source".into(),
            ));
        }
        let entries = self
            .fold
            .checked_entries()
            .map_err(FileFoldOutputReferenceError::Shape)?;
        let result = self
            .fold
            .interpret(reads)
            .map_err(FileFoldOutputReferenceError::Fold)?;
        output::observe(result, writes, |state| {
            let state = state
                .encode(entries.state_ty)
                .map_err(FileFoldReportEvaluationError::Evaluation)?;
            let returned = invoke(self.source.projection(), report, &[state])
                .map_err(FileFoldReportEvaluationError::Evaluation)?;
            let (Value::Record { name, fields }, Ty::Record { name: expected, .. }) =
                (returned, &report.ret)
            else {
                return Err(FileFoldReportEvaluationError::UnexpectedReturn);
            };
            if &name != expected {
                return Err(FileFoldReportEvaluationError::UnexpectedReturn);
            }
            let [Value::U64(lo), Value::U64(hi), Value::U64(used)] = fields.as_slice() else {
                return Err(FileFoldReportEvaluationError::UnexpectedReturn);
            };
            if *used > rable_mir::pure_file_fold::MAX_CHUNK_BYTES {
                return Err(FileFoldReportEvaluationError::InvalidExtent);
            }
            Ok(ReportWords {
                lo: *lo,
                hi: *hi,
                used: *used,
            })
        })
        .map_err(FileFoldOutputReferenceError::Output)
    }
}
