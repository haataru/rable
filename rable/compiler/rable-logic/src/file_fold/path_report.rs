//! Model-only source/transport composition for the runtime path pair.
//! The proof covers the exact ordinary computation contracts; the separate
//! transport is a bounded mathematical reference, not a proof of host IO,
//! startup argument handling, native File capabilities or executable code.
use super::*;
use rable_mir::pure_file_fold::{
    PATH_REPORT_MAX_INPUT, PATH_REPORT_MAX_OUTPUT, PATH_REPORT_MAX_PATH, PathFileReport,
};
use rable_semantics::{
    bounded_file_report_reference::ReportWords, path_file_report_reference as transport,
};

const _: () = assert!(
    PATH_REPORT_MAX_INPUT == transport::MAX_INPUT
        && PATH_REPORT_MAX_PATH == transport::MAX_PATH
        && PATH_REPORT_MAX_OUTPUT == transport::MAX_OUTPUT
        && transport::CHUNK as u64 == rable_mir::pure_file_fold::MAX_CHUNK_BYTES
);

#[derive(Debug)]
pub enum PathReportProofError {
    Shape(String),
    Ordinary(Vec<Finding>),
}

#[derive(Debug, PartialEq, Eq)]
pub enum PathReportError {
    Binding(String),
    Transport(transport::Rejected),
}

#[derive(Debug, PartialEq, Eq)]
pub enum PathReportEvaluationError {
    Ordinary(FileFoldEvaluationError),
    FormatterShape,
    FormatterExtent(u64),
}

impl From<FileFoldEvaluationError> for PathReportEvaluationError {
    fn from(value: FileFoldEvaluationError) -> Self {
        Self::Ordinary(value)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathReportTransition {
    pub chunk: Chunk,
    pub before: CopyFileFoldState,
    pub after: CopyFileFoldState,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathReportComputation {
    pub initial: CopyFileFoldState,
    pub transitions: Vec<PathReportTransition>,
    pub final_state: CopyFileFoldState,
    pub application_status: u8,
    pub report: ReportWords,
}

#[derive(Debug, PartialEq, Eq)]
pub struct PathReportObservation {
    pub transport: transport::Report<PathReportEvaluationError>,
    pub computation: Option<PathReportComputation>,
}

/// Private source-owned ordinary proof, with finite observation authority
/// only. No constructor from caller-provided function/state/output bytes,
/// and no conversion to native/public executable admission.
#[derive(Debug)]
pub struct VerifiedPathFileReport {
    source: PathFileReport,
    fold_ordinary: VerifiedProgram,
    report_ordinary: VerifiedProgram,
    findings: Vec<Finding>,
}

pub fn verify_path_file_report(
    source: &PathFileReport,
) -> Result<VerifiedPathFileReport, PathReportProofError> {
    source.checked().map_err(PathReportProofError::Shape)?;
    let fold = source.report().fold();
    let entries = fold
        .checked_entries()
        .map_err(PathReportProofError::Shape)?;
    let report_entry = source
        .report()
        .checked_entry()
        .map_err(PathReportProofError::Shape)?;
    let fold_verified = verify(fold.projection());
    if !fold_verified
        .findings
        .iter()
        .all(|f| f.verdict == Verdict::Proved)
        || ![&entries.step.name, &entries.finish.name]
            .iter()
            .all(|name| fold_verified.findings.iter().any(|f| &f.function == *name))
    {
        return Err(PathReportProofError::Ordinary(fold_verified.findings));
    }
    let Some(fold_ordinary) = fold_verified.verified else {
        return Err(PathReportProofError::Ordinary(fold_verified.findings));
    };
    let report_verified = verify(source.report().projection());
    if !report_verified
        .findings
        .iter()
        .all(|f| f.verdict == Verdict::Proved)
        || !report_verified
            .findings
            .iter()
            .any(|f| f.function == report_entry.name)
    {
        return Err(PathReportProofError::Ordinary(report_verified.findings));
    }
    let Some(report_ordinary) = report_verified.verified else {
        return Err(PathReportProofError::Ordinary(report_verified.findings));
    };
    let mut findings = fold_verified.findings;
    findings.extend(report_verified.findings);
    let sealed = VerifiedPathFileReport {
        source: source.clone(),
        fold_ordinary,
        report_ordinary,
        findings,
    };
    sealed.check().map_err(PathReportProofError::Shape)?;
    Ok(sealed)
}

impl VerifiedPathFileReport {
    pub fn findings(&self) -> &[Finding] {
        &self.findings
    }

    fn check(&self) -> Result<(), String> {
        self.source.checked()?;
        if self.fold_ordinary.program() != self.source.report().fold().projection()
            || self.report_ordinary.program() != self.source.report().projection()
            || self.findings.iter().any(|f| f.verdict != Verdict::Proved)
        {
            return Err("path report exact source proof differs".into());
        }
        Ok(())
    }

    /// The caller can supply only the modeled runtime path pair and IO
    /// replies. Every output byte comes from the actual verified formatter
    /// applied to the verified fold of the acknowledged input. Short read
    /// partitioning never changes pure 16-byte chunk boundaries.
    pub fn interpret(
        &self,
        schedule: transport::Schedule<'_>,
    ) -> Result<PathReportObservation, PathReportError> {
        self.check().map_err(PathReportError::Binding)?;
        let fold = self.source.report().fold();
        let entries = fold.checked_entries().map_err(PathReportError::Binding)?;
        let formatter = self
            .source
            .report()
            .checked_entry()
            .map_err(PathReportError::Binding)?;
        let mut computation = None;
        let transport = transport::observe(self.source.input_limit(), schedule, |bytes| {
            let initial = CopyFileFoldState::from_value(
                invoke(fold.projection(), entries.init, &[])?,
                entries.state_ty,
            )?;
            let mut state = initial.clone();
            let mut transitions = Vec::new();
            for (i, active) in bytes.chunks(transport::CHUNK).enumerate() {
                let mut padded = [0; transport::CHUNK];
                padded[..active.len()].copy_from_slice(active);
                let lo = u64::from_le_bytes(padded[..8].try_into().expect("exact lane"));
                let hi = u64::from_le_bytes(padded[8..].try_into().expect("exact lane"));
                let used = active.len() as u64;
                let chunk = Chunk {
                    offset: (i * transport::CHUNK) as u64,
                    lo,
                    hi,
                    used,
                };
                let result = invoke(
                    fold.projection(),
                    entries.step,
                    &[
                        state.encode(entries.state_ty)?,
                        Value::U64(lo),
                        Value::U64(hi),
                        Value::U64(used),
                    ],
                )?;
                let after = CopyFileFoldState::from_value(result, entries.state_ty)?;
                transitions.push(PathReportTransition {
                    chunk,
                    before: state,
                    after: after.clone(),
                });
                state = after;
            }
            let application_status = match invoke(
                fold.projection(),
                entries.finish,
                &[state.encode(entries.state_ty)?],
            )? {
                Value::U8(v) if v <= reference::MAX_APPLICATION_STATUS => v,
                _ => return Err(FileFoldEvaluationError::Finish.into()),
            };
            let returned = invoke(
                self.source.report().projection(),
                formatter,
                &[state.encode(entries.state_ty)?],
            )?;
            let (Value::Record { name, fields }, Ty::Record { name: expected, .. }) =
                (returned, &formatter.ret)
            else {
                return Err(PathReportEvaluationError::FormatterShape);
            };
            if &name != expected {
                return Err(PathReportEvaluationError::FormatterShape);
            }
            let [Value::U64(lo), Value::U64(hi), Value::U64(used)] = fields.as_slice() else {
                return Err(PathReportEvaluationError::FormatterShape);
            };
            if *used > transport::MAX_OUTPUT as u64 {
                return Err(PathReportEvaluationError::FormatterExtent(*used));
            }
            let words = ReportWords {
                lo: *lo,
                hi: *hi,
                used: *used,
            };
            let active = words.bytes()[..*used as usize].to_vec();
            computation = Some(PathReportComputation {
                initial,
                transitions,
                final_state: state,
                application_status,
                report: words,
            });
            Ok((application_status, active))
        })
        .map_err(PathReportError::Transport)?;
        Ok(PathReportObservation {
            transport,
            computation,
        })
    }
}
