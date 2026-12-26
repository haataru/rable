//! Independent ordinary pure-continuation proof. It binds a symbolic input
//! domain to an actual resolved helper, not a file acquisition or host action.
use crate::{Finding, Verdict, VerifiedProgram, verify};
use rable_mir::pure_prefix_continuation::{MAX_APPLICATION_STATUS, PurePrefixContinuation};
use rable_semantics::{Outcome, Value, execute};

const REFERENCE_FUEL: u64 = 100_000;

#[derive(Debug)]
pub enum PurePrefixContinuationError {
    Shape(String),
    Ordinary(Vec<Finding>),
}

/// The exact pure-only witness; the ordinary proof remains private. It grants
/// no authority to open/read a File, emit machine code or invoke a helper as
/// part of an effectful program. That requires a separate composed proof.
#[derive(Debug)]
pub struct VerifiedPurePrefixContinuation {
    plan: PurePrefixContinuation,
    ordinary: VerifiedProgram,
    findings: Vec<Finding>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ApplicationStatus(u8);
impl ApplicationStatus {
    pub fn value(self) -> u8 {
        self.0
    }
}

/// A disjoint numeric representation for a possible future composed outcome.
/// These are typed existing driver failure codes, not process-exit evidence
/// or a claim that any transport operation has taken place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum TransportStatus {
    ReadError = 2,
    OpenDenied = 3,
    Oversize = 4,
    AllocationDenied = 5,
    InvalidPath = 6,
    CloseError = 7,
}
impl TransportStatus {
    pub const fn from_driver_code(code: u8) -> Option<Self> {
        match code {
            2 => Some(Self::ReadError),
            3 => Some(Self::OpenDenied),
            4 => Some(Self::Oversize),
            5 => Some(Self::AllocationDenied),
            6 => Some(Self::InvalidPath),
            7 => Some(Self::CloseError),
            _ => None,
        }
    }
    pub const fn tagged_code(self) -> u8 {
        128 + self as u8
    }
}
// All possible typed transport discriminants have fixed, distinct values in
// the high range. The application upper bound is instead discharged by the
// symbolic ordinary wrapper proof over the whole selected input domain.
const _: () = {
    assert!(
        TransportStatus::ReadError.tagged_code() == 130
            && TransportStatus::ReadError.tagged_code() > MAX_APPLICATION_STATUS
    );
    assert!(TransportStatus::OpenDenied.tagged_code() == 131);
    assert!(TransportStatus::Oversize.tagged_code() == 132);
    assert!(TransportStatus::AllocationDenied.tagged_code() == 133);
    assert!(TransportStatus::InvalidPath.tagged_code() == 134);
    assert!(TransportStatus::CloseError.tagged_code() == 135);
};

#[derive(Debug, PartialEq, Eq)]
pub enum PurePrefixReferenceError {
    Shape(String),
    Domain,
    Trapped(String),
    StepLimit,
    UnexpectedReturn,
}

impl VerifiedPurePrefixContinuation {
    pub fn plan(&self) -> &PurePrefixContinuation {
        &self.plan
    }
    pub fn findings(&self) -> &[Finding] {
        &self.findings
    }

    /// Pure reference computation for explicitly supplied words only. These
    /// values are not authenticated File snapshots. No external operation or
    /// publication is authorized by interpreting this ordinary function.
    pub fn interpret_words(
        &self,
        lo: u64,
        hi: u64,
        used: u64,
    ) -> Result<ApplicationStatus, PurePrefixReferenceError> {
        let entries = self
            .plan
            .checked_entries()
            .map_err(PurePrefixReferenceError::Shape)?;
        if self.ordinary.program() != self.plan.projection() {
            return Err(PurePrefixReferenceError::Shape(
                "ordinary proof graph differs from exact continuation".into(),
            ));
        }
        if used > self.plan.limit() {
            return Err(PurePrefixReferenceError::Domain);
        }
        let input = [Value::U64(lo), Value::U64(hi), Value::U64(used)];
        match execute(
            self.plan.projection(),
            &entries.wrapper.name,
            &input,
            REFERENCE_FUEL,
        ) {
            Outcome::Returned(Value::U8(value)) if value <= MAX_APPLICATION_STATUS => {
                Ok(ApplicationStatus(value))
            }
            Outcome::Returned(_) => Err(PurePrefixReferenceError::UnexpectedReturn),
            Outcome::Trapped(reason) => Err(PurePrefixReferenceError::Trapped(reason)),
            Outcome::StepLimit => Err(PurePrefixReferenceError::StepLimit),
        }
    }
}

/// Verify the actual resolved ordinary graph and wrapper. The wrapper's only
/// requires is used<=N, not the helper's preconditions; the call obligation
/// must be proved for every word pair and every used in that domain. Its
/// ensures establishes result<=127, not a finite observed result set.
pub fn verify_pure_prefix_continuation(
    plan: &PurePrefixContinuation,
) -> Result<VerifiedPurePrefixContinuation, PurePrefixContinuationError> {
    let entries = plan
        .checked_entries()
        .map_err(PurePrefixContinuationError::Shape)?;
    let report = verify(plan.projection());
    if !report
        .findings
        .iter()
        .all(|finding| finding.verdict == Verdict::Proved)
        || ![&entries.helper.name, &entries.wrapper.name]
            .iter()
            .all(|name| {
                report
                    .findings
                    .iter()
                    .any(|finding| &finding.function == *name)
            })
        || !plan.projection().functions.iter().all(|f| {
            report
                .findings
                .iter()
                .any(|finding| finding.function == f.name)
        })
    {
        return Err(PurePrefixContinuationError::Ordinary(report.findings));
    }
    let Some(ordinary) = report.verified else {
        return Err(PurePrefixContinuationError::Ordinary(report.findings));
    };
    if ordinary.program() != plan.projection() {
        return Err(PurePrefixContinuationError::Shape(
            "proof does not own the exact resolved prefix continuation graph".into(),
        ));
    }
    Ok(VerifiedPurePrefixContinuation {
        plan: plan.clone(),
        ordinary,
        findings: report.findings,
    })
}
