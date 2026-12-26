//! Verify the exact source continuation for the entire symbolic completed
//! read domain. No enumeration of line contents and no native proof token.
use crate::{Finding, Verdict, verify};
use rable_mir::pure_line_io::{self as profile, PureLineIo};
use rable_semantics::bounded_line_reference::{
    Incomplete, LineKind, LineObservation, ReadOutcome, observe,
};
use rable_semantics::{Outcome, Value, execute};

/// The ordinary reference evaluator uses bounded fuel, not a claim that any
/// verified total program will finish in this operational budget.
pub(crate) const REFERENCE_FUEL: u64 = 100_000;

#[derive(Debug, PartialEq, Eq)]
pub enum LineIoReferenceError {
    Incomplete(Incomplete),
    DomainMismatch,
    Trapped(String),
    UnexpectedReturn,
    StepLimit,
}

/// An interpretation of supplied completed replies, not executable admission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineIoReferenceResult<'a> {
    pub observation: LineObservation<'a>,
    pub result: u64,
}

// Recheck the framing profile boundary, including the exact numeric kind
// mapping. The interpreter additionally evaluates the actual generated MIR
// requires, not this check as a substitute for them.
pub(crate) fn checked_arguments(
    observation: &LineObservation<'_>,
) -> Result<[Value; 4], LineIoReferenceError> {
    let code = observation.kind.code();
    let used = observation.used;
    if used > profile::CAPACITY
        || observation.attempts == 0
        || observation.attempts > profile::MAX_READS
        || observation.consumed > observation.attempts
        || match observation.kind {
            LineKind::Lf => {
                code != profile::LF
                    || observation.attempts != used + 1
                    || observation.consumed != observation.attempts
            }
            LineKind::PartialEof => {
                code != profile::PARTIAL_EOF
                    || used == 0
                    || observation.attempts != used + 1
                    || observation.consumed != used
            }
            LineKind::EmptyEof => {
                code != profile::EMPTY_EOF
                    || used != 0
                    || observation.attempts != 1
                    || observation.consumed != 0
            }
            LineKind::Overflow => {
                code != profile::OVERLONG
                    || used != profile::CAPACITY
                    || observation.attempts != profile::MAX_READS
                    || observation.consumed != observation.attempts
            }
            LineKind::ReadError => {
                code != profile::READ_ERROR
                    || observation.attempts != used + 1
                    || observation.consumed != used
            }
        }
    {
        return Err(LineIoReferenceError::DomainMismatch);
    }
    // Never use the parser sentinel here: the actual source continuation owns
    // the raw read binding and executes its own classification logic.
    Ok([
        Value::U64(observation.lo),
        Value::U64(observation.hi),
        Value::U64(u64::from(used)),
        Value::U8(code),
    ])
}

#[derive(Debug)]
pub struct LineIoProof {
    plan: PureLineIo,
    findings: Vec<Finding>,
}

impl LineIoProof {
    pub fn plan(&self) -> &PureLineIo {
        &self.plan
    }

    /// Interpret only an observation derived from the supplied replies; a
    /// caller cannot substitute an already fabricated transport tuple or
    /// select a different function/graph after obtaining the proof.
    pub fn interpret<'a>(
        &self,
        replies: &'a [ReadOutcome],
    ) -> Result<LineIoReferenceResult<'a>, LineIoReferenceError> {
        let observation = observe(replies).map_err(LineIoReferenceError::Incomplete)?;
        let arguments = checked_arguments(&observation)?;
        let result = match execute(self.plan.projection(), "main", &arguments, REFERENCE_FUEL) {
            Outcome::Returned(Value::U64(result)) => result,
            Outcome::Returned(_) => return Err(LineIoReferenceError::UnexpectedReturn),
            Outcome::Trapped(reason) => return Err(LineIoReferenceError::Trapped(reason)),
            Outcome::StepLimit => return Err(LineIoReferenceError::StepLimit),
        };
        Ok(LineIoReferenceResult {
            observation,
            result,
        })
    }

    pub fn findings(&self) -> &[Finding] {
        &self.findings
    }
}

pub fn verify_pure_line_io(plan: &PureLineIo) -> Result<LineIoProof, Vec<Finding>> {
    let report = verify(plan.projection());
    if report.verified.is_none()
        || !report.findings.iter().all(|f| f.verdict == Verdict::Proved)
        || !report.findings.iter().any(|f| f.function == "main")
    {
        return Err(report.findings);
    }
    // Discard the ordinary proof token. There is intentionally no conversion
    // of this symbolic continuation into an admitted I/O executable.
    Ok(LineIoProof {
        plan: plan.clone(),
        findings: report.findings,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_status_boundary_preserves_physical_length_and_rejects_mismatch() {
        let replies = [ReadOutcome::Byte(b'X'); 17];
        let mut observation = observe(&replies).unwrap();
        assert_eq!(
            checked_arguments(&observation).unwrap(),
            [
                Value::U64(u64::from_le_bytes([b'X'; 8])),
                Value::U64(u64::from_le_bytes([b'X'; 8])),
                Value::U64(16),
                Value::U8(profile::OVERLONG),
            ]
        );
        observation.used = 17;
        assert_eq!(
            checked_arguments(&observation),
            Err(LineIoReferenceError::DomainMismatch)
        );
        observation.used = 16;
        observation.attempts = 16;
        assert_eq!(
            checked_arguments(&observation),
            Err(LineIoReferenceError::DomainMismatch)
        );
        let mut empty = observe(&[ReadOutcome::Eof]).unwrap();
        empty.kind = LineKind::PartialEof;
        assert_eq!(
            checked_arguments(&empty),
            Err(LineIoReferenceError::DomainMismatch)
        );
    }
}
