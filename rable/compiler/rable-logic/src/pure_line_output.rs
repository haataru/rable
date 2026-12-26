//! Checked aggregate line output interpretation. The output is a value
//! produced by the actual ordinary continuation, not a host write.
use crate::pure_line_io::{LineIoReferenceError, REFERENCE_FUEL, checked_arguments};
use crate::{Finding, Verdict, verify};
use rable_mir::Ty;
use rable_mir::pure_line_output::PureLineOutput;
use rable_semantics::bounded_line_reference::{LineObservation, ReadOutcome, observe};
use rable_semantics::bounded_report_write::{
    ReportObservation, ReportTooLong, WriteReply, observe as observe_report_write,
};
use rable_semantics::{Outcome, Value, execute};

#[derive(Debug)]
pub struct LineOutputProof {
    plan: PureLineOutput,
    findings: Vec<Finding>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineOutputValue {
    bytes: [u8; 16],
    used: u8,
    status: u8,
}

impl LineOutputValue {
    pub fn lo(&self) -> u64 {
        u64::from_le_bytes(self.bytes[..8].try_into().expect("eight low bytes"))
    }
    pub fn hi(&self) -> u64 {
        u64::from_le_bytes(self.bytes[8..].try_into().expect("eight high bytes"))
    }
    pub fn used(&self) -> u8 {
        self.used
    }
    pub fn status(&self) -> u8 {
        self.status
    }

    /// Canonical initialized words split into 16 little-endian octets.
    /// Only the checked extent is a proposed output prefix.
    pub fn bytes(&self) -> [u8; 16] {
        self.bytes
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineOutputObservation<'a> {
    input: LineObservation<'a>,
    output: LineOutputValue,
}

impl<'a> LineOutputObservation<'a> {
    pub fn input(&self) -> &LineObservation<'a> {
        &self.input
    }
    pub fn output(&self) -> &LineOutputValue {
        &self.output
    }

    /// Observe only the active report returned by the exact checked ordinary
    /// continuation. Padding is not offered for writing. The supplied replies
    /// describe abstract completed operations, not a host stream.
    pub fn observe_write<'o, 'r>(
        &'o self,
        replies: &'r [WriteReply],
    ) -> Result<LineOutputWriteObservation<'o, 'r>, ReportTooLong> {
        let write =
            observe_report_write(&self.output.bytes[..usize::from(self.output.used)], replies)?;
        Ok(LineOutputWriteObservation {
            source_status: self.output.status,
            write,
        })
    }
}

/// The ordinary returned status remains distinct from modeled write
/// completion, failure or inconclusiveness. This is not a process exit code
/// for the combined operation or an executable admission token.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineOutputWriteObservation<'o, 'r> {
    source_status: u8,
    write: ReportObservation<'o, 'r>,
}

impl<'o, 'r> LineOutputWriteObservation<'o, 'r> {
    pub fn source_status(&self) -> u8 {
        self.source_status
    }
    pub fn write(&self) -> &ReportObservation<'o, 'r> {
        &self.write
    }
}

#[derive(Debug)]
pub enum LineOutputError {
    Shape(String),
    Ordinary(Vec<Finding>),
}

#[derive(Debug, PartialEq, Eq)]
pub enum LineOutputReferenceError {
    Input(LineIoReferenceError),
    Shape(String),
    UnexpectedReturn,
    InvalidExtent,
    Trapped(String),
    StepLimit,
}

impl LineOutputProof {
    pub fn plan(&self) -> &PureLineOutput {
        &self.plan
    }
    pub fn findings(&self) -> &[Finding] {
        &self.findings
    }

    pub fn interpret<'a>(
        &self,
        replies: &'a [ReadOutcome],
    ) -> Result<LineOutputObservation<'a>, LineOutputReferenceError> {
        let input = observe(replies).map_err(|why| {
            LineOutputReferenceError::Input(LineIoReferenceError::Incomplete(why))
        })?;
        let args = checked_arguments(&input).map_err(LineOutputReferenceError::Input)?;
        let entry = self
            .plan
            .checked_entry()
            .map_err(LineOutputReferenceError::Shape)?;
        let Ty::Record { name: expected, .. } = &entry.ret else {
            return Err(LineOutputReferenceError::UnexpectedReturn);
        };
        let returned = execute(self.plan.projection(), &entry.name, &args, REFERENCE_FUEL);
        let Value::Record { name, fields } = (match returned {
            Outcome::Returned(v) => v,
            Outcome::Trapped(why) => return Err(LineOutputReferenceError::Trapped(why)),
            Outcome::StepLimit => return Err(LineOutputReferenceError::StepLimit),
        }) else {
            return Err(LineOutputReferenceError::UnexpectedReturn);
        };
        if &name != expected {
            return Err(LineOutputReferenceError::UnexpectedReturn);
        }
        let [
            Value::U64(lo),
            Value::U64(hi),
            Value::U64(used),
            Value::U8(status),
        ] = fields.as_slice()
        else {
            return Err(LineOutputReferenceError::UnexpectedReturn);
        };
        if *used > 16 {
            return Err(LineOutputReferenceError::InvalidExtent);
        }
        let mut bytes = [0; 16];
        bytes[..8].copy_from_slice(&lo.to_le_bytes());
        bytes[8..].copy_from_slice(&hi.to_le_bytes());
        let output = LineOutputValue {
            bytes,
            used: u8::try_from(*used).map_err(|_| LineOutputReferenceError::InvalidExtent)?,
            status: *status,
        };
        Ok(LineOutputObservation { input, output })
    }
}

pub fn verify_pure_line_output(plan: &PureLineOutput) -> Result<LineOutputProof, LineOutputError> {
    let entry = plan.checked_entry().map_err(LineOutputError::Shape)?;
    let report = verify(plan.projection());
    if report.verified.is_none()
        || !report.findings.iter().all(|f| f.verdict == Verdict::Proved)
        || !report.findings.iter().any(|f| f.function == entry.name)
    {
        return Err(LineOutputError::Ordinary(report.findings));
    }
    // Discard the ordinary token. This is a typed mathematical return value,
    // not a scalar or aggregate executable entry or stdout admission.
    Ok(LineOutputProof {
        plan: plan.clone(),
        findings: report.findings,
    })
}
