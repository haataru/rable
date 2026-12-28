//! Checked composition of a pure ordinary file-fold projection with an
//! independently verified fixed-path bounded acquisition graph. This is
//! not a proof of a combined effectful source driver, runtime, native ABI
//! or executable. The reference invokes actual verified MIR only.
use crate::{
    FileValidatorProofError, Finding, Verdict, VerifiedFileValidator, VerifiedProgram, verify,
    verify_file_validator,
};
use rable_mir::{
    Function, Program, Ty,
    file_validator::{FileValidatorPlan, MAX_VALIDATOR_BYTES},
    pure_file_fold::{FileFoldEntries, PureFileFold},
};
use rable_semantics::{
    Outcome, Value,
    bounded_file_fold_reference::{self as reference, Chunk},
    execute,
    file_validator_reference::Schedule,
};

mod path_buffer;
mod path_image;
mod path_image_transport_comparison;
#[doc(hidden)]
pub use path_image_transport_comparison::compare_path_image_transport;
mod path_report;
mod private_abi;
mod report;
pub use path_buffer::{
    PathBufferComputation, PathBufferEvaluationError, PathBufferObservation, VerifiedPathBuffer,
    verify_path_buffer,
};
pub use path_image::{
    ImageWordObservation, PathImageEvaluationError, PathImageObservation, VerifiedPathImage,
    verify_path_image,
};
pub use path_report::{
    PathReportComputation, PathReportError, PathReportEvaluationError, PathReportObservation,
    PathReportProofError, PathReportTransition, VerifiedPathFileReport, verify_path_file_report,
};
pub use private_abi::{
    FileFoldBounds, FileFoldRootIndices, FileFoldScratch, MAX_FOLD_EXPLICIT_SLOT_BYTES,
    PrivateFileFoldAbi,
};
pub use report::{
    FileFoldOutputObservation, FileFoldOutputReferenceError, FileFoldReportEvaluationError,
    FileFoldReportProofError, FileFoldReportScratch, MAX_REPORT_SLOT_BYTES,
    PrivateFileFoldReportAbi, VerifiedFileFoldReport, WRITE_FAILURE_STATUS,
    verify_fixed_file_fold_report,
};

const ACQUISITION_FUEL: u64 = 100_000;
const PURE_CALL_FUEL: u64 = 100_000;
// The mathematical packing/transport domain must match the independently
// generated source proof wrappers. No silent widening of either component.
const _: () = assert!(
    rable_mir::pure_file_fold::MAX_CHUNK_BYTES == reference::CHUNK_BYTES as u64
        && rable_mir::pure_file_fold::MAX_APPLICATION_STATUS == reference::MAX_APPLICATION_STATUS
);

#[derive(Debug)]
pub enum FileFoldProofError {
    Shape(String),
    Acquisition(FileValidatorProofError),
    Ordinary(Vec<Finding>),
}

/// Private, immutable proof authority. No conversion to a public ordinary
/// token, effect graph, machine caller, preconstructed input or ABI.
#[derive(Debug)]
pub struct VerifiedFileFold {
    pure: PureFileFold,
    acquisition: VerifiedFileValidator,
    ordinary: VerifiedProgram,
    findings: Vec<Finding>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CopyFileFoldState {
    nominal: String,
    fields: Vec<Value>,
}

impl CopyFileFoldState {
    pub fn fields(&self) -> &[Value] {
        &self.fields
    }

    pub fn nominal(&self) -> &str {
        &self.nominal
    }

    fn from_value(value: Value, ty: &Ty) -> Result<Self, FileFoldEvaluationError> {
        let (
            Value::Record { name, fields },
            Ty::Record {
                name: expected,
                fields: schema,
            },
        ) = (value, ty)
        else {
            return Err(FileFoldEvaluationError::State);
        };
        if &name != expected
            || !(1..=8).contains(&schema.len())
            || fields.len() != schema.len()
            || fields
                .iter()
                .zip(schema)
                .any(|(v, (_, t))| !scalar_matches(v, t))
        {
            return Err(FileFoldEvaluationError::State);
        }
        Ok(Self {
            nominal: name,
            fields,
        })
    }

    fn encode(&self, ty: &Ty) -> Result<Value, FileFoldEvaluationError> {
        let Ty::Record { name, fields } = ty else {
            return Err(FileFoldEvaluationError::State);
        };
        if &self.nominal != name
            || !(1..=8).contains(&fields.len())
            || self.fields.len() != fields.len()
            || self
                .fields
                .iter()
                .zip(fields)
                .any(|(v, (_, t))| !scalar_matches(v, t))
        {
            return Err(FileFoldEvaluationError::State);
        }
        Ok(Value::Record {
            name: name.clone(),
            fields: self.fields.clone(),
        })
    }
}

fn scalar_matches(value: &Value, ty: &Ty) -> bool {
    matches!(
        (value, ty),
        (Value::I8(_), Ty::I8)
            | (Value::I16(_), Ty::I16)
            | (Value::I32(_), Ty::I32)
            | (Value::I64(_), Ty::I64)
            | (Value::U8(_), Ty::U8)
            | (Value::U16(_), Ty::U16)
            | (Value::U32(_), Ty::U32)
            | (Value::U64(_), Ty::U64)
            | (Value::Bool(_), Ty::Bool)
    )
}

#[derive(Debug, PartialEq, Eq)]
pub enum FileFoldEvaluationError {
    State,
    Chunk,
    Trapped { function: String, reason: String },
    Fuel { function: String },
    Finish,
}

pub type FileFoldReport = reference::Report<CopyFileFoldState, FileFoldEvaluationError>;

#[derive(Debug, PartialEq, Eq)]
pub enum FileFoldReferenceError {
    Binding(String),
    Reference(reference::Rejected),
}

fn invoke(
    graph: &Program,
    entry: &Function,
    args: &[Value],
) -> Result<Value, FileFoldEvaluationError> {
    match execute(graph, &entry.name, args, PURE_CALL_FUEL) {
        Outcome::Returned(value) => Ok(value),
        Outcome::Trapped(reason) => Err(FileFoldEvaluationError::Trapped {
            function: entry.name.clone(),
            reason,
        }),
        Outcome::StepLimit => Err(FileFoldEvaluationError::Fuel {
            function: entry.name.clone(),
        }),
    }
}

fn acquisition_scope(plan: &FileValidatorPlan) -> Result<(), String> {
    if plan.path != reference::FIXED_PATH || plan.limit > MAX_VALIDATOR_BYTES {
        return Err("file fold acquisition requires fixed input.txt and at most 4096 bytes".into());
    }
    Ok(())
}

/// Build the compiler-owned fixed acquisition plan for a checked standalone
/// pure fold. This does not read the runtime file or expose arbitrary paths.
/// The application source has no effectful acquisition driver: the compiler
/// owns it, and verification consumes both independently sealed components.
pub fn verify_fixed_file_fold(
    pure: &PureFileFold,
    limit: u64,
) -> Result<VerifiedFileFold, FileFoldProofError> {
    let acquisition =
        FileValidatorPlan::canonical(reference::FIXED_PATH, limit).map_err(|why| {
            FileFoldProofError::Shape(format!("fixed file fold acquisition: {why:?}"))
        })?;
    verify_file_fold(pure, &acquisition)
}
pub fn verify_file_fold(
    pure: &PureFileFold,
    acquisition: &FileValidatorPlan,
) -> Result<VerifiedFileFold, FileFoldProofError> {
    acquisition_scope(acquisition).map_err(FileFoldProofError::Shape)?;
    let acquisition =
        verify_file_validator(acquisition).map_err(FileFoldProofError::Acquisition)?;
    let entries = pure.checked_entries().map_err(FileFoldProofError::Shape)?;
    let report = verify(pure.projection());
    if !report
        .findings
        .iter()
        .all(|finding| finding.verdict == Verdict::Proved)
        || ![&entries.step.name, &entries.finish.name]
            .iter()
            .all(|name| {
                report
                    .findings
                    .iter()
                    .any(|finding| &finding.function == *name)
            })
    {
        return Err(FileFoldProofError::Ordinary(report.findings));
    }
    let Some(ordinary) = report.verified else {
        return Err(FileFoldProofError::Ordinary(report.findings));
    };
    let proof = VerifiedFileFold {
        pure: pure.clone(),
        acquisition,
        ordinary,
        findings: report.findings,
    };
    proof.checked_entries().map_err(FileFoldProofError::Shape)?;
    Ok(proof)
}

impl VerifiedFileFold {
    pub fn acquisition(&self) -> &VerifiedFileValidator {
        &self.acquisition
    }

    pub fn projection(&self) -> &Program {
        self.pure.projection()
    }

    pub fn findings(&self) -> &[Finding] {
        &self.findings
    }

    pub fn checked_entries(&self) -> Result<FileFoldEntries<'_>, String> {
        acquisition_scope(self.acquisition.plan())?;
        if self.acquisition.max_read_requests() != self.acquisition.plan().limit + 1
            || self.ordinary.program() != self.pure.projection()
            || self.findings.iter().any(|f| f.verdict != Verdict::Proved)
        {
            return Err("file fold proof differs from its checked components".into());
        }
        self.pure.checked_entries()
    }

    /// The only input is an abstract acquisition response schedule. No
    /// caller-supplied state, callbacks, entry names, byte snapshot or result.
    /// Both ordinary source wrappers are called on actual independently
    /// acquired chunk words, and no function is called on failed acquisition.
    /// Finite interpreter fuel is observation-only, not a wall-clock bound.
    pub fn interpret(
        &self,
        schedule: Schedule<'_>,
    ) -> Result<FileFoldReport, FileFoldReferenceError> {
        let entries = self
            .checked_entries()
            .map_err(FileFoldReferenceError::Binding)?;
        let graph = self.projection();
        let limit = self.acquisition.plan().limit;
        let check_chunk = |chunk: Chunk| {
            let used = usize::try_from(chunk.used).map_err(|_| FileFoldEvaluationError::Chunk)?;
            if !(1..=reference::CHUNK_BYTES).contains(&used)
                || !chunk.offset.is_multiple_of(reference::CHUNK_BYTES as u64)
                || chunk
                    .offset
                    .checked_add(chunk.used)
                    .is_none_or(|end| end > limit)
                || chunk.bytes()[used..].iter().any(|&b| b != 0)
            {
                return Err(FileFoldEvaluationError::Chunk);
            }
            Ok([
                Value::U64(chunk.lo),
                Value::U64(chunk.hi),
                Value::U64(chunk.used),
            ])
        };
        reference::try_observe(
            self.acquisition.plan(),
            schedule,
            ACQUISITION_FUEL,
            || CopyFileFoldState::from_value(invoke(graph, entries.init, &[])?, entries.state_ty),
            |state, chunk| {
                let [lo, hi, used] = check_chunk(chunk)?;
                let state = state.encode(entries.state_ty)?;
                let result = invoke(graph, entries.step, &[state, lo, hi, used])?;
                CopyFileFoldState::from_value(result, entries.state_ty)
            },
            |state| {
                let state = state.encode(entries.state_ty)?;
                match invoke(graph, entries.finish, &[state])? {
                    Value::U8(result) if result <= reference::MAX_APPLICATION_STATUS => Ok(result),
                    _ => Err(FileFoldEvaluationError::Finish),
                }
            },
        )
        .map_err(FileFoldReferenceError::Reference)
    }
}
