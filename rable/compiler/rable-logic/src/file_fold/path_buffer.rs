//! Exact ordinary proof binding for a model-only packed input/output path pair.
use super::*;
use rable_mir::pure_file_fold::{PATH_BUFFER_MAX_INPUT, PATH_BUFFER_MAX_OUTPUT, PathBuffer};
use rable_semantics::path_file_report_reference as transport;

const _: () = assert!(
    PATH_BUFFER_MAX_INPUT == transport::MAX_INPUT
        && PATH_BUFFER_MAX_OUTPUT == transport::OutputCapacity::Buffer32.bytes()
);

#[derive(Debug)]
pub struct VerifiedPathBuffer {
    source: PathBuffer,
    ordinary: VerifiedProgram,
    findings: Vec<Finding>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum PathBufferEvaluationError {
    Ordinary(FileFoldEvaluationError),
    Shape,
    Extent(u64),
    Compiler(u8),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PathBufferComputation {
    pub input_words: [u64; 8],
    pub input_used: u64,
    pub output_words: [u16; 16],
    pub output_used: u64,
    pub error: u8,
}

#[derive(Debug, PartialEq, Eq)]
pub struct PathBufferObservation {
    pub transport: transport::Report<PathBufferEvaluationError>,
    pub computation: Option<PathBufferComputation>,
}

pub fn verify_path_buffer(source: &PathBuffer) -> Result<VerifiedPathBuffer, PathReportProofError> {
    let entry = source
        .checked_entry()
        .map_err(PathReportProofError::Shape)?;
    let checked = verify(source.projection());
    if checked
        .findings
        .iter()
        .any(|f| f.verdict != Verdict::Proved)
        || !checked.findings.iter().any(|f| f.function == entry.name)
        || !checked.findings.iter().any(|f| f.function == "compile")
    {
        return Err(PathReportProofError::Ordinary(checked.findings));
    }
    let Some(ordinary) = checked.verified else {
        return Err(PathReportProofError::Ordinary(checked.findings));
    };
    Ok(VerifiedPathBuffer {
        source: source.clone(),
        ordinary,
        findings: checked.findings,
    })
}

impl VerifiedPathBuffer {
    pub fn findings(&self) -> &[Finding] {
        &self.findings
    }

    pub(super) fn check_binding(&self, source: &PathBuffer) -> Result<(), PathReportError> {
        if self.source != *source
            || self.ordinary.program() != source.projection()
            || self.findings.iter().any(|f| f.verdict != Verdict::Proved)
        {
            return Err(PathReportError::Binding(
                "path buffer proof differs from exact source".into(),
            ));
        }
        Ok(())
    }

    /// The only runtime data are the modeled paths and replies. The exact
    /// active output bytes come from the verified ordinary callback result
    /// after successful EOF and input close, not from a host payload.
    pub fn interpret(
        &self,
        schedule: transport::Schedule<'_>,
    ) -> Result<PathBufferObservation, PathReportError> {
        let entry = self
            .source
            .checked_entry()
            .map_err(PathReportError::Binding)?;
        self.check_binding(&self.source)?;
        let mut computation = None;
        let transport = transport::observe_with_capacity(
            PATH_BUFFER_MAX_INPUT,
            transport::OutputCapacity::Buffer32,
            schedule,
            |bytes| {
                let result = evaluate_packed(self.source.projection(), entry, bytes)?;
                let error = result.error;
                if error != 0 {
                    computation = Some(result);
                    return Err(PathBufferEvaluationError::Compiler(error));
                }
                let active = result
                    .output_words
                    .iter()
                    .flat_map(|w| w.to_le_bytes())
                    .take(result.output_used as usize)
                    .collect::<Vec<_>>();
                computation = Some(result);
                Ok((0, active))
            },
        )
        .map_err(PathReportError::Transport)?;
        Ok(PathBufferObservation {
            transport,
            computation,
        })
    }
}

pub(super) fn evaluate_packed(
    graph: &Program,
    entry: &Function,
    bytes: &[u8],
) -> Result<PathBufferComputation, PathBufferEvaluationError> {
    if bytes.len() > PATH_BUFFER_MAX_INPUT {
        return Err(PathBufferEvaluationError::Shape);
    }
    let mut padded = [0; PATH_BUFFER_MAX_INPUT];
    padded[..bytes.len()].copy_from_slice(bytes);
    let input_words = std::array::from_fn(|i| {
        u64::from_le_bytes(padded[8 * i..8 * i + 8].try_into().expect("exact lane"))
    });
    let input_used = bytes.len() as u64;
    let returned = invoke(
        graph,
        entry,
        &[
            Value::Array(input_words.iter().copied().map(Value::U64).collect()),
            Value::U64(input_used),
        ],
    )
    .map_err(PathBufferEvaluationError::Ordinary)?;
    let (Value::Record { name, fields }, Ty::Record { name: expected, .. }) =
        (returned, &entry.ret)
    else {
        return Err(PathBufferEvaluationError::Shape);
    };
    let [Value::Array(words), Value::U64(used), Value::U8(error)] = fields.as_slice() else {
        return Err(PathBufferEvaluationError::Shape);
    };
    if &name != expected || words.len() != 16 {
        return Err(PathBufferEvaluationError::Shape);
    }
    if *used > PATH_BUFFER_MAX_OUTPUT as u64 {
        return Err(PathBufferEvaluationError::Extent(*used));
    }
    let mut output_words = [0u16; 16];
    for (dst, value) in output_words.iter_mut().zip(words) {
        let Value::U16(word) = value else {
            return Err(PathBufferEvaluationError::Shape);
        };
        *dst = *word;
    }
    Ok(PathBufferComputation {
        input_words,
        input_used,
        output_words,
        output_used: *used,
        error: *error,
    })
}
