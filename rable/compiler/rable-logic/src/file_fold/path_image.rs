//! Model-only exact source compile, pack and word-at-index composition.
use super::path_buffer::evaluate_packed;
use super::*;
use rable_mir::pure_file_fold::{
    PATH_BUFFER_MAX_INPUT, PATH_IMAGE_MAX_BYTES, PATH_IMAGE_WORDS, PathImage,
};
use rable_semantics::path_file_report_reference as transport;

const _: () = assert!(PATH_IMAGE_MAX_BYTES == transport::OutputCapacity::Image312.bytes());
#[derive(Debug)]
pub struct VerifiedPathImage {
    source: PathImage,
    ordinary: VerifiedPathBuffer,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ImageWordObservation {
    pub index: u64,
    pub bits: u64,
    pub total: u64,
    pub error: u8,
}

#[derive(Debug, Eq, PartialEq)]
pub enum PathImageEvaluationError {
    Compile(PathBufferEvaluationError),
    Ordinary(FileFoldEvaluationError),
    Shape,
    BytecodeExtent(u64),
    PackMismatch,
    Emitter {
        index: u64,
        error: u8,
    },
    Extent {
        index: u64,
        expected: u64,
        actual: u64,
    },
    InactiveWord(u64),
}

#[derive(Debug, Eq, PartialEq)]
pub struct PathImageObservation {
    pub transport: transport::Report<PathImageEvaluationError>,
    pub compile: Option<PathBufferComputation>,
    pub packed: Option<[u64; 4]>,
    pub words: Vec<ImageWordObservation>,
}
pub fn verify_path_image(source: &PathImage) -> Result<VerifiedPathImage, PathReportProofError> {
    source
        .checked_entries()
        .map_err(PathReportProofError::Shape)?;
    let ordinary = verify_path_buffer(source.buffer())?;
    // Pack may be contract-free, but its complete verified total body is
    // checked in the exact graph. Emit and its wrapper must have obligations.
    if !ordinary
        .findings()
        .iter()
        .any(|f| f.function == "emit_word")
        || !ordinary
            .findings()
            .iter()
            .any(|f| f.function == "__rable_path_image_emit")
    {
        return Err(PathReportProofError::Ordinary(ordinary.findings().to_vec()));
    }
    Ok(VerifiedPathImage {
        source: source.clone(),
        ordinary,
    })
}

impl VerifiedPathImage {
    pub fn findings(&self) -> &[Finding] {
        self.ordinary.findings()
    }
    pub fn interpret(
        &self,
        schedule: transport::Schedule<'_>,
    ) -> Result<PathImageObservation, PathReportError> {
        let entries = self
            .source
            .checked_entries()
            .map_err(PathReportError::Binding)?;
        self.ordinary.check_binding(self.source.buffer())?;
        let mut compile = None;
        let mut packed = None;
        let mut observed = vec![];
        let graph = self.source.projection();
        let transport = transport::observe_with_capacity(
            PATH_BUFFER_MAX_INPUT,
            transport::OutputCapacity::Image312,
            schedule,
            |bytes| {
                let program = evaluate_packed(graph, entries.compile, bytes)
                    .map_err(PathImageEvaluationError::Compile)?;
                let used = program.output_used;
                let source_words = program.output_words;
                let error = program.error;
                compile = Some(program);
                if error != 0 {
                    return Err(PathImageEvaluationError::Compile(
                        PathBufferEvaluationError::Compiler(error),
                    ));
                }
                if !(4..=32).contains(&used) || used % 2 != 0 {
                    return Err(PathImageEvaluationError::BytecodeExtent(used));
                }
                let code = invoke(
                    graph,
                    entries.pack,
                    &[Value::Array(
                        source_words.iter().copied().map(Value::U16).collect(),
                    )],
                )
                .map_err(PathImageEvaluationError::Ordinary)?;
                let Value::Array(values) = code else {
                    return Err(PathImageEvaluationError::Shape);
                };
                if values.len() != 4 {
                    return Err(PathImageEvaluationError::Shape);
                }
                let mut lanes = [0u64; 4];
                for (dst, value) in lanes.iter_mut().zip(values) {
                    let Value::U64(word) = value else {
                        return Err(PathImageEvaluationError::Shape);
                    };
                    *dst = word;
                }
                // Independent observed equality, not a host replacement payload.
                let expected: Vec<_> = source_words.iter().flat_map(|w| w.to_le_bytes()).collect();
                let actual: Vec<_> = lanes.iter().flat_map(|w| w.to_le_bytes()).collect();
                if expected != actual {
                    return Err(PathImageEvaluationError::PackMismatch);
                }
                packed = Some(lanes);
                let total = 184 + 8 * (used / 2);
                let mut output = Vec::with_capacity(total as usize);
                // At most 39 independent, metered pure calls on the SAME retained
                // packed words and used. Observe inactive words too. No output
                // file is created if any word fails or disagrees about extent.
                for index in 0..PATH_IMAGE_WORDS as u64 {
                    let returned = invoke(
                        graph,
                        entries.emit,
                        &[
                            Value::Array(lanes.iter().copied().map(Value::U64).collect()),
                            Value::U64(used),
                            Value::U64(index),
                        ],
                    )
                    .map_err(PathImageEvaluationError::Ordinary)?;
                    let (Value::Record { name, fields }, Ty::Record { name: expected, .. }) =
                        (returned, &entries.emit.ret)
                    else {
                        return Err(PathImageEvaluationError::Shape);
                    };
                    let [Value::U64(bits), Value::U64(size), Value::U8(error)] = fields.as_slice()
                    else {
                        return Err(PathImageEvaluationError::Shape);
                    };
                    if &name != expected {
                        return Err(PathImageEvaluationError::Shape);
                    }
                    observed.push(ImageWordObservation {
                        index,
                        bits: *bits,
                        total: *size,
                        error: *error,
                    });
                    if *error != 0 {
                        return Err(PathImageEvaluationError::Emitter {
                            index,
                            error: *error,
                        });
                    }
                    if *size != total {
                        return Err(PathImageEvaluationError::Extent {
                            index,
                            expected: total,
                            actual: *size,
                        });
                    }
                    if index < total / 8 {
                        output.extend_from_slice(&bits.to_le_bytes());
                    } else if *bits != 0 {
                        return Err(PathImageEvaluationError::InactiveWord(index));
                    }
                }
                Ok((0, output))
            },
        )
        .map_err(PathReportError::Transport)?;
        Ok(PathImageObservation {
            transport,
            compile,
            packed,
            words: observed,
        })
    }
}
