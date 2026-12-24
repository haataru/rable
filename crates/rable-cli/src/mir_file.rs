//! Canonical artifact identity only. Decoding must never provide an admission
//! token or an executable path; a match says only that typed source lowering
//! produced exactly the same canonical MIR bytes.
use crate::report_json::quoted;
use rable_mir::{MAX_ARTIFACT_BYTES, Program, decode_program, encode_program};
use std::fmt::Write as _;
use std::fs;
use std::io::Read;
use std::path::Path;

pub(crate) fn emit(source: &Path, output: &Path) -> Result<u8, String> {
    let program = super::load_mir(source).map_err(|e| e.human(source))?;
    let bytes = encode_program(&program).map_err(|e| format!("encoding MIR: {e}"))?;
    // Check codec self-consistency before publishing bytes. This is a
    // structural roundtrip, not an independent proof of the lowered program.
    let decoded = decode_program(&bytes).map_err(|e| format!("decoding emitted MIR: {e}"))?;
    if decoded != program
        || encode_program(&decoded).map_err(|e| format!("re-encoding MIR: {e}"))? != bytes
    {
        return Err("emitted MIR failed exact canonical roundtrip".into());
    }
    super::write_artifact(output, &bytes)?;
    println!(
        "emitted canonical typed MIR {} ({} bytes; not verified)",
        output.display(),
        bytes.len()
    );
    Ok(0)
}

#[derive(Debug)]
enum Outcome {
    Match {
        bytes: usize,
    },
    Different {
        source_bytes: usize,
        artifact_bytes: usize,
        first_difference: usize,
    },
    Error {
        stage: &'static str,
        message: String,
    },
}

impl Outcome {
    fn status(&self) -> &'static str {
        match self {
            Self::Match { .. } => "match",
            Self::Different { .. } => "different",
            Self::Error { .. } => "error",
        }
    }

    fn failure(&self) -> Option<String> {
        match self {
            Self::Match { .. } => None,
            Self::Different {
                source_bytes,
                artifact_bytes,
                first_difference,
            } => Some(format!(
                "canonical MIR differs from newly lowered source (source {source_bytes} bytes, artifact {artifact_bytes} bytes, first differing byte {first_difference})"
            )),
            Self::Error { stage, message } => Some(format!("{stage}: {message}")),
        }
    }

    fn document(&self, source: &Path, artifact: &Path) -> String {
        let mut out = String::from("{\"schema_version\":1,\"source\":");
        quoted(&mut out, &source.to_string_lossy());
        out.push_str(",\"artifact\":");
        quoted(&mut out, &artifact.to_string_lossy());
        out.push_str(",\"status\":");
        quoted(&mut out, self.status());
        // Artifact equality is deliberately never a proof or admission.
        out.push_str(",\"proof_checked\":false,\"admitted\":false");
        match self {
            Self::Match { bytes } => {
                let _ = write!(
                    out,
                    ",\"source_bytes\":{bytes},\"artifact_bytes\":{bytes},\"first_difference\":null,\"stage\":null,\"message\":null"
                );
            }
            Self::Different {
                source_bytes,
                artifact_bytes,
                first_difference,
            } => {
                let _ = write!(
                    out,
                    ",\"source_bytes\":{source_bytes},\"artifact_bytes\":{artifact_bytes},\"first_difference\":{first_difference},\"stage\":\"compare\",\"message\":"
                );
                quoted(&mut out, "canonical MIR differs from newly lowered source");
            }
            Self::Error { stage, message } => {
                out.push_str(",\"source_bytes\":null,\"artifact_bytes\":null,\"first_difference\":null,\"stage\":");
                quoted(&mut out, stage);
                out.push_str(",\"message\":");
                quoted(&mut out, message);
            }
        }
        out.push('}');
        out
    }
}

fn read_bounded(path: &Path) -> Result<Vec<u8>, String> {
    let metadata = fs::metadata(path).map_err(|e| format!("reading {}: {e}", path.display()))?;
    if !metadata.is_file() {
        return Err(format!("{} is not a regular file", path.display()));
    }
    if metadata.len() > MAX_ARTIFACT_BYTES as u64 {
        return Err(format!(
            "{} exceeds the {MAX_ARTIFACT_BYTES}-byte MIR artifact limit",
            path.display()
        ));
    }
    let file = fs::File::open(path).map_err(|e| format!("opening {}: {e}", path.display()))?;
    let mut bytes = Vec::new();
    file.take((MAX_ARTIFACT_BYTES + 1) as u64)
        .read_to_end(&mut bytes)
        .map_err(|e| format!("reading {}: {e}", path.display()))?;
    if bytes.len() > MAX_ARTIFACT_BYTES {
        return Err(format!(
            "{} exceeds the {MAX_ARTIFACT_BYTES}-byte MIR artifact limit",
            path.display()
        ));
    }
    Ok(bytes)
}

fn canonical_artifact(path: &Path) -> Result<(Program, Vec<u8>), (&'static str, String)> {
    let bytes = read_bounded(path).map_err(|e| ("artifact", e))?;
    let decoded = decode_program(&bytes).map_err(|e| ("decode", e.to_string()))?;
    let canonical = encode_program(&decoded).map_err(|e| ("re-encode", e.to_string()))?;
    if canonical != bytes {
        return Err((
            "re-encode",
            "decoded MIR did not reproduce the exact canonical artifact bytes".into(),
        ));
    }
    Ok((decoded, bytes))
}

fn first_difference(left: &[u8], right: &[u8]) -> Option<usize> {
    left.iter()
        .zip(right)
        .position(|(a, b)| a != b)
        .or_else(|| (left.len() != right.len()).then_some(left.len().min(right.len())))
}

fn compare(source: &Path, artifact: &Path) -> Result<Outcome, (&'static str, String)> {
    // Decode/re-encode the artifact independently of freshly lowering the
    // source. A valid structural decode is insufficient: compare both the
    // exact current bytes and exact typed values.
    let (decoded, actual) = canonical_artifact(artifact)?;
    let program = super::load_mir(source).map_err(|e| ("source", e.human(source)))?;
    let expected = encode_program(&program).map_err(|e| ("encode", e.to_string()))?;
    match (first_difference(&expected, &actual), decoded == program) {
        (None, true) => Ok(Outcome::Match {
            bytes: expected.len(),
        }),
        (Some(first_difference), false) => Ok(Outcome::Different {
            source_bytes: expected.len(),
            artifact_bytes: actual.len(),
            first_difference,
        }),
        // Either case would violate codec injectivity or determinism. Do
        // not present an inconsistency as an ordinary source difference.
        _ => Err((
            "compare",
            "canonical byte and typed MIR equality disagree".into(),
        )),
    }
}

pub(crate) fn check(source: &Path, artifact: &Path, json: bool) -> Result<u8, String> {
    let outcome = compare(source, artifact)
        .unwrap_or_else(|(stage, message)| Outcome::Error { stage, message });
    if json {
        println!("{}", outcome.document(source, artifact));
        return Ok(u8::from(!matches!(outcome, Outcome::Match { .. })));
    }
    if let Some(message) = outcome.failure() {
        return Err(message);
    }
    println!(
        "canonical typed MIR matches {} (source {}; not verified)",
        artifact.display(),
        source.display()
    );
    Ok(0)
}

#[cfg(test)]
mod tests {
    use super::{Outcome, first_difference};
    use std::path::Path;

    #[test]
    fn exact_mismatch_reports_byte_or_prefix_end() {
        assert_eq!(first_difference(b"abc", b"abc"), None);
        assert_eq!(first_difference(b"abc", b"abx"), Some(2));
        assert_eq!(first_difference(b"abc", b"ab"), Some(2));
        assert_eq!(first_difference(b"", b"a"), Some(0));
    }

    #[test]
    fn matching_json_never_claims_verified_admission() {
        let report =
            Outcome::Match { bytes: 42 }.document(Path::new("source.rb"), Path::new("a.rmir"));
        assert!(report.contains("\"status\":\"match\",\"proof_checked\":false,\"admitted\":false"));
        assert!(report.contains("\"source_bytes\":42,\"artifact_bytes\":42"));
    }
}
