//! Opt-in finite proof for closed initialized-value sequence graphs.
//! No backend consumes the proof token; this action never emits or
//! executes a program.
use super::{project, report_json};
use rable_logic::{OwnedSequenceProofError, VerifiedOwnedSequence, verify_owned_sequence};
use std::fmt::Write as _;
use std::path::Path;

#[derive(Debug)]
enum Failure {
    Source(report_json::FrontEndFailure),
    Proof(OwnedSequenceProofError),
}

impl Failure {
    fn status(&self) -> &'static str {
        match self {
            Self::Proof(
                OwnedSequenceProofError::OutOfBounds { .. }
                | OwnedSequenceProofError::UnexpectedReturn { .. },
            ) => "refuted",
            Self::Proof(
                OwnedSequenceProofError::ResourceLimit
                | OwnedSequenceProofError::OutsideProfile { .. },
            ) => "unknown",
            _ => "error",
        }
    }

    fn describe(&self, path: &Path) -> String {
        match self {
            Self::Source(failure) => failure.human(path),
            Self::Proof(error) => format!("initialized sequence proof: {error:?}"),
        }
    }
}

type Verification = Result<VerifiedOwnedSequence, Failure>;

const DESCRIPTION: &str = "Every modeled ordinary growth outcome preserves initialized typed ownership and meets the declared return relation. Executable admission is not implemented for this profile.";

fn checked(path: &Path) -> Verification {
    let (program, allowed_returns) = project::load_sequence(path).map_err(Failure::Source)?;
    verify_owned_sequence(&program, &allowed_returns).map_err(Failure::Proof)
}

fn json_report(path: &Path, result: &Verification) -> String {
    let verified = result.is_ok();
    let status = match result {
        Ok(_) => "verified",
        Err(error) => error.status(),
    };
    let mut out = String::from(
        "{\"schema_version\":1,\"profile\":\"closed-initialized-sequence-proof-only\",\"file\":",
    );
    report_json::quoted(&mut out, &path.to_string_lossy());
    out.push_str(",\"status\":");
    report_json::quoted(&mut out, status);
    let _ = write!(
        out,
        ",\"admitted\":false,\"proof_verified\":{verified},\"execution_supported\":false"
    );
    match result {
        Ok(proof) => {
            let _ = write!(
                out,
                ",\"normal_paths\":{},\"observed_return_count\":{},\"proof_work\":{},\"peak_owners\":{},\"peak_cells\":{}",
                proof.normal_paths(),
                proof.observed_returns().len(),
                proof.proof_work(),
                proof.bounds().peak_owners,
                proof.bounds().peak_cells
            );
        }
        // No proof token means no complete proof statistics.
        Err(_) => out.push_str(",\"normal_paths\":null,\"observed_return_count\":null,\"proof_work\":null,\"peak_owners\":null,\"peak_cells\":null"),
    }
    out.push_str(",\"diagnostics\":[");
    let source_failure = match result {
        Err(Failure::Source(failure)) => Some(failure),
        _ => None,
    };
    report_json::diagnostics(&mut out, source_failure);
    out.push_str("],\"findings\":[");
    if source_failure.is_none() {
        out.push_str("{\"id\":1,\"function\":\"main\",\"obligation\":");
        match result {
            Ok(_) => report_json::quoted(&mut out, DESCRIPTION),
            Err(error) => report_json::quoted(&mut out, &error.describe(path)),
        }
        out.push_str(",\"status\":");
        report_json::quoted(&mut out, if verified { "proved" } else { status });
        // The proof errors expose exact typed values and sites, not a
        // complete replay schedule. Do not invent counterexample inputs.
        out.push_str(",\"counterexample\":[]}");
    }
    out.push_str("]}");
    out
}

pub(super) fn verify(path: &Path, json: bool) -> Result<u8, String> {
    let result = checked(path);
    if json {
        println!("{}", json_report(path, &result));
        return Ok(if result.is_ok() { 0 } else { 1 });
    }
    match result {
        Ok(proof) => {
            println!("{}: verified: {DESCRIPTION}", path.display());
            println!(
                "{} complete modeled normal paths, {} distinct observed returns; relative peak {} owners / {} logical cells. No executable emitted.",
                proof.normal_paths(),
                proof.observed_returns().len(),
                proof.bounds().peak_owners,
                proof.bounds().peak_cells
            );
            Ok(0)
        }
        Err(Failure::Source(failure)) => Err(failure.human(path)),
        Err(error) => Err(format!(
            "{}: {}: {}",
            path.display(),
            error.status(),
            error.describe(path)
        )),
    }
}
