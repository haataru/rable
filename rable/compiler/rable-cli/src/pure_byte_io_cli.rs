//! Explicit proof-only driver for typed ordinary byte calls in scalar stdio.
use super::{project, report_json};
use rable_logic::{
    FiniteByteImageError, PureByteIoError, PureByteIoPathError, Verdict, VerifiedPureByteIo,
    verify_pure_byte_io,
};
use std::fmt::Write as _;
use std::path::Path;

#[derive(Debug)]
enum Failure {
    Source(report_json::FrontEndFailure),
    Proof(PureByteIoError),
}

impl Failure {
    fn status(&self) -> &'static str {
        match self {
            Self::Source(_) => "error",
            Self::Proof(PureByteIoError::Ordinary(findings)) => {
                if findings.iter().any(|f| f.verdict == Verdict::Refuted) {
                    "refuted"
                } else {
                    "unknown"
                }
            }
            Self::Proof(PureByteIoError::Image(FiniteByteImageError::ProofRefuted(_))) => "refuted",
            Self::Proof(PureByteIoError::Path {
                error: PureByteIoPathError::StepLimit,
                ..
            }) => "unknown",
            Self::Proof(PureByteIoError::Path { .. }) => "refuted",
            Self::Proof(_) => "unknown",
        }
    }

    fn describe(&self, path: &Path) -> String {
        match self {
            Self::Source(failure) => failure.human(path),
            Self::Proof(error) => format!("typed pure byte I/O proof: {error:?}"),
        }
    }
}

type Verification = Result<VerifiedPureByteIo, Failure>;

const DESCRIPTION: &str = "The typed source call uses the actual successful read byte, proves the exact ordinary byte image, and agrees with all modeled read/write/return observations in the independent reference. Executable admission is not implemented.";

fn checked(path: &Path) -> Verification {
    let plan = project::load_pure_byte_io(path).map_err(Failure::Source)?;
    verify_pure_byte_io(&plan).map_err(Failure::Proof)
}

fn json_report(path: &Path, result: &Verification) -> String {
    let proved = result.is_ok();
    let status = match result {
        Ok(_) => "verified",
        Err(error) => error.status(),
    };
    let mut out = String::from(
        "{\"schema_version\":1,\"profile\":\"typed-pure-byte-stdio-proof-only\",\"file\":",
    );
    report_json::quoted(&mut out, &path.to_string_lossy());
    out.push_str(",\"status\":");
    report_json::quoted(&mut out, status);
    let _ = write!(
        out,
        ",\"admitted\":false,\"proof_verified\":{proved},\"execution_supported\":false,\"helper\":"
    );
    match result {
        Ok(proof) => {
            report_json::quoted(&mut out, proof.helper_name());
            let _ = write!(out, ",\"normal_paths\":{}", proof.normal_paths());
        }
        Err(_) => out.push_str("null,\"normal_paths\":null"),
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
        report_json::quoted(&mut out, if proved { "proved" } else { status });
        out.push_str(",\"counterexample\":[");
        if let Err(Failure::Proof(PureByteIoError::Path {
            input,
            write_success,
            ..
        })) = result
        {
            out.push_str("{\"name\":\"read\",\"value\":");
            report_json::quoted(&mut out, &format!("{input:?}"));
            out.push_str("},{\"name\":\"write_success\",\"value\":");
            report_json::quoted(&mut out, &write_success.to_string());
            out.push('}');
        }
        out.push_str("]}");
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
                "Helper {}; {} distinct modeled normal observations. No executable emitted.",
                proof.helper_name(),
                proof.normal_paths()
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
