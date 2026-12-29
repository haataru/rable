//! Explicit proof and separately validated native build of typed byte stdio.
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

const DESCRIPTION: &str = "The typed source call uses the actual successful read byte, proves the exact ordinary byte image, and agrees with all modeled read/write/return observations in the independent reference. This proof-only command grants no executable admission; use the separate build-byte-stdio validation gate.";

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

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build(path: &Path, output: &Path) -> Result<u8, String> {
    let proof = checked(path).map_err(|error| error.describe(path))?;
    #[cfg(not(feature = "legacy-cranelift"))]
    {
        // Consume none of the sealed proof as native admission in this mode.
        let _ = (&proof, output);
        super::backend_cli::require_legacy_native("build-byte-stdio")?;
        Err("build-byte-stdio: native route unavailable without legacy-cranelift".into())
    }
    #[cfg(feature = "legacy-cranelift")]
    {
        let report = rable_codegen::build_pure_byte_stdio_elf(&proof, output)?;
        println!(
            "built {}: {} decoded and {} controlled native cases, {} decoded actual helper calls; {} distinct modeled observations agreed",
            output.display(),
            report.modeled_cases,
            report.native_cases,
            report.modeled_helper_calls,
            report.distinct_observations
        );
        println!(
            "Bounded ordinary cases only; no general host liveness or machine-code refinement theorem."
        );
        Ok(0)
    }
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn build(_path: &Path, _output: &Path) -> Result<u8, String> {
    Err("build-byte-stdio requires Linux x86-64".into())
}
