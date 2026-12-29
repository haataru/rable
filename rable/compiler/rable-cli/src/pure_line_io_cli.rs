//! Report the conditional proof of the closed single-line continuation.
use crate::{project, report_json};
use rable_logic::{Finding, Verdict, verify_pure_line_io};
use rable_mir::pure_line_io::MAX_READS;
use rable_semantics::bounded_line_reference::ReadOutcome;
use std::ffi::OsString;
use std::fmt::Write as _;
use std::path::Path;

const DESCRIPTION: &str = "This command checks the pure continuation for every completed modeled LF-framed read status and length, over arbitrary packed words. Host read progress, exact byte transport and native correspondence are not established by this command. No executable admission.";

pub(super) fn verify(path: &Path, json: bool) -> Result<u8, String> {
    let plan = project::load_pure_line_io(path);
    let proof = plan.as_ref().ok().map(verify_pure_line_io);
    let proved = matches!(proof, Some(Ok(_)));
    let findings: &[Finding] = match &proof {
        Some(Ok(proof)) => proof.findings(),
        Some(Err(findings)) => findings,
        None => &[],
    };
    let status = if proved {
        "verified"
    } else if plan.is_err() {
        "error"
    } else if findings.iter().any(|f| f.verdict == Verdict::Refuted) {
        "refuted"
    } else {
        "unknown"
    };
    if json {
        let mut out = String::from(
            "{\"schema_version\":1,\"profile\":\"bounded-line-stdio-continuation-proof-only\",\"file\":",
        );
        report_json::quoted(&mut out, &path.to_string_lossy());
        out.push_str(",\"status\":");
        report_json::quoted(&mut out, status);
        let _ = write!(
            out,
            ",\"admitted\":false,\"proof_verified\":{proved},\"execution_supported\":false,\"transport_verified\":false,\"modeled_read_bound\":{MAX_READS},\"description\":"
        );
        report_json::quoted(&mut out, DESCRIPTION);
        out.push_str(",\"diagnostics\":[");
        report_json::diagnostics(&mut out, plan.as_ref().err());
        out.push_str("],\"findings\":[");
        for (i, f) in findings.iter().enumerate() {
            if i != 0 {
                out.push(',');
            }
            let _ = write!(out, "{{\"id\":{},\"function\":", i + 1);
            report_json::quoted(&mut out, &f.function);
            out.push_str(",\"obligation\":");
            report_json::quoted(&mut out, &f.obligation);
            out.push_str(",\"status\":");
            report_json::quoted(
                &mut out,
                match f.verdict {
                    Verdict::Proved => "proved",
                    Verdict::Refuted => "refuted",
                    Verdict::Unknown => "unknown",
                },
            );
            out.push_str(",\"counterexample\":[");
            for (j, (name, value)) in f.counterexample.iter().enumerate() {
                if j != 0 {
                    out.push(',');
                }
                out.push_str("{\"name\":");
                report_json::quoted(&mut out, name);
                out.push_str(",\"value\":");
                report_json::quoted(&mut out, value);
                out.push('}');
            }
            out.push_str("]}");
        }
        out.push_str("]}");
        println!("{out}");
    } else if let Err(failure) = plan {
        return Err(failure.human(path));
    } else if proved {
        println!("{}: verified: {DESCRIPTION}", path.display());
    } else {
        for f in findings.iter().filter(|f| f.verdict != Verdict::Proved) {
            eprintln!("{}: {:?}: {}", f.function, f.verdict, f.obligation);
        }
        return Err(format!(
            "{}: {status}: line stdio continuation not proved",
            path.display()
        ));
    }
    Ok(if proved { 0 } else { 1 })
}

const MAX_CASES: usize = 2048;
const MAX_CASE_BYTES: usize = 2048;

/// The CLI receives abstract completed read replies, never opens a device or
/// consumes host stdin. A missing terminal is explicit, not implicit EOF.
pub(super) fn parse_cases(
    args: impl Iterator<Item = OsString>,
) -> Result<Vec<Vec<ReadOutcome>>, String> {
    let mut cases = Vec::new();
    for arg in args {
        if cases.len() == MAX_CASES {
            return Err("too many modeled line cases (maximum 2048)".into());
        }
        let arg = arg
            .to_str()
            .ok_or("line case must be ASCII HEX:eof|error|none")?;
        let (hex, terminal) = arg
            .split_once(':')
            .ok_or("line case must be HEX:eof|error|none")?;
        if hex.len() > MAX_CASE_BYTES * 2 || !hex.len().is_multiple_of(2) || !hex.is_ascii() {
            return Err("line case requires at most 2048 bytes of even-length hexadecimal".into());
        }
        let mut replies = Vec::with_capacity(hex.len() / 2 + 1);
        for at in (0..hex.len()).step_by(2) {
            let byte = u8::from_str_radix(&hex[at..at + 2], 16)
                .map_err(|_| "invalid hexadecimal byte in line case")?;
            // from_str_radix accepts a leading '+'; only octet digits belong
            // to this unambiguous transport representation.
            if !hex.as_bytes()[at..at + 2].iter().all(u8::is_ascii_hexdigit) {
                return Err("invalid hexadecimal byte in line case".into());
            }
            replies.push(ReadOutcome::Byte(byte));
        }
        match terminal {
            "eof" => replies.push(ReadOutcome::Eof),
            "error" => replies.push(ReadOutcome::Error),
            "none" => (),
            _ => return Err("line case terminal must be eof, error or none".into()),
        }
        cases.push(replies);
    }
    if cases.is_empty() {
        return Err("provide at least one modeled line case".into());
    }
    Ok(cases)
}

pub(super) fn interpret(path: &Path, cases: &[Vec<ReadOutcome>]) -> Result<u8, String> {
    let plan = project::load_pure_line_io(path).map_err(|failure| failure.human(path))?;
    let proof = verify_pure_line_io(&plan).map_err(|findings| {
        let diagnostic = findings
            .iter()
            .find(|f| f.verdict != Verdict::Proved)
            .map_or_else(
                || "no complete ordinary proof".into(),
                |f| format!("{}: {:?}: {}", f.function, f.verdict, f.obligation),
            );
        format!(
            "{}: line stdio continuation not proved: {diagnostic}",
            path.display()
        )
    })?;
    let mut out = String::from(
        "{\"schema_version\":1,\"profile\":\"bounded-line-stdio-reference-only\",\"proof_verified\":true,\"admitted\":false,\"execution_supported\":false,\"transport_verified\":false,\"observations\":[",
    );
    for (index, replies) in cases.iter().enumerate() {
        let evaluated = proof.interpret(replies).map_err(|error| {
            format!(
                "case {}: modeled line interpretation inconclusive: {error:?}",
                index + 1
            )
        })?;
        let o = evaluated.observation;
        if index != 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"kind\":{},\"lo\":{},\"hi\":{},\"used\":{},\"attempts\":{},\"consumed\":{},\"unused_replies\":{},\"result\":{}}}",
            o.kind.code(),
            o.lo,
            o.hi,
            o.used,
            o.attempts,
            o.consumed,
            o.unused.len(),
            evaluated.result,
        );
    }
    // No partial result stream on any incomplete or failing case.
    out.push_str("]}");
    println!("{out}");
    Ok(0)
}

/// A separate proof-only diagnostic. It does not emit a native object or open
/// a host I/O route, even when both ordinary proofs succeed.
pub(super) fn verify_abi(path: &Path) -> Result<u8, String> {
    let source = project::load_pure_line_io(path).map_err(|failure| failure.human(path))?;
    let original = verify_pure_line_io(&source)
        .map_err(|findings| format!("source line continuation not proved: {findings:?}"))?;
    let proof = rable_logic::prepare_line_abi(&original)
        .map_err(|why| format!("pure line scalar ABI not proved: {why:?}"))?;
    proof.checked_ordinary()?;
    println!(
        "{}: verified compiler-owned pure scalar ABI: immutable word parameters, exact domain query and original continuation. No native I/O admission or object emitted.",
        path.display()
    );
    Ok(0)
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build(path: &Path, output: &Path) -> Result<u8, String> {
    use rable_logic::{LineAbiError, LineExitError, prove_line_exit};

    // Avoid a costly proof when even the requested output already exists.
    // The codegen gate independently rechecks it and publishes atomically.
    match std::fs::symlink_metadata(output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    let source = project::load_pure_line_io(path).map_err(|failure| failure.human(path))?;
    let describe = |findings: &[Finding]| {
        findings
            .iter()
            .find(|f| f.verdict != Verdict::Proved)
            .map_or_else(
                || "no complete ordinary proof".into(),
                |f| format!("{}: {:?}: {}", f.function, f.verdict, f.obligation),
            )
    };
    let original = verify_pure_line_io(&source).map_err(|findings| {
        format!(
            "source line continuation not proved: {}",
            describe(&findings)
        )
    })?;
    let proof = prove_line_exit(original).map_err(|error| {
        let detail = match error {
            LineExitError::SourceBound(findings) => {
                format!("source exit bound not proved: {}", describe(&findings))
            }
            LineExitError::AbiBound(findings) => {
                format!("scalar ABI exit bound not proved: {}", describe(&findings))
            }
            LineExitError::Abi(LineAbiError::Ordinary(findings)) => {
                format!("pure scalar ABI not proved: {}", describe(&findings))
            }
            LineExitError::Shape(reason) | LineExitError::Abi(LineAbiError::Transform(reason)) => {
                reason
            }
        };
        format!("{}: line stdio not admitted: {detail}", path.display())
    })?;
    #[cfg(not(feature = "legacy-cranelift"))]
    {
        // Consume none of the sealed proof as native admission in this mode.
        let _ = (&proof, output);
        super::backend_cli::require_legacy_native("build-line-stdio")?;
        Err("build-line-stdio: native route unavailable without legacy-cranelift".into())
    }
    #[cfg(feature = "legacy-cranelift")]
    {
        eprintln!(
            "Validating the fixed bounded line corpus before publication (this may take several minutes)."
        );
        let report = rable_codegen::build_line_stdio_elf(&proof, output)?;
        println!(
            "built {}: {} decoded and {} controlled native cases, {} decoded actual helper calls; {} prefix read-error cases model-only",
            output.display(),
            report.modeled_cases,
            report.native_cases,
            report.modeled_helper_calls,
            report.model_only_prefix_errors,
        );
        println!(
            "One bounded line, compact exit result, no stdout. Finite translation validation only; no general host liveness or machine-code refinement theorem."
        );
        Ok(0)
    }
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn build(_path: &Path, _output: &Path) -> Result<u8, String> {
    Err("build-line-stdio requires Linux x86-64".into())
}
