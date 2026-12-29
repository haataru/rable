use crate::project;
use rable_logic::{
    LineOutputError, LineOutputFieldError, LineOutputProof, Verdict, prove_line_output_fields,
    verify_pure_line_output,
};
use rable_semantics::bounded_line_reference::ReadOutcome;
use std::fmt::Write as _;
use std::path::Path;

fn checked(path: &Path) -> Result<LineOutputProof, String> {
    let plan = project::load_pure_line_output(path).map_err(|failure| failure.human(path))?;
    verify_pure_line_output(&plan).map_err(|why| match why {
        LineOutputError::Shape(reason) => reason,
        LineOutputError::Ordinary(findings) => {
            let reason = findings
                .iter()
                .find(|f| f.verdict != Verdict::Proved)
                .map_or_else(
                    || "no complete ordinary proof".into(),
                    |f| format!("{}: {:?}: {}", f.function, f.verdict, f.obligation),
                );
            format!(
                "{}: line output continuation not proved: {reason}",
                path.display()
            )
        }
    })
}

pub(super) fn verify(path: &Path) -> Result<u8, String> {
    checked(path)?;
    println!(
        "{}: proved pure line output continuation and typed extent. No actual stdout or executable admission.",
        path.display()
    );
    Ok(0)
}

pub(super) fn interpret(
    path: &Path,
    cases: &[Vec<ReadOutcome>],
    fields: bool,
) -> Result<u8, String> {
    let proof = checked(path)?;
    let field_proof = fields
        .then(|| prove_line_output_fields(&proof))
        .transpose()
        .map_err(|why| match why {
            LineOutputFieldError::Shape(reason) => reason,
            LineOutputFieldError::Ordinary(findings) => {
                let reason = findings
                    .iter()
                    .find(|f| f.verdict != Verdict::Proved)
                    .map_or_else(
                        || "no complete ordinary proof".into(),
                        |f| format!("{}: {:?}: {}", f.function, f.verdict, f.obligation),
                    );
                format!("line output field projection not proved: {reason}")
            }
        })?;
    let profile = if fields {
        "bounded-line-output-fields-reference-only"
    } else {
        "bounded-line-output-reference-only"
    };
    let mut out = String::from(
        "{\"schema_version\":1,\"profile\":\"bounded-line-output-reference-only\",\"proof_verified\":true,\"admitted\":false,\"execution_supported\":false,\"transport_verified\":false,\"observations\":[",
    );
    out = out.replace("bounded-line-output-reference-only", profile);
    for (index, replies) in cases.iter().enumerate() {
        let evaluated = match &field_proof {
            Some(fields) => fields.interpret(replies).map_err(|why| format!("{why:?}")),
            None => proof.interpret(replies).map_err(|why| format!("{why:?}")),
        }
        .map_err(|why| {
            format!(
                "case {}: line output interpretation inconclusive: {why}",
                index + 1
            )
        })?;
        let input = evaluated.input();
        let result = evaluated.output();
        if index != 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"kind\":{},\"lo\":{},\"hi\":{},\"used\":{},\"attempts\":{},\"consumed\":{},\"unused_replies\":{},\"output_lo\":{},\"output_hi\":{},\"output_used\":{},\"status\":{},\"output_hex\":\"",
            input.kind.code(),
            input.lo,
            input.hi,
            input.used,
            input.attempts,
            input.consumed,
            input.unused.len(),
            result.lo(),
            result.hi(),
            result.used(),
            result.status()
        );
        for byte in &result.bytes()[..usize::from(result.used())] {
            let _ = write!(out, "{byte:02x}");
        }
        out.push_str("\"}");
    }
    // An incomplete or failed case produces no partial success report.
    out.push_str("]}");
    println!("{out}");
    Ok(0)
}

/// Publish only through the dedicated, checked, fixed stdin/stdout route.
/// The separate proof-only commands above retain all u8 status values.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build(path: &Path, output: &Path) -> Result<u8, String> {
    use rable_logic::{
        Finding, LineOutputAbiError, LineReportStatusError, prove_line_report_status,
    };

    // Refuse existing outputs (including broken symlinks) before expensive
    // proofs; codegen independently enforces atomic no-clobber publication.
    match std::fs::symlink_metadata(output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    let source = checked(path)?;
    let describe = |findings: &[Finding]| {
        findings
            .iter()
            .find(|f| f.verdict != Verdict::Proved)
            .map_or_else(
                || "no complete ordinary proof".into(),
                |f| format!("{}: {:?}: {}", f.function, f.verdict, f.obligation),
            )
    };
    let proof = prove_line_report_status(source).map_err(|why| {
        let reason = match why {
            LineReportStatusError::Shape(reason)
            | LineReportStatusError::Fields(LineOutputFieldError::Shape(reason))
            | LineReportStatusError::Abi(LineOutputAbiError::Shape(reason)) => reason,
            LineReportStatusError::Status(findings) => format!(
                "source status below reserved write-failure status 255 not proved: {}",
                describe(&findings)
            ),
            LineReportStatusError::Fields(LineOutputFieldError::Ordinary(findings)) => {
                format!("pure field projection not proved: {}", describe(&findings))
            }
            LineReportStatusError::Abi(LineOutputAbiError::Ordinary(findings)) => {
                format!("pure scalar ABI not proved: {}", describe(&findings))
            }
        };
        format!("{}: line report not admitted: {reason}", path.display())
    })?;
    proof.checked_ordinary()?;
    #[cfg(not(feature = "legacy-cranelift"))]
    {
        // Consume none of the sealed proof as native admission in this mode.
        let _ = (&proof, output);
        super::backend_cli::require_legacy_native("build-line-report")?;
        Err("build-line-report: native route unavailable without legacy-cranelift".into())
    }
    #[cfg(feature = "legacy-cranelift")]
    {
        eprintln!(
            "Validating the fixed bounded line report corpus before publication (this may take several minutes)."
        );
        let report = rable_codegen::build_line_report_elf(&proof, output)?;
        println!(
            "built {}: {} decoded completed reports, {} modeled write failures, {} modeled incomplete write schedules, {} decoded actual helper calls; {} controlled native completed reports, {} controlled initial write errors; {} prefix read-error cases model-only",
            output.display(),
            report.modeled_complete_cases,
            report.modeled_write_failures,
            report.modeled_incomplete_writes,
            report.modeled_helper_calls,
            report.native_complete_cases,
            report.native_initial_write_errors,
            report.model_only_prefix_errors,
        );
        println!(
            "One LF-framed line, at most 16 stored input bytes and 16 output bytes; successful output retains the source status, write failure returns 255. Finite translation validation only; no general host liveness or machine-code refinement theorem."
        );
        Ok(0)
    }
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn build(_path: &Path, _output: &Path) -> Result<u8, String> {
    Err("build-line-report requires Linux x86-64".into())
}
