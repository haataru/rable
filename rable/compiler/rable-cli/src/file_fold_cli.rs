//! Explicit pure bounded file-fold selection. No generated process or
//! implicit runtime file access occurs during compilation.
use std::path::Path;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build(path: &Path, output: &Path) -> Result<u8, String> {
    use rable_logic::file_fold::{FileFoldProofError, verify_fixed_file_fold};
    if output.file_name().is_some_and(|n| n == "input.txt") {
        return Err("file-fold output must differ from fixed runtime input.txt".into());
    }
    match std::fs::symlink_metadata(output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    let source = super::project::load_file_fold(path).map_err(|why| why.human(path))?;
    let proof = verify_fixed_file_fold(&source, 4096).map_err(|why| match why {
        FileFoldProofError::Ordinary(findings) => {
            use std::fmt::Write as _;
            let mut message = format!(
                "{}: file-fold ordinary proof did not complete",
                path.display()
            );
            for finding in findings
                .iter()
                .filter(|f| f.verdict != rable_logic::Verdict::Proved)
            {
                let _ = write!(
                    message,
                    "\n{}: {:?}: {}",
                    finding.function, finding.verdict, finding.obligation
                );
            }
            message
        }
        other => format!("{}: file-fold rejected: {other:?}", path.display()),
    })?;
    #[cfg(not(feature = "legacy-cranelift"))]
    {
        // Consume none of the sealed proof as native admission in this mode.
        let _ = (&proof, output);
        super::backend_cli::require_legacy_native("build --profile file-fold")?;
        Err("build --profile file-fold: native route unavailable without legacy-cranelift".into())
    }
    #[cfg(feature = "legacy-cranelift")]
    {
        let report = rable_codegen::build_file_fold_elf(&proof, output)?;
        println!(
            "built {}: file-fold profile; fixed input.txt, capacity {} bytes; {} complete modeled representative cases ({} application, {} transport), {} negative checks; modeled exits {:?}",
            output.display(),
            report.limit,
            report.modeled_application_cases + report.modeled_transport_cases,
            report.modeled_application_cases,
            report.modeled_transport_cases,
            report.modeled_negative_cases,
            report.modeled_exit_codes
        );
        println!(
            "{} complete-case decoded instructions; finite sampled translation validation, not exhaustive inputs or host traces. No generated process or runtime input access during compilation. Runtime opens fixed relative input.txt in a trusted working directory. Not a sandbox.",
            report.modeled_instructions
        );
        Ok(0)
    }
}
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn build(_path: &Path, _output: &Path) -> Result<u8, String> {
    Err("build --profile file-fold requires Linux x86-64".into())
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build_report(path: &Path, output: &Path) -> Result<u8, String> {
    use rable_logic::file_fold::{
        FileFoldProofError, FileFoldReportProofError, verify_fixed_file_fold_report,
    };
    if output.file_name().is_some_and(|n| n == "input.txt") {
        return Err("file-report output must differ from fixed runtime input.txt".into());
    }
    match std::fs::symlink_metadata(output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    let source = super::project::load_file_report(path).map_err(|why| why.human(path))?;
    let proof = verify_fixed_file_fold_report(&source, 4096).map_err(|why| match why {
        FileFoldReportProofError::Ordinary(findings)
        | FileFoldReportProofError::Fold(FileFoldProofError::Ordinary(findings)) => {
            use std::fmt::Write as _;
            let mut message = format!(
                "{}: file-report ordinary proof did not complete",
                path.display()
            );
            for finding in findings
                .iter()
                .filter(|f| f.verdict != rable_logic::Verdict::Proved)
            {
                let _ = write!(
                    message,
                    "
{}: {:?}: {}",
                    finding.function, finding.verdict, finding.obligation
                );
            }
            message
        }
        other => format!("{}: file-report rejected: {other:?}", path.display()),
    })?;
    #[cfg(not(feature = "legacy-cranelift"))]
    {
        // Consume none of the sealed proof as native admission in this mode.
        let _ = (&proof, output);
        super::backend_cli::require_legacy_native("build --profile file-report")?;
        Err("build --profile file-report: native route unavailable without legacy-cranelift".into())
    }
    #[cfg(feature = "legacy-cranelift")]
    {
        let report = rable_codegen::build_file_report_elf(&proof, output)?;
        println!(
            "built {}: file-report profile; fixed input.txt, capacity {} bytes; {} modeled application cases, {} transport cases, {} output failure cases, {} negative checks; maximum sampled output {} bytes; modeled exits {:?}",
            output.display(),
            report.limit,
            report.modeled_application_cases,
            report.modeled_transport_cases,
            report.modeled_write_failure_cases,
            report.modeled_negative_cases,
            report.max_observed_output_bytes,
            report.modeled_exit_codes
        );
        println!(
            "{} complete-case decoded instructions; finite sampled translation validation, not exhaustive inputs or host traces. No generated process or runtime input access during compilation. Runtime opens fixed relative input.txt and writes up to 16 bytes to stdout in a trusted working directory. Not a sandbox.",
            report.modeled_instructions
        );
        Ok(0)
    }
}
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn build_report(_path: &Path, _output: &Path) -> Result<u8, String> {
    Err("build --profile file-report requires Linux x86-64".into())
}
