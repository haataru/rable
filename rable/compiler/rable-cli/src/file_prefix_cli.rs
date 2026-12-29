//! Explicit checked fixed-path, bounded file prefix build. The compiler
//! opens only the selected source; the backend runs its exact candidate
//! against generated scratch fixtures, never the caller's runtime input.
use std::path::Path;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build(path: &Path, output: &Path) -> Result<u8, String> {
    use rable_logic::file_prefix_composite::{
        FilePrefixCompositeProofError, verify_file_prefix_composite,
    };
    use rable_logic::pure_prefix_continuation::PurePrefixContinuationError;
    match std::fs::symlink_metadata(output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    let source = super::project::load_file_prefix(path).map_err(|why| why.human(path))?;
    let proof = verify_file_prefix_composite(&source).map_err(|why| {
        match why {
            FilePrefixCompositeProofError::Continuation(PurePrefixContinuationError::Ordinary(
                findings,
            )) => {
                let mut message = format!(
                    "{}: file-prefix ordinary proof did not complete",
                    path.display()
                );
                // Preserve exact verdict and obligation of every non-proved
                // finding. Unknown is rejection, not a request to build.
                use std::fmt::Write as _;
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
            other => format!("{}: file-prefix proof rejected: {other:?}", path.display()),
        }
    })?;
    #[cfg(not(feature = "legacy-cranelift"))]
    {
        // Consume none of the sealed proof as native admission in this mode.
        let _ = (&proof, output);
        super::backend_cli::require_legacy_native("build --profile file-prefix")?;
        Err("build --profile file-prefix: native route unavailable without legacy-cranelift".into())
    }
    #[cfg(feature = "legacy-cranelift")]
    {
        let report = rable_codegen::build_file_prefix_elf(&proof, output)?;
        println!(
            "built {}: file-prefix profile; fixed input.txt, capacity {} bytes; {} complete modeled representative cases ({} application, {} transport), {} negative checks; modeled exits {:?}; {} controlled ordinary native exits {:?}",
            output.display(),
            report.limit,
            report.modeled_complete_cases,
            report.modeled_application_cases,
            report.modeled_transport_cases,
            report.modeled_negative_cases,
            report.modeled_exit_codes,
            report.native_cases,
            report.native_exit_codes
        );
        println!(
            "{} complete-case decoded instructions; finite representative validation, not exhaustive bytes or a physical resource trace. Runtime opens fixed relative input.txt in a trusted working directory. Not a sandbox.",
            report.modeled_instructions
        );
        Ok(0)
    }
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn build(_path: &Path, _output: &Path) -> Result<u8, String> {
    Err("build --profile file-prefix requires Linux x86-64".into())
}
