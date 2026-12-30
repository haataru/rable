//! Separate compositional resource proof and explicit bounded build routes.
use super::{project, report_json};
use rable_logic::{ResourceProofError, verify_resource_program};
use std::path::Path;

pub(super) fn verify(path: &Path, json: bool) -> Result<u8, String> {
    let program = match project::load_resource(path) {
        Ok(program) => program,
        Err(failure) => {
            if json {
                println!("{}", report_json::document(path, &Err(failure)));
                return Ok(1);
            }
            return Err(failure.human(path));
        }
    };
    let result = verify_resource_program(&program);
    let (status,description,queries,peak,verified)=match &result {
        Ok(proof)=> ("verified", "All modeled ordinary resource contracts proved; this verification command is proof-only, not executable admission".to_owned(), proof.proof_queries(),proof.bounds().iter().map(|b|b.peak_owners).max().unwrap_or(0),true),
        Err(ResourceProofError::Structural(e))=>("error",format!("resource structural check: {e:?}"),0,0,false),
        Err(ResourceProofError::Unknown { function, obligation })=>("unknown",format!("function {function}: {obligation}"),0,0,false),
    };
    if json {
        let mut out = String::from(
            "{\"schema_version\":1,\"profile\":\"compositional-resource-proof-only\",\"file\":",
        );
        report_json::quoted(&mut out, &path.to_string_lossy());
        out.push_str(",\"status\":");
        report_json::quoted(&mut out, status);
        out.push_str(&format!(",\"admitted\":false,\"proof_verified\":{verified},\"execution_supported\":false,\"proof_queries\":{queries},\"peak_owners\":{peak},\"diagnostics\":[],\"findings\":[{{\"id\":1,\"function\":\"resource-program\",\"obligation\":"));
        report_json::quoted(&mut out, &description);
        out.push_str(",\"status\":");
        report_json::quoted(&mut out, if verified { "proved" } else { status });
        out.push_str(",\"counterexample\":[]}]}");
        println!("{out}");
    } else {
        println!("{}: {status}: {description}", path.display());
        if verified {
            println!(
                "{queries} proof queries; maximum relative owned-resource peak {peak}. No executable emitted."
            );
        }
    }
    Ok(if verified { 0 } else { 1 })
}

// Keep the original legacy build's output/source/proof failure ordering.
// This also supplies the explicit own resource route, never ordinary lowering.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn checked_build_source(
    path: &Path,
    output: &Path,
) -> Result<rable_logic::VerifiedResourceProgram, String> {
    match std::fs::symlink_metadata(output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    let program = project::load_resource(path).map_err(|failure| failure.human(path))?;
    let proof = verify_resource_program(&program).map_err(|why| match why {
        ResourceProofError::Structural(e) => format!("resource structural check: {e:?}"),
        ResourceProofError::Unknown {
            function,
            obligation,
        } => format!("resource proof unknown: function {function}: {obligation}"),
    })?;
    Ok(proof)
}

/// The explicit standalone profile never falls back to ordinary lowering
/// or unchecked execution. The codegen gate separately checks the closed
/// bounded graph, complete decoded histories and atomic no-clobber
/// publication of the exact candidate, without a generated process.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build(path: &Path, output: &Path) -> Result<u8, String> {
    let proof = checked_build_source(path, output)?;
    #[cfg(not(feature = "legacy-cranelift"))]
    {
        // Consume none of the sealed proof as native admission in this mode.
        let _ = (&proof, output);
        super::backend_cli::require_legacy_native("build --profile resource")?;
        Err("build --profile resource: native route unavailable without legacy-cranelift".into())
    }
    #[cfg(feature = "legacy-cranelift")]
    {
        let report = rable_codegen::build_closed_resource_elf(&proof, output)?;
        print_profile_report(output, &report);
        Ok(0)
    }
}

#[cfg(all(
    any(feature = "legacy-cranelift", feature = "own-o0-resource-experimental"),
    target_os = "linux",
    target_arch = "x86_64"
))]
fn print_profile_report(output: &Path, report: &rable_codegen::ClosedResourceArtifactReport) {
    println!(
        "built {}: resource profile; {} modeled allocation histories (maximum {} positive reserve sites), modeled exit statuses {:?}; modeled all-available exit {}",
        output.display(),
        report.modeled_histories,
        report.max_positive_reserve_sites,
        report.modeled_exit_codes,
        report.modeled_all_available_exit
    );
    println!(
        "{} modeled events, {} allocation responses, {} retired owners, {} accepted owner returns. Bounded closed byte-owner validation only; no generated process during compilation; not a physical heap trace.",
        report.modeled_events,
        report.modeled_allocation_responses,
        report.modeled_retired_owners,
        report.modeled_return_acceptances
    );
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn build(_path: &Path, _output: &Path) -> Result<u8, String> {
    Err("build --profile resource requires Linux x86-64".into())
}

/// Separate explicit opt-in route. Original resource proof and bounded graph
/// admission plus the exact immutable own linked image's independent replay.
/// Finite model-only publication; no physical allocation or native readiness.
#[cfg(all(
    feature = "own-o0-resource-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) fn build_own_byte_resource(path: &Path, output: &Path) -> Result<u8, String> {
    use rable_codegen::{
        compile_experimental_own_byte_resource_linked,
        publish_experimental_own_byte_resource_linked,
    };
    use rable_logic::{prepare_bounded_resource_graph, prepare_closed_resource_plan};
    let proof = checked_build_source(path, output)?;
    let plan = proof
        .execution_plan()
        .map_err(|why| format!("closed resource execution plan: {why:?}"))?;
    let prepared = prepare_closed_resource_plan(plan)
        .map_err(|why| format!("closed resource preparation: {why:?}"))?;
    let graph = prepare_bounded_resource_graph(&prepared)
        .map_err(|why| format!("closed resource graph admission: {why:?}"))?;
    let artifact = compile_experimental_own_byte_resource_linked(&graph)
        .map_err(|why| format!("codegen: {why}"))?;
    publish_experimental_own_byte_resource_linked(&artifact, &graph, output)
        .map_err(|why| format!("codegen: {why}"))?;
    let (full, short) = artifact.report().history_counts();
    println!(
        "built {} with explicit own O0 route byte-resource ({full} full and {short} shorter modeled allocation histories, modeled statuses {:?}; finite model-only publication, no native readiness or generated process)",
        output.display(),
        artifact.report().checked_statuses()
    );
    Ok(0)
}

#[cfg(not(all(
    feature = "own-o0-resource-experimental",
    target_os = "linux",
    target_arch = "x86_64"
)))]
pub(super) fn build_own_byte_resource(_path: &Path, _output: &Path) -> Result<u8, String> {
    super::Backend::Own(super::OwnRoute::ByteResource).check_available()?;
    Err("own O0 byte-resource unavailable".into())
}

/// Exact original resource profile, with an explicit own producer selection.
/// Check the same proof and ordering even when the own feature is absent.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build_own_resource_profile(path: &Path, output: &Path) -> Result<u8, String> {
    let proof = checked_build_source(path, output)?;
    #[cfg(feature = "own-o0-resource-experimental")]
    {
        let report = rable_codegen::build_own_resource_profile(&proof, output)?;
        print_profile_report(output, &report);
        Ok(0)
    }
    #[cfg(not(feature = "own-o0-resource-experimental"))]
    {
        let _ = proof;
        Err("own O0 build --profile resource unavailable: enable the own-o0-resource-experimental CLI feature".into())
    }
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn build_own_resource_profile(_path: &Path, _output: &Path) -> Result<u8, String> {
    Err("build --profile resource requires Linux x86-64".into())
}
