//! Explicit bounded standalone Set build, exact model only; no fallback.
use std::path::Path;

// Both routes share the original output-before-source preflight and
// one owned standalone Set snapshot; there is no Map projection.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn checked_build_snapshot(path: &Path, output: &Path) -> Result<String, String> {
    match std::fs::symlink_metadata(output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    super::project::load_heap_set_source(path).map_err(|why| why.human(path))
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build(path: &Path, output: &Path) -> Result<u8, String> {
    let source = checked_build_snapshot(path, output)?;
    #[cfg(not(feature = "legacy-cranelift"))]
    {
        // Keep the original distinct Set proof even with no native producer.
        rable_logic::heap_map_proof::verify_set(&source)
            .map_err(|why| format!("{}: heap-set rejected: set proof: {why:?}", path.display()))?;
        super::backend_cli::require_legacy_native("build --profile heap-set")?;
        Err("build --profile heap-set: native route unavailable without legacy-cranelift".into())
    }
    #[cfg(feature = "legacy-cranelift")]
    {
        let report = rable_codegen::build_heap_set_elf(&source, output)
            .map_err(|why| format!("{}: heap-set rejected: {why}", path.display()))?;
        println!(
            "built {}: bounded heap-set profile; bool/u8/i16/u64 Copy keys, capacities 0/2/4/8; selected tier {} slots; {} full modeled allocation histories (maximum {} positive reserve sites), {} shorter complete and {} shorter incomplete histories; modeled ordinary exit {}; modeled exits {:?}",
            output.display(),
            report.max_table_slots,
            report.modeled_full_histories,
            report.max_positive_reserve_sites,
            report.modeled_short_complete,
            report.modeled_short_incomplete,
            report.modeled_normal_status,
            report.modeled_exit_codes,
        );
        println!(
            "Exact finite source/reference/decoded image validation; the generated ELF was not executed during compilation. Duplicate insertion is read-only. Not arbitrary heap, generic HashSet, or OS/allocator refinement."
        );
        Ok(0)
    }
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn build(_path: &Path, _output: &Path) -> Result<u8, String> {
    Err("build --profile heap-set requires Linux x86-64".into())
}

/// Separate explicit finite Set8 route: the original sealed Set proof,
/// actual measured Set-mode immutable linked artifact, and typed publication
/// wrapper alone are used. No retry or legacy/Map conversion.
#[cfg(all(
    feature = "own-o0-typed-set-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) fn build_own_typed_set8(path: &Path, output: &Path) -> Result<u8, String> {
    use rable_codegen::{
        OwnO0HeapObjectRoute, compile_experimental_own_typed_heap_set_linked,
        publish_experimental_own_typed_heap_set_linked,
    };
    let source = checked_build_snapshot(path, output)?;
    let proof = rable_logic::heap_map_proof::verify_set(&source)
        .map_err(|why| format!("{}: heap-set rejected: set proof: {why:?}", path.display()))?;
    if proof.graph().source() != source {
        return Err(
            "own O0 typed-set8 original source snapshot differs; no backend fallback".into(),
        );
    }
    let route = OwnO0HeapObjectRoute::TypedSet;
    let artifact = compile_experimental_own_typed_heap_set_linked(&proof, route)
        .map_err(|why| format!("codegen: {why}"))?;
    publish_experimental_own_typed_heap_set_linked(&artifact, &proof, route, output)
        .map_err(|why| format!("codegen: {why}"))?;
    let report = artifact.report();
    let (full, short_complete, short_incomplete) = report.history_counts();
    println!(
        "built {} with explicit own O0 route typed-set8 ({full} full, {short_complete} shorter complete and {short_incomplete} shorter incomplete modeled allocation histories, {} read-only duplicate visits, modeled all-available exit {}, modeled statuses {:?}; finite model-only publication, no native readiness or generated process)",
        output.display(),
        report.read_only_duplicate_visits(),
        report.normal_status(),
        report.checked_statuses()
    );
    Ok(0)
}

#[cfg(not(all(
    feature = "own-o0-typed-set-experimental",
    target_os = "linux",
    target_arch = "x86_64"
)))]
pub(super) fn build_own_typed_set8(_path: &Path, _output: &Path) -> Result<u8, String> {
    super::Backend::Own(super::OwnRoute::TypedSet8).check_available()?;
    Err("own O0 typed-set8 unavailable".into())
}

// Keep the legacy profile's destination validation order/diagnostics even
// without the legacy codegen feature. In particular this canonicalizes and
// checks the final destination before proving, after the CLI source snapshot.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn profile_destination(output: &Path) -> Result<std::path::PathBuf, String> {
    let name = output
        .file_name()
        .ok_or("typed-sequence output requires a file name")?;
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let parent = std::fs::canonicalize(parent).map_err(|why| format!("output directory: {why}"))?;
    let output = parent.join(name);
    match std::fs::symlink_metadata(&output) {
        Ok(_) => Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(output),
        Err(e) => Err(format!("cannot check output {}: {e}", output.display())),
    }
}

/// Explicit backend selection for the *original* bounded heap-set profile.
/// The original source, proof/tier and complete/short history gates remain;
/// only the producer is selected differently. Preserve 0500 publication and
/// exact original report, without fallback, Map projection or generated launch.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build_own_heap_set_profile(path: &Path, output: &Path) -> Result<u8, String> {
    let source = checked_build_snapshot(path, output)?;
    let rejected = |why: String| format!("{}: heap-set rejected: {why}", path.display());
    let destination = profile_destination(output).map_err(rejected)?;
    let proof = rable_logic::heap_map_proof::verify_set(&source)
        .map_err(|why| rejected(format!("set proof: {why:?}")))?;
    let graph = proof.graph();
    let k = graph.positive_reserve_sites();
    if graph.source() != source
        || graph.tier() != rable_mir::heap_map_graph::HeapMapTier::Slots8
        || k > rable_mir::heap_map_graph::MAX_POSITIVE_RESERVE_SITES
        || proof.histories().len() != (1usize << (k + 1)) - 1
        || proof.histories().len() != proof.references().len()
    {
        return Err(rejected(
            "selected set source/tier/proof coverage differs".into(),
        ));
    }
    #[cfg(not(feature = "own-o0-typed-set-experimental"))]
    {
        // The original proof still governs admission; no producer is retried.
        let _ = destination;
        Err("own O0 heap-set profile unavailable: use a Linux x86-64 CLI with the own-o0-typed-set-experimental feature; no backend fallback".into())
    }
    #[cfg(feature = "own-o0-typed-set-experimental")]
    {
        use rable_codegen::{
            OwnO0HeapObjectRoute, compile_experimental_own_typed_heap_set_linked,
            publish_own_heap_set_profile_linked,
        };
        let artifact =
            compile_experimental_own_typed_heap_set_linked(&proof, OwnO0HeapObjectRoute::TypedSet)
                .map_err(|why| rejected(why.to_string()))?;
        publish_own_heap_set_profile_linked(&artifact, &proof, &destination)
            .map_err(|why| rejected(why.to_string()))?;
        let report = artifact.report();
        let (full, short_complete, short_incomplete) = report.history_counts();
        let exits = report
            .checked_statuses()
            .iter()
            .copied()
            .collect::<Vec<_>>();
        println!(
            "built {}: bounded heap-set profile; bool/u8/i16/u64 Copy keys, capacities 0/2/4/8; selected tier {} slots; {} full modeled allocation histories (maximum {} positive reserve sites), {} shorter complete and {} shorter incomplete histories; modeled ordinary exit {}; modeled exits {:?}",
            output.display(),
            8,
            full,
            report.reserve_bound(),
            short_complete,
            short_incomplete,
            report.normal_status(),
            exits,
        );
        println!(
            "Exact finite source/reference/decoded image validation; the generated ELF was not executed during compilation. Duplicate insertion is read-only. Not arbitrary heap, generic HashSet, or OS/allocator refinement."
        );
        Ok(0)
    }
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn build_own_heap_set_profile(_path: &Path, _output: &Path) -> Result<u8, String> {
    Err("build --profile heap-set requires Linux x86-64".into())
}
