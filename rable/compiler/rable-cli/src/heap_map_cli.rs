//! Explicit bounded standalone heap-map build. All model evidence is
//! derived from one immutable source snapshot, no generated process.
use std::path::Path;

// Keep original legacy output-before-source validation. The explicit own
// typed route consumes the same one owned standalone snapshot.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn checked_build_snapshot(path: &Path, output: &Path) -> Result<String, String> {
    // Refuse existing destination (also a source alias/dangling symlink)
    // before reading or proving. The codegen gate repeats no-clobber
    // validation and final hard-link publication is atomic.
    match std::fs::symlink_metadata(output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    let source = super::project::load_heap_map_source(path).map_err(|why| why.human(path))?;
    Ok(source)
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build(path: &Path, output: &Path) -> Result<u8, String> {
    let source = checked_build_snapshot(path, output)?;
    #[cfg(not(feature = "legacy-cranelift"))]
    {
        // The legacy gate normally performs classification/proof internally.
        // Keep it here even when no native producer is available.
        rable_logic::heap_map_proof::verify_classified(&source)
            .map_err(|why| format!("{}: heap-map rejected: map proof: {why:?}", path.display()))?;
        super::backend_cli::require_legacy_native("build --profile heap-map")?;
        Err("build --profile heap-map: native route unavailable without legacy-cranelift".into())
    }
    #[cfg(feature = "legacy-cranelift")]
    {
        let report = rable_codegen::build_heap_map_elf(&source, output)
            .map_err(|why| format!("{}: heap-map rejected: {why}", path.display()))?;
        print_profile_report(output, &report);
        Ok(0)
    }
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn build(_path: &Path, _output: &Path) -> Result<u8, String> {
    Err("build --profile heap-map requires Linux x86-64".into())
}

/// Separate explicit source-classified typed Map8 route. Do not select the
/// typed projection by retrying a rejected legacy source/proof; every original
/// finite history must match the immutable own linked image before publication.
#[cfg(all(
    feature = "own-o0-typed-map-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) fn build_own_typed_map8(path: &Path, output: &Path) -> Result<u8, String> {
    use rable_codegen::{
        OwnO0HeapObjectRoute, compile_experimental_own_typed_heap_map_linked,
        publish_experimental_own_typed_heap_map_linked,
    };
    let source = checked_build_snapshot(path, output)?;
    let classified = rable_logic::heap_map_proof::verify_classified(&source)
        .map_err(|why| format!("{}: heap-map rejected: map proof: {why:?}", path.display()))?;
    let proof = classified.typed().ok_or(
        "own O0 typed-map8 requires the original classified typed map proof, not a legacy map; no backend fallback",
    )?;
    if proof.graph().source() != source {
        return Err(
            "own O0 typed-map8 original source snapshot differs; no backend fallback".into(),
        );
    }
    let route = OwnO0HeapObjectRoute::TypedMap;
    let artifact = compile_experimental_own_typed_heap_map_linked(proof, route)
        .map_err(|why| format!("codegen: {why}"))?;
    publish_experimental_own_typed_heap_map_linked(&artifact, proof, route, output)
        .map_err(|why| format!("codegen: {why}"))?;
    let report = artifact.report();
    let (full, short_complete, short_incomplete) = report.history_counts();
    println!(
        "built {} with explicit own O0 route typed-map8 ({full} full, {short_complete} shorter complete and {short_incomplete} shorter incomplete modeled allocation histories, modeled all-available exit {}, modeled statuses {:?}; finite model-only publication, no native readiness or generated process)",
        output.display(),
        report.normal_status(),
        report.checked_statuses()
    );
    Ok(0)
}

#[cfg(not(all(
    feature = "own-o0-typed-map-experimental",
    target_os = "linux",
    target_arch = "x86_64"
)))]
pub(super) fn build_own_typed_map8(_path: &Path, _output: &Path) -> Result<u8, String> {
    super::Backend::Own(super::OwnRoute::TypedMap8).check_available()?;
    Err("own O0 typed-map8 unavailable".into())
}

#[cfg(all(
    target_os = "linux",
    target_arch = "x86_64",
    any(
        feature = "legacy-cranelift",
        feature = "own-o0-heap-map-profile-experimental"
    )
))]
fn print_profile_report(output: &Path, report: &rable_codegen::HeapMapArtifactReport) {
    let domain = if report.typed {
        "typed bool/u8/i16/u64 Copy keys/values, capacities 0/2/4/8"
    } else if report.max_table_slots == 4096 {
        "u64/u64 Copy keys/values, capacities 0/2/4/8/16/32/64/128/256/512/1024/2048/4096; sparse max 16 operations and two positive reserve sites"
    } else {
        "u64/u64 Copy keys/values, capacities 0/2/4/8/16/32/64/128/256"
    };
    println!(
        "built {}: bounded heap-map profile; {}; selected tier {} slots; {} full modeled allocation histories (maximum {} positive reserve sites), {} shorter complete and {} shorter incomplete histories; modeled ordinary exit {}; modeled exits {:?}",
        output.display(),
        domain,
        report.max_table_slots,
        report.modeled_full_histories,
        report.max_positive_reserve_sites,
        report.modeled_short_complete,
        report.modeled_short_incomplete,
        report.modeled_normal_status,
        report.modeled_exit_codes,
    );
    println!(
        "Exact finite source/reference/decoded image validation; the generated ELF was not executed during compilation. Not arbitrary heap, generic HashMap, or OS/allocator refinement."
    );
}

// Explicit original heap-map profile. The original CLI snapshot check precedes
// the backend's original destination and classified-proof checks. The
// feature-off branch retains the same proof rejection order and never falls
// through to the legacy producer.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build_own_heap_map_profile(path: &Path, output: &Path) -> Result<u8, String> {
    let source = checked_build_snapshot(path, output)?;
    let rejected = |why: String| format!("{}: heap-map rejected: {why}", path.display());
    #[cfg(feature = "own-o0-heap-map-profile-experimental")]
    {
        let report =
            rable_codegen::build_own_heap_map_profile(&source, output).map_err(rejected)?;
        print_profile_report(output, &report);
        Ok(0)
    }
    #[cfg(not(feature = "own-o0-heap-map-profile-experimental"))]
    {
        // Same destination preflight as the original typed profile, even when
        // the compiler was built without either native code generator.
        let name = output
            .file_name()
            .ok_or_else(|| rejected("typed-sequence output requires a file name".into()))?;
        let parent = output
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let parent = std::fs::canonicalize(parent)
            .map_err(|why| rejected(format!("output directory: {why}")))?;
        let destination = parent.join(name);
        match std::fs::symlink_metadata(&destination) {
            Ok(_) => {
                return Err(rejected(format!(
                    "output already exists: {}",
                    destination.display()
                )));
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
            Err(e) => {
                return Err(rejected(format!(
                    "cannot check output {}: {e}",
                    destination.display()
                )));
            }
        }
        rable_logic::heap_map_proof::verify_classified(&source)
            .map_err(|why| rejected(format!("map proof: {why:?}")))?;
        Err("own O0 heap-map profile unavailable: use a Linux x86-64 CLI with the own-o0-heap-map-profile-experimental feature; no backend fallback".into())
    }
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn build_own_heap_map_profile(_path: &Path, _output: &Path) -> Result<u8, String> {
    Err("build --profile heap-map requires Linux x86-64".into())
}
