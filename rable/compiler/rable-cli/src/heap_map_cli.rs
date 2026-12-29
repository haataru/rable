//! Explicit bounded standalone heap-map build. All model evidence is
//! derived from one immutable source snapshot, no generated process.
use std::path::Path;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build(path: &Path, output: &Path) -> Result<u8, String> {
    // Refuse existing destination (also a source alias/dangling symlink)
    // before reading or proving. The codegen gate repeats no-clobber
    // validation and final hard-link publication is atomic.
    match std::fs::symlink_metadata(output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    let source = super::project::load_heap_map_source(path).map_err(|why| why.human(path))?;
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
        Ok(0)
    }
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub(super) fn build(_path: &Path, _output: &Path) -> Result<u8, String> {
    Err("build --profile heap-map requires Linux x86-64".into())
}
