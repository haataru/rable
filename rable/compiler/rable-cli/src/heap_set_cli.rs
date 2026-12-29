//! Explicit bounded standalone Set build, exact model only; no fallback.
use std::path::Path;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub(super) fn build(path: &Path, output: &Path) -> Result<u8, String> {
    match std::fs::symlink_metadata(output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    let source = super::project::load_heap_set_source(path).map_err(|why| why.human(path))?;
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
