//! Experimental compiler-private buffer linkage.
//! Only the closed byte-buffer admission path and fixed test fixtures can reach this module.
#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
pub(super) mod path_pair_link;
#[cfg(test)]
mod path_pair_preparation;
#[cfg(test)]
use super::*;
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-line-model",
    feature = "own-o0-prefix-model",
    feature = "own-o0-scalar-stream-model",
    feature = "own-o0-file-buffer-model",
    feature = "own-o0-typed-vector-model",
    feature = "own-o0-legacy-map-model",
    feature = "own-o0-typed-heap-map-model",
    feature = "own-o0-typed-heap-set-model"
))]
use crate::native_link::run;
#[cfg(test)]
use cranelift_codegen::ir::{InstBuilder, condcodes::IntCC};
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionKind, SymbolKind,
    read::elf::ElfFile64,
};
use std::collections::BTreeSet;
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-line-model",
    feature = "own-o0-prefix-model",
    feature = "own-o0-scalar-stream-model",
    feature = "own-o0-file-buffer-model",
    feature = "own-o0-typed-vector-model",
    feature = "own-o0-legacy-map-model",
    feature = "own-o0-typed-heap-map-model",
    feature = "own-o0-typed-heap-set-model"
))]
use std::{fs, process::Command};

#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-prefix-model",
    feature = "own-o0-file-fold-model",
    feature = "own-o0-scalar-stream-model",
    feature = "own-o0-file-buffer-model",
    feature = "own-o0-typed-vector-model",
    feature = "own-o0-legacy-map-model",
    feature = "own-o0-typed-heap-map-model",
    feature = "own-o0-typed-heap-set-model"
))]
const RUNTIME_SOURCE: &str = include_str!("../../rable-runtime/native/linux-buffer.rs");

pub(super) const FUNCTIONS: [(&str, usize); 8] = [
    ("rable_buffer_new", 1),
    ("rable_buffer_grow", 2),
    ("rable_buffer_push", 2),
    ("rable_buffer_read", 2),
    ("rable_buffer_write", 3),
    ("rable_buffer_len", 1),
    ("rable_buffer_cap", 1),
    ("rable_buffer_release", 1),
];

pub(super) fn validate_object(
    bytes: &[u8],
    imports: &BTreeSet<&str>,
    exports: &BTreeSet<&str>,
) -> Result<(), String> {
    validate_object_kind(bytes, imports, exports, None)
}
fn validate_object_kind(
    bytes: &[u8],
    imports: &BTreeSet<&str>,
    exports: &BTreeSet<&str>,
    map_tier: Option<u64>,
) -> Result<(), String> {
    validate_object_mode(bytes, imports, exports, ObjectMode::MapOrBuffer(map_tier))
}

// Set is a separate private object admission, not a map tier or a flag
// inferred from exports. Legacy callers retain the original validator API.
enum ObjectMode {
    MapOrBuffer(Option<u64>),
    #[cfg(any(
        test,
        feature = "legacy-cranelift",
        feature = "own-o0-typed-heap-set-model"
    ))]
    Set,
    #[cfg(test)]
    PathPair,
    #[cfg(test)]
    Iterator,
}
fn validate_object_mode(
    bytes: &[u8],
    imports: &BTreeSet<&str>,
    exports: &BTreeSet<&str>,
    mode: ObjectMode,
) -> Result<(), String> {
    #[cfg(test)]
    let path_state = matches!(&mode, ObjectMode::PathPair);
    #[cfg(not(test))]
    let path_state = false;
    let (map_state, iter_state, expected_marker) = match mode {
        ObjectMode::MapOrBuffer(map_tier) => {
            let admitted = matches!(map_tier, None | Some(8 | 16 | 64 | 256 | 4096));
            if !admitted {
                return Err("unknown map object tier".into());
            }
            (
                map_tier.is_some(),
                false,
                map_tier.filter(|&n| n != 8).map(|n| ("rable_map_tier", n)),
            )
        }
        #[cfg(any(
            test,
            feature = "legacy-cranelift",
            feature = "own-o0-typed-heap-set-model"
        ))]
        ObjectMode::Set => (true, false, Some(("rable_set_mode", 1u64))),
        #[cfg(test)]
        ObjectMode::PathPair => (false, false, None),
        #[cfg(test)]
        ObjectMode::Iterator => (true, true, Some(("rable_map_iter_mode", 1u64))),
    };
    let file = ElfFile64::<object_reader::Endianness>::parse(bytes)
        .map_err(|e| format!("invalid buffer ELF: {e}"))?;
    if file.kind() != ObjectKind::Relocatable
        || file.architecture() != Architecture::X86_64
        || !file.is_64()
        || !file.is_little_endian()
        || file.dynamic_symbols().next().is_some()
    {
        return Err("buffer object must be static x86-64 ELF64 ET_REL".into());
    }
    for section in file.sections() {
        let name = section.name().map_err(|e| e.to_string())?;
        if matches!(name, ".interp" | ".dynamic" | ".dynsym" | ".dynstr") {
            return Err("buffer object has a dynamic section".into());
        }
    }

    let mut actual_imports = BTreeSet::new();
    let mut actual_exports = BTreeSet::new();
    let mut actual_map_state = false;
    let mut actual_path_state = false;
    let mut actual_iter_state = false;
    let mut actual_marker = None;
    for symbol in file.symbols() {
        let name = symbol.name().map_err(|e| e.to_string())?;
        if symbol.is_weak() {
            return Err(format!("weak buffer symbol: {name}"));
        }
        if matches!(
            name,
            "rable_map_tier" | "rable_map_iter_mode" | "rable_set_mode"
        ) {
            let (expected_name, expected) =
                expected_marker.ok_or("unexpected collection marker")?;
            let section = symbol
                .section_index()
                .and_then(|i| file.section_by_index(i).ok())
                .ok_or("map tier marker section absent")?;
            let data = section
                .data_range(symbol.address(), symbol.size())
                .map_err(|e| e.to_string())?
                .ok_or("map tier marker outside section")?;
            if name != expected_name
                || !symbol.is_global()
                || !symbol.is_definition()
                || symbol.kind() != SymbolKind::Data
                || section.kind() != SectionKind::ReadOnlyData
                || section.align() < 8
                || !symbol.address().is_multiple_of(8)
                || symbol.size() != 8
                || data != expected.to_le_bytes()
                || actual_marker.replace((expected_name, expected)).is_some()
            {
                return Err("map tier marker differs".into());
            }
            continue;
        }
        if name == "rable_path_buffer_state" {
            let section = symbol
                .section_index()
                .and_then(|i| file.section_by_index(i).ok())
                .ok_or("path buffer state section absent")?;
            let data = section
                .data_range(symbol.address(), symbol.size())
                .map_err(|e| e.to_string())?
                .ok_or("path buffer state outside data")?;
            if !path_state
                || actual_path_state
                || !symbol.is_global()
                || !symbol.is_definition()
                || symbol.kind() != SymbolKind::Data
                || section.kind() != SectionKind::Data
                || section.align() < 8
                || !symbol.address().is_multiple_of(8)
                || symbol.size() != 520
                || data.len() != 520
                || data[..512].iter().any(|b| *b != 0)
                || data[512..] != 1u64.to_le_bytes()
            {
                return Err("path buffer state ABI differs".into());
            }
            actual_path_state = true;
            continue;
        }
        if name == "rable_map_iter_state" {
            let section = symbol
                .section_index()
                .and_then(|i| file.section_by_index(i).ok())
                .ok_or("iterator state section absent")?;
            let data = section
                .data_range(symbol.address(), symbol.size())
                .map_err(|e| e.to_string())?
                .ok_or("iterator state outside data")?;
            if !iter_state
                || actual_iter_state
                || !symbol.is_global()
                || !symbol.is_definition()
                || symbol.kind() != SymbolKind::Data
                || section.kind() != SectionKind::Data
                || section.align() < 8
                || !symbol.address().is_multiple_of(8)
                || symbol.size() != 184
                || data.len() != 184
                || data[..128].iter().any(|&b| b != 0)
                || data[128..136] != 1u64.to_le_bytes()
                || data[136..].iter().any(|&b| b != 0)
            {
                return Err("iterator sidecar ABI differs".into());
            }
            actual_iter_state = true;
            continue;
        }
        if symbol.is_undefined() {
            if symbol.index().0 == 0 && name.is_empty() {
                continue;
            }
            if !imports.contains(name) || !actual_imports.insert(name) {
                return Err(format!("unexpected or repeated buffer import: {name}"));
            }
        } else if symbol.is_global() {
            if map_state && name == "rable_map_state" {
                let section = symbol
                    .section_index()
                    .and_then(|i| file.section_by_index(i).ok())
                    .ok_or("map state section absent")?;
                let data = section
                    .data_range(symbol.address(), symbol.size())
                    .map_err(|e| e.to_string())?
                    .ok_or("map state outside data")?;
                if actual_map_state
                    || !symbol.is_definition()
                    || symbol.kind() != SymbolKind::Data
                    || section.kind() != SectionKind::Data
                    || section.align() < 8
                    || !symbol.address().is_multiple_of(8)
                    || symbol.size() != 520
                    || data.len() != 520
                    || data[..512].iter().any(|&b| b != 0)
                    || data[512..] != 1u64.to_le_bytes()
                {
                    return Err("map static descriptor ABI differs".into());
                }
                actual_map_state = true;
                continue;
            }
            let code_section = symbol
                .section_index()
                .and_then(|index| file.section_by_index(index).ok())
                .is_some_and(|s| s.kind() == SectionKind::Text);
            if !code_section
                || !exports.contains(name)
                || !symbol.is_definition()
                || symbol.kind() != SymbolKind::Text
                || !actual_exports.insert(name)
            {
                return Err(format!("unexpected or repeated buffer export: {name}"));
            }
        }
    }
    if &actual_imports != imports
        || &actual_exports != exports
        || actual_path_state != path_state
        || actual_map_state != map_state
        || actual_iter_state != iter_state
        || actual_marker != expected_marker
    {
        return Err("buffer object symbol set differs from fixed ABI".into());
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum HeapMapRuntimeTier {
    Slots8,
    Slots16,
    Slots64,
    Slots256,
    Slots4096,
}
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-legacy-map-model",
    feature = "own-o0-typed-heap-map-model"
))]
impl HeapMapRuntimeTier {
    fn slots(self) -> u64 {
        match self {
            Self::Slots8 => 8,
            Self::Slots16 => 16,
            Self::Slots64 => 64,
            Self::Slots256 => 256,
            Self::Slots4096 => 4096,
        }
    }
    fn cfg(self) -> Option<&'static str> {
        match self {
            Self::Slots8 => None,
            Self::Slots16 => Some("rable_buffer_heap_map_slots16"),
            Self::Slots64 => Some("rable_buffer_heap_map_slots64"),
            Self::Slots256 => Some("rable_buffer_heap_map_slots256"),
            Self::Slots4096 => Some("rable_buffer_heap_map_slots4096"),
        }
    }
}
/// Private validation seam for the own-O0 associative caller. The original
/// compiler-owned runtime catalog and exact storage marker checks are reused.
#[cfg(any(test, feature = "own-o0-typed-heap-set-model"))]
pub(super) fn validate_narrow_heap_runtime(bytes: &[u8], set: bool) -> Result<(), String> {
    if set {
        validate_object_mode(bytes, &BTreeSet::new(), &set_exports(), ObjectMode::Set)
    } else {
        validate_object_kind(bytes, &BTreeSet::new(), &map_exports(), Some(8))
    }
}

/// Reuse the exact original fixed-tier validator; there is no new runtime
/// implementation or user-selected marker. Call only with a sealed source tier.
#[cfg(any(
    test,
    feature = "own-o0-typed-heap-map-model",
    feature = "own-o0-legacy-map-model"
))]
pub(super) fn validate_tier_heap_runtime(
    bytes: &[u8],
    tier: HeapMapRuntimeTier,
) -> Result<(), String> {
    validate_object_kind(bytes, &BTreeSet::new(), &map_exports(), Some(tier.slots()))
}

#[cfg(any(test, feature = "legacy-cranelift"))]
pub(super) fn compile_heap_map_runtime() -> Result<Vec<u8>, String> {
    compile_heap_map_runtime_tier(HeapMapRuntimeTier::Slots8)
}
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-legacy-map-model",
    feature = "own-o0-typed-heap-map-model"
))]
pub(super) fn compile_heap_map_runtime_tier(tier: HeapMapRuntimeTier) -> Result<Vec<u8>, String> {
    let bytes = compile_collection_runtime_object(tier.cfg(), tier.cfg().is_some())?;
    validate_object_kind(&bytes, &BTreeSet::new(), &map_exports(), Some(tier.slots()))?;
    Ok(bytes)
}
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-legacy-map-model",
    feature = "own-o0-typed-heap-map-model",
    feature = "own-o0-typed-heap-set-model"
))]
fn compile_collection_runtime_object(
    optional_cfg: Option<&str>,
    direct_control: bool,
) -> Result<Vec<u8>, String> {
    let tmp = tempfile::tempdir().map_err(|e| e.to_string())?;
    fs::write(tmp.path().join("runtime.rs"), RUNTIME_SOURCE).map_err(|e| e.to_string())?;
    let mut command = Command::new("rustc");
    command.current_dir(tmp.path()).args([
        "--edition",
        "2024",
        "--target",
        "x86_64-unknown-linux-gnu",
        "--crate-type",
        "lib",
        "--emit=obj",
        "-C",
        "opt-level=2",
        "-C",
        "panic=abort",
        "-C",
        "relocation-model=static",
        "-D",
        "warnings",
        "--cfg",
        "rable_buffer_heap_map",
    ]);
    if let Some(flag) = optional_cfg {
        command.args(["--cfg", flag]);
    }
    if direct_control {
        // The wider exact capacity match must not introduce an indirect jump
        // table into the bounded independent decoder's direct-control profile.
        // Leave the original Slots8 compiler arguments unchanged.
        command.args(["-C", "jump-tables=no"]);
    }
    run(command.args(["runtime.rs", "-o", "runtime.o"]))?;
    fs::read(tmp.path().join("runtime.o")).map_err(|e| e.to_string())
}
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-legacy-map-model",
    feature = "own-o0-typed-heap-map-model",
    feature = "own-o0-typed-heap-set-model"
))]
fn map_exports() -> BTreeSet<&'static str> {
    [
        "rable_map_create",
        "rable_map_try_reserve",
        "rable_map_put",
        "rable_map_get",
        "rable_map_remove",
        "rable_map_drop",
    ]
    .into()
}

#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-typed-heap-set-model"
))]
fn set_exports() -> BTreeSet<&'static str> {
    [
        "rable_map_create",
        "rable_map_try_reserve",
        "rable_set_insert",
        "rable_map_get",
        "rable_map_remove",
        "rable_map_drop",
    ]
    .into()
}

#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-typed-heap-set-model"
))]
pub(super) fn compile_heap_set_runtime() -> Result<Vec<u8>, String> {
    let bytes = compile_collection_runtime_object(Some("rable_buffer_heap_set"), false)?;
    validate_object_mode(&bytes, &BTreeSet::new(), &set_exports(), ObjectMode::Set)?;
    Ok(bytes)
}

#[test]
fn private_heap_set_runtime_exact_isolated_object_and_map_cross_denial_without_launch() {
    let bytes = compile_heap_set_runtime().unwrap();
    // Both ways reject a mismatched storage interpretation, even if the
    // caller attempts to supply the other catalog of callable exports.
    for tier in [
        HeapMapRuntimeTier::Slots8,
        HeapMapRuntimeTier::Slots16,
        HeapMapRuntimeTier::Slots64,
        HeapMapRuntimeTier::Slots256,
        HeapMapRuntimeTier::Slots4096,
    ] {
        let map = compile_heap_map_runtime_tier(tier).unwrap();
        assert!(
            validate_object_mode(&map, &BTreeSet::new(), &set_exports(), ObjectMode::Set).is_err()
        );
        assert!(
            validate_object_mode(&map, &BTreeSet::new(), &map_exports(), ObjectMode::Set).is_err()
        );
        assert!(
            validate_object_kind(&bytes, &BTreeSet::new(), &map_exports(), Some(tier.slots()))
                .is_err()
        );
        assert!(
            validate_object_kind(&bytes, &BTreeSet::new(), &set_exports(), Some(tier.slots()))
                .is_err()
        );
    }
    assert!(validate_object(&bytes, &BTreeSet::new(), &FUNCTIONS.map(|(n, _)| n).into()).is_err());
    assert!(
        validate_object_mode(&bytes, &BTreeSet::new(), &map_exports(), ObjectMode::Set).is_err()
    );

    // Tamper the actual marker word in the object, rather than merely
    // asking the validator to select a different expected mode.
    let file = ElfFile64::<object_reader::Endianness>::parse(&*bytes).unwrap();
    let marker = file
        .symbols()
        .find(|s| s.name() == Ok("rable_set_mode"))
        .unwrap();
    let section = file
        .section_by_index(marker.section_index().unwrap())
        .unwrap();
    let (offset, _) = section.file_range().unwrap();
    let at = usize::try_from(offset + marker.address() - section.address()).unwrap();
    let mut wrong = bytes.clone();
    wrong[at] ^= 1;
    assert!(
        validate_object_mode(&wrong, &BTreeSet::new(), &set_exports(), ObjectMode::Set).is_err()
    );
}

#[test]
fn private_heap_set_runtime_rejects_mixed_and_standalone_cfg_without_launch() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("runtime.rs"), RUNTIME_SOURCE).unwrap();
    for mixed in [
        None,
        Some("rable_buffer_heap_map_slots16"),
        Some("rable_buffer_heap_map_slots64"),
        Some("rable_buffer_heap_map_slots256"),
        Some("rable_buffer_heap_map_slots4096"),
        Some("rable_buffer_heap_map_iterator"),
        Some("rable_buffer_bulk"),
        Some("rable_buffer_utf8"),
        Some("rable_buffer_stream"),
        Some("rable_buffer_file"),
        Some("rable_buffer_path_valid"),
        Some("rable_buffer_typed_tail"),
    ] {
        let mut command = Command::new("rustc");
        command.current_dir(dir.path()).args([
            "--edition",
            "2024",
            "--target",
            "x86_64-unknown-linux-gnu",
            "--crate-type",
            "lib",
            "--emit=obj",
            "-C",
            "panic=abort",
            "--cfg",
            "rable_buffer_heap_set",
        ]);
        if let Some(flag) = mixed {
            command.args(["--cfg", "rable_buffer_heap_map", "--cfg", flag]);
        }
        let result = command
            .args(["runtime.rs", "-o", "invalid.o"])
            .output()
            .unwrap();
        assert!(!result.status.success());
        let errors = String::from_utf8_lossy(&result.stderr);
        assert!(errors.contains("heap-set") || errors.contains("heap-map"));
        assert!(!dir.path().join("invalid.o").exists());
    }
}

#[cfg(test)]
fn iterator_exports() -> BTreeSet<&'static str> {
    let mut exports = map_exports();
    exports.extend([
        "rable_map_iter_begin",
        "rable_map_iter_next",
        "rable_map_iter_end",
    ]);
    exports
}

#[cfg(test)]
pub(super) fn compile_heap_map_iterator_runtime() -> Result<Vec<u8>, String> {
    let bytes = compile_collection_runtime_object(Some("rable_buffer_heap_map_iterator"), true)?;
    validate_object_mode(
        &bytes,
        &BTreeSet::new(),
        &iterator_exports(),
        ObjectMode::Iterator,
    )?;
    Ok(bytes)
}

#[test]
fn private_heap_map_iterator_runtime_exact_sidecar_marker_and_cross_mode_without_launch() {
    let bytes = compile_heap_map_iterator_runtime().unwrap();
    let set = compile_heap_set_runtime().unwrap();
    assert!(
        validate_object_mode(
            &set,
            &BTreeSet::new(),
            &iterator_exports(),
            ObjectMode::Iterator
        )
        .is_err()
    );
    assert!(
        validate_object_mode(&bytes, &BTreeSet::new(), &set_exports(), ObjectMode::Set).is_err()
    );
    for tier in [
        HeapMapRuntimeTier::Slots8,
        HeapMapRuntimeTier::Slots16,
        HeapMapRuntimeTier::Slots64,
        HeapMapRuntimeTier::Slots256,
        HeapMapRuntimeTier::Slots4096,
    ] {
        let map = compile_heap_map_runtime_tier(tier).unwrap();
        assert!(
            validate_object_mode(
                &map,
                &BTreeSet::new(),
                &iterator_exports(),
                ObjectMode::Iterator
            )
            .is_err()
        );
        assert!(
            validate_object_mode(&map, &BTreeSet::new(), &map_exports(), ObjectMode::Iterator)
                .is_err()
        );
        assert!(
            validate_object_kind(&bytes, &BTreeSet::new(), &map_exports(), Some(tier.slots()))
                .is_err()
        );
        assert!(
            validate_object_kind(
                &bytes,
                &BTreeSet::new(),
                &iterator_exports(),
                Some(tier.slots())
            )
            .is_err()
        );
    }
    assert!(validate_object(&bytes, &BTreeSet::new(), &FUNCTIONS.map(|(n, _)| n).into()).is_err());
    let file = ElfFile64::<object_reader::Endianness>::parse(&*bytes).unwrap();
    for (name, relative) in [
        ("rable_map_iter_mode", 0),
        ("rable_map_iter_state", 0),
        ("rable_map_iter_state", 128),
        ("rable_map_iter_state", 176),
    ] {
        let symbol = file.symbols().find(|s| s.name() == Ok(name)).unwrap();
        let section = file
            .section_by_index(symbol.section_index().unwrap())
            .unwrap();
        let (offset, _) = section.file_range().unwrap();
        assert!(relative < symbol.size());
        let at = usize::try_from(offset + symbol.address() - section.address() + relative).unwrap();
        let mut wrong = bytes.clone();
        wrong[at] ^= 1;
        assert!(
            validate_object_mode(
                &wrong,
                &BTreeSet::new(),
                &iterator_exports(),
                ObjectMode::Iterator
            )
            .is_err()
        );
    }
}

#[test]
fn private_heap_map_iterator_runtime_rejects_mixed_and_standalone_cfg_without_launch() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("runtime.rs"), RUNTIME_SOURCE).unwrap();
    for mixed in [
        None,
        Some("rable_buffer_heap_map_slots16"),
        Some("rable_buffer_heap_map_slots64"),
        Some("rable_buffer_heap_map_slots256"),
        Some("rable_buffer_heap_map_slots4096"),
        Some("rable_buffer_heap_set"),
        Some("rable_buffer_bulk"),
        Some("rable_buffer_utf8"),
        Some("rable_buffer_stream"),
        Some("rable_buffer_file"),
        Some("rable_buffer_path_valid"),
        Some("rable_buffer_typed_tail"),
    ] {
        let mut command = Command::new("rustc");
        command.current_dir(dir.path()).args([
            "--edition",
            "2024",
            "--target",
            "x86_64-unknown-linux-gnu",
            "--crate-type",
            "lib",
            "--emit=obj",
            "-C",
            "panic=abort",
            "--cfg",
            "rable_buffer_heap_map_iterator",
        ]);
        if let Some(flag) = mixed {
            command.args(["--cfg", "rable_buffer_heap_map", "--cfg", flag]);
        }
        let result = command
            .args(["runtime.rs", "-o", "invalid.o"])
            .output()
            .unwrap();
        assert!(!result.status.success());
        assert!(String::from_utf8_lossy(&result.stderr).contains("heap-map"));
        assert!(!dir.path().join("invalid.o").exists());
    }
}

#[test]
fn private_heap_map_runtime_exact_isolated_object_without_launch() {
    let bytes = compile_heap_map_runtime().unwrap();
    // Ordinary buffer admission must not accept map data or function exports.
    assert!(
        validate_object(
            &bytes,
            &BTreeSet::new(),
            &FUNCTIONS.map(|(name, _)| name).into()
        )
        .is_err()
    );
    let file = ElfFile64::<object_reader::Endianness>::parse(&*bytes).unwrap();
    let state = file
        .symbols()
        .find(|s| s.name() == Ok("rable_map_state"))
        .unwrap();
    assert_eq!(state.size(), 520);
    assert_eq!(state.kind(), SymbolKind::Data);
}
#[test]
fn private_heap_map_runtime_exact_wide_tiers_and_cross_tier_denial_without_launch() {
    let tiers = [
        HeapMapRuntimeTier::Slots8,
        HeapMapRuntimeTier::Slots16,
        HeapMapRuntimeTier::Slots64,
        HeapMapRuntimeTier::Slots256,
    ];
    for tier in tiers {
        let bytes = compile_heap_map_runtime_tier(tier).unwrap();
        for other in tiers {
            let accepted = validate_object_kind(
                &bytes,
                &BTreeSet::new(),
                &map_exports(),
                Some(other.slots()),
            )
            .is_ok();
            assert_eq!(accepted, other == tier);
        }
        assert!(
            validate_object(&bytes, &BTreeSet::new(), &FUNCTIONS.map(|(n, _)| n).into()).is_err()
        );
    }
}
#[test]
fn private_slots256_runtime_rejects_mixed_and_standalone_cfg_without_launch() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("runtime.rs"), RUNTIME_SOURCE).unwrap();
    for flags in [
        vec!["rable_buffer_heap_map_slots256"],
        vec![
            "rable_buffer_heap_map",
            "rable_buffer_heap_map_slots16",
            "rable_buffer_heap_map_slots256",
        ],
        vec![
            "rable_buffer_heap_map",
            "rable_buffer_heap_map_slots64",
            "rable_buffer_heap_map_slots256",
        ],
        vec![
            "rable_buffer_heap_map",
            "rable_buffer_heap_map_slots256",
            "rable_buffer_utf8",
        ],
    ] {
        let mut command = Command::new("rustc");
        command.current_dir(dir.path()).args([
            "--edition",
            "2024",
            "--target",
            "x86_64-unknown-linux-gnu",
            "--crate-type",
            "lib",
            "--emit=obj",
            "-C",
            "panic=abort",
        ]);
        for flag in flags {
            command.args(["--cfg", flag]);
        }
        let result = command
            .args(["runtime.rs", "-o", "invalid.o"])
            .output()
            .unwrap();
        assert!(!result.status.success());
        assert!(String::from_utf8_lossy(&result.stderr).contains("heap-map"));
        assert!(!dir.path().join("invalid.o").exists());
    }
}

#[test]
fn private_slots4096_runtime_exact_object_and_cross_tier_denial_without_launch() {
    use HeapMapRuntimeTier as Tier;
    let bytes = compile_heap_map_runtime_tier(Tier::Slots4096).unwrap();
    for other in [Tier::Slots8, Tier::Slots16, Tier::Slots64, Tier::Slots256] {
        let prior = compile_heap_map_runtime_tier(other).unwrap();
        assert!(
            validate_object_kind(&prior, &BTreeSet::new(), &map_exports(), Some(4096)).is_err()
        );
        assert!(
            validate_object_kind(
                &bytes,
                &BTreeSet::new(),
                &map_exports(),
                Some(other.slots())
            )
            .is_err()
        );
    }
    assert!(validate_object(&bytes, &BTreeSet::new(), &FUNCTIONS.map(|(n, _)| n).into()).is_err());
}

#[test]
fn private_slots4096_runtime_rejects_mixed_and_standalone_cfg_without_launch() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("runtime.rs"), RUNTIME_SOURCE).unwrap();
    let invalid = [
        None,
        Some("rable_buffer_heap_map_slots16"),
        Some("rable_buffer_heap_map_slots64"),
        Some("rable_buffer_heap_map_slots256"),
        Some("rable_buffer_bulk"),
        Some("rable_buffer_utf8"),
        Some("rable_buffer_stream"),
        Some("rable_buffer_file"),
        Some("rable_buffer_path_valid"),
        Some("rable_buffer_typed_tail"),
    ];
    for mixed in invalid {
        let mut command = Command::new("rustc");
        command.current_dir(dir.path()).args([
            "--edition",
            "2024",
            "--target",
            "x86_64-unknown-linux-gnu",
            "--crate-type",
            "lib",
            "--emit=obj",
            "-C",
            "panic=abort",
            "--cfg",
            "rable_buffer_heap_map_slots4096",
        ]);
        if let Some(flag) = mixed {
            command.args(["--cfg", "rable_buffer_heap_map", "--cfg", flag]);
        }
        let result = command
            .args(["runtime.rs", "-o", "invalid.o"])
            .output()
            .unwrap();
        assert!(!result.status.success());
        assert!(String::from_utf8_lossy(&result.stderr).contains("heap-map"));
        assert!(!dir.path().join("invalid.o").exists());
    }
}
#[cfg(test)]
fn compile_runtime() -> Result<Vec<u8>, String> {
    compile_buffer_runtime(false, false)
}

pub(super) const UTF8_FUNCTION: (&str, usize) = ("rable_buffer_utf8_valid", 1);
pub(super) const APPEND_FUNCTION: (&str, usize) = ("rable_buffer_append_from", 4);
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-file-buffer-model",
    feature = "own-o0-bulk-stream-object"
))]
pub(super) const STREAM_READ_FUNCTION: (&str, usize) = ("rable_buffer_read_stdin", 2);

#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-prefix-model",
    feature = "own-o0-file-fold-model",
    feature = "own-o0-scalar-stream-model",
    feature = "own-o0-file-buffer-model",
    feature = "own-o0-typed-vector-model"
))]
pub(super) const FILE_FUNCTIONS: [(&str, usize); 3] = [
    ("rable_file_open_readonly", 1),
    ("rable_file_read_into", 3),
    ("rable_file_close", 1),
];
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-prefix-model",
    feature = "own-o0-file-fold-model",
    feature = "own-o0-scalar-stream-model",
    feature = "own-o0-file-buffer-model",
    feature = "own-o0-typed-vector-model"
))]
pub(super) const PATH_VALID_FUNCTION: (&str, usize) = ("rable_file_path_valid", 1);

#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-scalar-stream-model",
    feature = "own-o0-typed-vector-model"
))]
pub(super) fn compile_buffer_runtime(utf8: bool, bulk: bool) -> Result<Vec<u8>, String> {
    compile_buffer_runtime_config(utf8, bulk, false, false)
}

#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-prefix-model",
    feature = "own-o0-file-fold-model",
    feature = "own-o0-scalar-stream-model",
    feature = "own-o0-file-buffer-model",
    feature = "own-o0-typed-vector-model"
))]
pub(super) fn compile_buffer_runtime_config(
    utf8: bool,
    bulk: bool,
    file: bool,
    path_valid: bool,
) -> Result<Vec<u8>, String> {
    let mut exports: BTreeSet<_> = FUNCTIONS.map(|(name, _)| name).into();
    if utf8 {
        exports.insert(UTF8_FUNCTION.0);
    }
    if bulk {
        exports.insert("rable_buffer_reserve_additional");
        exports.insert(APPEND_FUNCTION.0);
    }
    if file {
        exports.extend(FILE_FUNCTIONS.map(|(name, _)| name));
    }
    if path_valid {
        exports.insert(PATH_VALID_FUNCTION.0);
    }
    compile_support_object_configured(
        RUNTIME_SOURCE,
        &exports,
        utf8,
        bulk,
        false,
        file,
        path_valid,
    )
}

#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-bulk-stream-linked"
))]
pub(super) fn compile_stream_runtime() -> Result<Vec<u8>, String> {
    let mut exports: BTreeSet<_> = FUNCTIONS.map(|(name, _)| name).into();
    exports.insert(STREAM_READ_FUNCTION.0);
    exports.insert("rable_buffer_write_stdout");
    compile_support_object_configured(RUNTIME_SOURCE, &exports, false, false, true, false, false)
}
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-line-model",
    feature = "own-o0-scalar-stream-model"
))]
pub(super) fn compile_support_object(
    source: &str,
    exports: &BTreeSet<&str>,
) -> Result<Vec<u8>, String> {
    compile_support_object_configured(source, exports, false, false, false, false, false)
}

#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-line-model",
    feature = "own-o0-prefix-model",
    feature = "own-o0-scalar-stream-model",
    feature = "own-o0-file-buffer-model",
    feature = "own-o0-typed-vector-model"
))]
fn compile_support_object_configured(
    source: &str,
    exports: &BTreeSet<&str>,
    utf8: bool,
    bulk: bool,
    stream: bool,
    file: bool,
    path_valid: bool,
) -> Result<Vec<u8>, String> {
    let tmp = tempfile::tempdir().map_err(|e| e.to_string())?;
    fs::write(tmp.path().join("runtime.rs"), source).map_err(|e| e.to_string())?;
    let mut compiler = Command::new("rustc");
    compiler.current_dir(tmp.path()).args([
        "--edition",
        "2024",
        "--target",
        "x86_64-unknown-linux-gnu",
        "--crate-type",
        "lib",
        "--emit=obj",
        "-C",
        "opt-level=2",
        "-C",
        "panic=abort",
        "-C",
        "relocation-model=static",
        "-D",
        "warnings",
    ]);
    if utf8 {
        // Only a compiler-owned operation selects this fixed configuration.
        compiler.args(["--cfg", "rable_buffer_utf8"]);
    }
    if bulk {
        compiler.args(["--cfg", "rable_buffer_bulk"]);
    }
    if stream {
        compiler.args(["--cfg", "rable_buffer_stream"]);
    }
    if file {
        compiler.args(["--cfg", "rable_buffer_file"]);
    }
    if path_valid {
        compiler.args(["--cfg", "rable_buffer_path_valid"]);
    }
    run(compiler.args(["runtime.rs", "-o", "runtime.o"]))?;
    let bytes = fs::read(tmp.path().join("runtime.o")).map_err(|e| e.to_string())?;
    validate_object(&bytes, &BTreeSet::new(), exports)?;
    Ok(bytes)
}

#[cfg(test)]
fn call(
    module: &mut ObjectModule,
    builder: &mut FunctionBuilder<'_>,
    functions: &[cranelift_module::FuncId],
    index: usize,
    args: &[ir::Value],
) -> ir::Value {
    let reference = module.declare_func_in_func(functions[index], builder.func);
    let inst = builder.ins().call(reference, args);
    builder.inst_results(inst)[0]
}

// Return a distinct error code if an observed result is wrong. Every success
// takes the next edge, avoiding the use of uninitialized or failed handles.
#[cfg(test)]
fn check(
    builder: &mut FunctionBuilder<'_>,
    value: ir::Value,
    cc: IntCC,
    expected: i64,
    failure: i64,
) {
    let passed = builder.create_block();
    let failed = builder.create_block();
    let cond = builder.ins().icmp_imm(cc, value, expected);
    builder.ins().brif(cond, passed, &[], failed, &[]);
    builder.switch_to_block(failed);
    let status = builder.ins().iconst(ir::types::I64, failure);
    builder.ins().return_(&[status]);
    builder.switch_to_block(passed);
}

#[cfg(test)]
fn fixture(denied: bool) -> Result<Vec<u8>, String> {
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "rable-buffer-fixture", default_libcall_names())
            .map_err(|e| e.to_string())?,
    );
    let mut funcs = Vec::new();
    for (name, nargs) in FUNCTIONS {
        let mut signature = ir::Signature::new(isa::CallConv::SystemV);
        signature.params = vec![ir::AbiParam::new(ir::types::I64); nargs];
        signature.returns.push(ir::AbiParam::new(ir::types::I64));
        funcs.push(
            module
                .declare_function(name, Linkage::Import, &signature)
                .map_err(|e| e.to_string())?,
        );
    }
    let mut context = module.make_context();
    context.func.signature = ir::Signature::new(isa::CallConv::SystemV);
    context
        .func
        .signature
        .returns
        .push(ir::AbiParam::new(ir::types::I64));
    let entry = module
        .declare_function("rable_main", Linkage::Export, &context.func.signature)
        .map_err(|e| e.to_string())?;
    let mut fb_context = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut context.func, &mut fb_context);
    let block = b.create_block();
    b.switch_to_block(block);
    let zero = b.ins().iconst(ir::types::I64, 0);
    let one = b.ins().iconst(ir::types::I64, 1);
    let two = b.ins().iconst(ir::types::I64, 2);
    let byte = b.ins().iconst(ir::types::I64, 203);
    let replacement = b.ins().iconst(ir::types::I64, 255);
    let maximum = b.ins().iconst(ir::types::I64, 1024 * 1024);
    let handle = call(&mut module, &mut b, &funcs, 0, &[one]);
    check(&mut b, handle, IntCC::SignedGreaterThan, 0, 1);

    macro_rules! expect {
        ($index:expr, [$($arg:expr),*], $value:expr, $error:expr) => {{
            let actual = call(&mut module, &mut b, &funcs, $index, &[$($arg),*]);
            check(&mut b, actual, IntCC::Equal, $value, $error);
        }};
    }
    expect!(2, [handle, byte], 0, 2);
    expect!(
        1,
        [handle, if denied { maximum } else { two }],
        if denied { -7 } else { 0 },
        3
    );
    expect!(5, [handle], 1, 4);
    expect!(6, [handle], if denied { 1 } else { 2 }, 5);
    expect!(3, [handle, zero], 203, 6);
    expect!(3, [handle, one], -5, 7);
    expect!(4, [handle, zero, replacement], 0, 8);
    expect!(3, [handle, zero], 255, 9);
    expect!(7, [handle], 0, 10);
    expect!(5, [handle], -2, 11);
    b.ins().return_(&[zero]);
    b.seal_all_blocks();
    b.finalize();
    module
        .define_function(entry, &mut context)
        .map_err(|e| e.to_string())?;
    module.finish().emit().map_err(|e| e.to_string())
}

#[cfg(test)]
fn link_fixture(denied: bool, output: &Path) -> Result<(), String> {
    let object = fixture(denied)?;
    validate_object(
        &object,
        &FUNCTIONS.map(|(name, _)| name).into(),
        &["rable_main"].into(),
    )?;
    let runtime = compile_runtime()?;
    link_parts(&object, Some(&runtime), None, output)
}

#[test]
fn rejects_unexpected_loader_symbols() {
    let fixture = fixture(false).unwrap();
    // A runtime object cannot be substituted for an admitted caller. Nor can
    // extra arbitrary import names extend the fixed allowlist.
    assert!(validate_object(&fixture, &BTreeSet::new(), &["rable_main"].into()).is_err());
    let mut imports: BTreeSet<&str> = FUNCTIONS.map(|(name, _)| name).into();
    imports.insert("unexpected");
    assert!(validate_object(&fixture, &imports, &["rable_main"].into()).is_err());
}

#[test]
fn private_buffer_elf_observes_normal_and_denied_growth() {
    let work = tempfile::tempdir().unwrap();
    for denied in [false, true] {
        let image = work.path().join(if denied { "denied" } else { "normal" });
        link_fixture(denied, &image).unwrap();
        let image_bytes = fs::read(&image).unwrap();
        let elf = ElfFile64::<object_reader::Endianness>::parse(&*image_bytes).unwrap();
        assert_eq!(elf.kind(), ObjectKind::Executable);
        assert_eq!(elf.architecture(), Architecture::X86_64);
        assert!(elf.dynamic_symbols().next().is_none());
        assert!(elf.section_by_name(".interp").is_none());
        let status = if denied {
            // Limit the static target, not a shell that is already using
            // more virtual memory than the requested 512 KiB.
            Command::new("prlimit")
                .args(["--as=524288:524288", "--"])
                .arg(&image)
                .status()
                .unwrap()
        } else {
            Command::new(&image).status().unwrap()
        };
        assert!(status.success(), "denied={denied}, status={status}");
    }
}

#[cfg(test)]
mod file_preparation;

#[cfg(test)]
pub(super) fn validate_own_iterator_runtime(runtime: &[u8]) -> Result<(), String> {
    validate_object_mode(
        runtime,
        &BTreeSet::new(),
        &iterator_exports(),
        ObjectMode::Iterator,
    )
}
