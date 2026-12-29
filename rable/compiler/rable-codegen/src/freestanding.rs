//! Validate the serialized target artifact and publish it without replacing
//! any existing path. Neither operation runs platform commands.
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationTarget, SectionKind,
    SymbolKind, read::elf::ElfFile64,
};
use std::collections::BTreeSet;
#[cfg(any(test, feature = "legacy-cranelift"))]
use std::io::Write;
#[cfg(any(test, feature = "legacy-cranelift"))]
use std::path::Path;

/// Reject accidental external symbols and compiler-emitted library calls.
/// The source ABI exposes only one closed entry; even an otherwise valid
/// Cranelift object is not admitted when its serialized metadata disagrees.
#[cfg(any(test, feature = "legacy-cranelift"))]
pub(super) fn validate(bytes: &[u8]) -> Result<(), String> {
    validate_expected(bytes, b"rable_entry")
}
pub(super) fn validate_scalar(bytes: &[u8]) -> Result<(), String> {
    validate_expected(bytes, b"rable_entry_scalar")
}
fn validate_expected(bytes: &[u8], expected: &[u8]) -> Result<(), String> {
    validate_catalog(bytes, &[expected])
}

#[cfg(test)]
pub(super) fn validate_scalar_companions(bytes: &[u8], expected: &[String]) -> Result<(), String> {
    let names = expected.iter().map(String::as_bytes).collect::<Vec<_>>();
    validate_catalog(bytes, &names)
}

fn validate_catalog(bytes: &[u8], expected: &[&[u8]]) -> Result<(), String> {
    let catalog = expected.iter().copied().collect::<BTreeSet<_>>();
    if catalog.is_empty() || catalog.len() != expected.len() {
        return Err("invalid exact freestanding export catalog".into());
    }
    let file = ElfFile64::<object_reader::Endianness>::parse(bytes)
        .map_err(|e| format!("invalid freestanding ELF: {e}"))?;
    if file.kind() != ObjectKind::Relocatable
        || file.architecture() != Architecture::X86_64
        || !file.is_64()
        || !file.is_little_endian()
    {
        return Err("freestanding target must be little-endian x86-64 ELF64 ET_REL".into());
    }
    if file.dynamic_symbols().next().is_some() {
        return Err("dynamic symbols are not supported in a freestanding object".into());
    }
    for section in file.sections() {
        let name = section
            .name()
            .map_err(|e| format!("invalid freestanding section: {e}"))?;
        if matches!(name, ".interp" | ".dynamic" | ".dynsym" | ".dynstr") {
            return Err(
                "dynamic runtime sections are not supported in a freestanding object".into(),
            );
        }
        for (_, reloc) in section.relocations() {
            if let RelocationTarget::Symbol(index) = reloc.target()
                && file
                    .symbol_by_index(index)
                    .map_err(|e| format!("invalid freestanding relocation: {e}"))?
                    .is_undefined()
            {
                return Err("unresolved freestanding relocation".into());
            }
        }
    }
    let mut entries = BTreeSet::new();
    for symbol in file.symbols() {
        let name = symbol
            .name_bytes()
            .map_err(|e| format!("invalid freestanding symbol: {e}"))?;
        if symbol.is_undefined() && !(symbol.index().0 == 0 && name.is_empty()) {
            return Err(format!(
                "unresolved freestanding symbol: {}",
                String::from_utf8_lossy(name)
            ));
        }
        if symbol.is_weak() {
            return Err("weak freestanding symbols are not supported".into());
        }
        if symbol.is_global() {
            if !catalog.contains(name)
                || !symbol.is_definition()
                || symbol.kind() != SymbolKind::Text
            {
                return Err(format!(
                    "unexpected freestanding export: {}",
                    String::from_utf8_lossy(name)
                ));
            }
            let section = symbol
                .section_index()
                .ok_or("freestanding entry must be in a text section")?;
            if file
                .section_by_index(section)
                .map_err(|e| format!("invalid freestanding entry section: {e}"))?
                .kind()
                != SectionKind::Text
            {
                return Err("freestanding entry must be in a text section".into());
            }
            if !entries.insert(name) {
                return Err("duplicate freestanding export".into());
            }
        }
    }
    if entries != catalog {
        if let [only] = expected {
            return Err(format!(
                "freestanding object must export exactly one {} function",
                String::from_utf8_lossy(only)
            ));
        }
        return Err(
            "freestanding object does not export the exact private scalar wrapper catalog".into(),
        );
    }
    Ok(())
}

#[cfg(any(test, feature = "legacy-cranelift"))]
pub(super) fn publish(bytes: &[u8], output: &Path) -> Result<(), String> {
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut temporary = tempfile::Builder::new()
        .prefix(".rable-object-")
        .tempfile_in(parent)
        .map_err(|e| format!("creating temporary object: {e}"))?;
    temporary
        .write_all(bytes)
        .map_err(|e| format!("writing temporary object: {e}"))?;
    temporary
        .flush()
        .map_err(|e| format!("flushing temporary object: {e}"))?;
    temporary.persist_noclobber(output).map_err(|e| {
        format!(
            "installing {} without replacement: {}",
            output.display(),
            e.error
        )
    })?;
    Ok(())
}
