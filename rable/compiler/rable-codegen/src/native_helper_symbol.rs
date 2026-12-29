//! Shared read-only lookup of the fixed linked scalar helper.
//! This is ELF metadata validation, not proof, call, or execution authority.
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionKind, SymbolKind,
    read::elf::ElfFile64,
};

pub(super) const HELPER: &str = "rable_entry_scalar";

pub(super) fn helper_entry(bytes: &[u8]) -> Result<u64, String> {
    let file = ElfFile64::<object_reader::Endianness>::parse(bytes).map_err(|e| e.to_string())?;
    if file.kind() != ObjectKind::Executable
        || file.architecture() != Architecture::X86_64
        || !file.is_64()
        || !file.is_little_endian()
        || file.dynamic_symbols().next().is_some()
    {
        return Err("pure byte stdio requires a static x86-64 ELF64 executable".into());
    }
    let mut symbols = file.symbols().filter(|symbol| symbol.name() == Ok(HELPER));
    let selected = symbols.next().ok_or("missing linked scalar helper")?;
    if symbols.next().is_some()
        || !selected.is_global()
        || !selected.is_definition()
        || selected.kind() != SymbolKind::Text
        || selected.address() == 0
        || selected.size() == 0
        || !selected
            .section_index()
            .and_then(|i| file.section_by_index(i).ok())
            .is_some_and(|s| s.kind() == SectionKind::Text)
    {
        return Err("invalid or ambiguous linked scalar helper".into());
    }
    Ok(selected.address())
}
