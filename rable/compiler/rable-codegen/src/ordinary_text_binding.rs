//! Shared exact object-to-linked-text audit. Metadata readback only.
use object_reader::{Object, ObjectSection, ObjectSymbol, SymbolKind, read::elf::ElfFile64};
use std::collections::{BTreeMap, BTreeSet};

// Shared closed ordinary object-to-linked-image binding. Global wrappers
// are the exact compiler-selected root symbols; every other admitted text
// function is local. No pointer from an unverified caller selects an extent.
pub(crate) fn bind_ordinary_functions(
    object: &[u8],
    image: &[u8],
    expected: &BTreeMap<String, Vec<String>>,
    global_exports: &BTreeSet<String>,
) -> Result<(), String> {
    use object_reader::{Architecture, ObjectKind, RelocationKind, RelocationTarget, SectionKind};
    let original =
        ElfFile64::<object_reader::Endianness>::parse(object).map_err(|why| why.to_string())?;
    let linked =
        ElfFile64::<object_reader::Endianness>::parse(image).map_err(|why| why.to_string())?;
    if original.kind() != ObjectKind::Relocatable
        || linked.kind() != ObjectKind::Executable
        || original.architecture() != Architecture::X86_64
        || linked.architecture() != Architecture::X86_64
        || !original.is_little_endian()
        || !linked.is_little_endian()
        || original.dynamic_symbols().next().is_some()
        || linked.dynamic_symbols().next().is_some()
        || global_exports.is_empty()
        || global_exports
            .iter()
            .any(|name| !expected.contains_key(name))
    {
        return Err("ordinary companion object/image or exact global catalog differs".into());
    }
    let mut actual = BTreeSet::new();
    for symbol in original
        .symbols()
        .filter(|s| s.is_definition() && s.kind() == SymbolKind::Text)
    {
        let name = symbol.name().map_err(|why| why.to_string())?;
        if !actual.insert(name.to_owned()) {
            return Err("duplicate exact ordinary text definition".into());
        }
    }
    if actual != expected.keys().cloned().collect() {
        return Err("ordinary companion object text definitions differ from source closure".into());
    }
    let mut object_relocations = 0usize;
    for (name, calls) in expected {
        let mut objects = original.symbols().filter(|s| s.name() == Ok(name.as_str()));
        let source = objects
            .next()
            .ok_or("ordinary source object symbol absent")?;
        let mut targets = linked.symbols().filter(|s| s.name() == Ok(name.as_str()));
        let target = targets
            .next()
            .ok_or("ordinary linked function symbol absent")?;
        if objects.next().is_some()
            || targets.next().is_some()
            || !target.is_definition()
            || target.kind() != SymbolKind::Text
            || source.is_global() != global_exports.contains(name.as_str())
            || target.is_global() != global_exports.contains(name.as_str())
            || source.size() == 0
            || source.size() != target.size()
        {
            return Err("ordinary source/linked text symbol identity differs".into());
        }
        let section = original
            .section_by_index(
                source
                    .section_index()
                    .ok_or("ordinary object symbol section absent")?,
            )
            .map_err(|why| why.to_string())?;
        let linked_section = linked
            .section_by_index(
                target
                    .section_index()
                    .ok_or("ordinary linked symbol section absent")?,
            )
            .map_err(|why| why.to_string())?;
        if section.kind() != SectionKind::Text || linked_section.kind() != SectionKind::Text {
            return Err("ordinary helper definition outside text".into());
        }
        let start = source
            .address()
            .checked_sub(section.address())
            .ok_or("ordinary helper section offset underflow")?;
        let end = start
            .checked_add(source.size())
            .ok_or("ordinary helper extent overflow")?;
        let mut bytes = section
            .data_range(source.address(), source.size())
            .map_err(|why| why.to_string())?
            .ok_or("ordinary helper object bytes absent")?
            .to_vec();
        let actual_bytes = linked_section
            .data_range(target.address(), target.size())
            .map_err(|why| why.to_string())?
            .ok_or("ordinary linked helper bytes absent")?;
        let mut actual_calls = Vec::new();
        let mut prior = None;
        for (offset, relocation) in section
            .relocations()
            .filter(|(off, _)| start <= *off && *off < end)
        {
            let at = usize::try_from(offset - start)
                .map_err(|_| "ordinary call relocation offset overflow")?;
            // The existing ordinary emitter's wrapper may serialize a
            // PLT32 relocation to its own local body. Accept that exact
            // object representation only for a defined local text entry
            // with addend -4; below the actual static E8 target must be
            // that function itself, not a PLT stub or external address.
            let reloc_ok = match relocation.kind() {
                RelocationKind::Relative => true,
                RelocationKind::PltRelative => {
                    relocation.addend() == -4
                        && matches!(relocation.target(), RelocationTarget::Symbol(id)
                        if original.symbol_by_index(id).is_ok_and(|s|
                            s.is_definition() && s.kind() == SymbolKind::Text && !s.is_global()))
                }
                _ => false,
            };
            if at == 0
                || prior.is_some_and(|p| at < p + 5)
                || !reloc_ok
                || relocation.size() != 32
                || relocation.has_implicit_addend()
                || bytes.get(at - 1..at + 4) != Some(&[0xe8, 0, 0, 0, 0])
                || actual_bytes.get(at - 1) != Some(&0xe8)
            {
                return Err(format!(
                    "ordinary companion relocation is not one direct call displacement: {name} +{at}: {relocation:?}, object={:?}, linked opcode={:?}",
                    bytes.get(at.saturating_sub(1)..at + 4),
                    actual_bytes.get(at.saturating_sub(1))
                ));
            }
            // ELF may encode a local target as its text section plus an
            // addend. Resolve that exact section/address to one admitted
            // function entry, never to an interior address or external symbol.
            let (target_section, base) = match relocation.target() {
                RelocationTarget::Symbol(id) => {
                    let symbol = original
                        .symbol_by_index(id)
                        .map_err(|why| why.to_string())?;
                    (
                        symbol
                            .section_index()
                            .ok_or("ordinary relocation target is not defined text")?,
                        symbol.address(),
                    )
                }
                RelocationTarget::Section(id) => {
                    let s = original
                        .section_by_index(id)
                        .map_err(|why| why.to_string())?;
                    (id, s.address())
                }
                _ => {
                    return Err(
                        "ordinary direct call relocation target is outside closed object".into(),
                    );
                }
            };
            let address = base
                .checked_add_signed(
                    relocation
                        .addend()
                        .checked_add(4)
                        .ok_or("ordinary relocation addend overflow")?,
                )
                .ok_or("ordinary relocation target overflow")?;
            let mut candidates = original.symbols().filter(|s| {
                s.is_definition()
                    && s.kind() == SymbolKind::Text
                    && s.section_index() == Some(target_section)
                    && s.address() == address
            });
            let callee = candidates
                .next()
                .ok_or("ordinary relocation does not name a closed function entry")?;
            let callee_name = callee.name().map_err(|why| why.to_string())?;
            if candidates.next().is_some() || !expected.contains_key(callee_name) {
                return Err("ordinary relocation target outside exact source closure".into());
            }
            let mut linked_callees = linked.symbols().filter(|s| s.name() == Ok(callee_name));
            let linked_callee = linked_callees
                .next()
                .ok_or("ordinary linked target absent")?;
            if linked_callees.next().is_some() {
                return Err("ambiguous linked ordinary target".into());
            }
            let actual_word: [u8; 4] = actual_bytes
                .get(at..at + 4)
                .ok_or("linked ordinary call displacement outside function")?
                .try_into()
                .map_err(|_| "ordinary displacement width")?;
            let next = target
                .address()
                .checked_add((at + 4) as u64)
                .ok_or("ordinary linked call PC overflow")?;
            if next.checked_add_signed(i64::from(i32::from_le_bytes(actual_word)))
                != Some(linked_callee.address())
            {
                return Err(
                    "linked ordinary call target differs from exact object relocation".into(),
                );
            }
            bytes
                .get_mut(at..at + 4)
                .ok_or("ordinary object relocation outside function")?
                .copy_from_slice(&actual_word);
            actual_calls.push(callee_name.to_owned());
            prior = Some(at);
            object_relocations += 1;
        }
        actual_calls.sort_unstable();
        let mut calls = calls.clone();
        calls.sort_unstable();
        if actual_calls != calls || bytes != actual_bytes {
            return Err("ordinary linked source function bytes or call graph differs".into());
        }
    }
    if object_relocations
        != original
            .sections()
            .filter(|s| s.kind() == SectionKind::Text)
            .map(|s| s.relocations().count())
            .sum::<usize>()
    {
        return Err("ordinary companion contains unclassified text relocation".into());
    }
    Ok(())
}
