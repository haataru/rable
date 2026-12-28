//! Private deterministic ET_REL envelope for the original own O0
//! file-prefix caller. Object serialization only (no Cranelift lowering).
//! Preserve exact original source proof and complete observed call catalog.
use super::file_prefix_emit::{PrefixEmission, emit_prefix};
use cranelift_object::object::{
    Architecture, BinaryFormat, Endianness, Object, ObjectSection, ObjectSymbol, RelocationFlags,
    RelocationTarget, SectionKind, SymbolFlags, SymbolKind, SymbolScope,
    read::elf::ElfFile64,
    write::{Object as Writer, Relocation, Symbol, SymbolSection},
};
use rable_logic::file_prefix_composite::VerifiedFilePrefixComposite;
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
const ENTRY: &str = "rable_main";
fn err(why: &str) -> String {
    format!("private own O0 file prefix relocation: {why}")
}
#[derive(Debug)]
pub(crate) struct CallerPart<'p> {
    emission: PrefixEmission<'p>,
    object: Vec<u8>,
}
impl<'p> CallerPart<'p> {
    pub(crate) fn proof(&self) -> &'p VerifiedFilePrefixComposite {
        self.emission.proof
    }
    pub(crate) fn selected(&self) -> usize {
        self.emission.selected
    }
    pub(crate) fn object(&self) -> &[u8] {
        &self.object
    }
    pub(crate) fn imports(&self) -> &BTreeSet<&'static str> {
        &self.emission.imports
    }
    pub(crate) fn recheck(&self) -> R<()> {
        let original = emit_prefix(self.proof())?;
        if original.bytes != self.emission.bytes
            || original.calls != self.emission.calls
            || original.blocks != self.emission.blocks
            || original.layout != self.emission.layout
            || original.imports != self.emission.imports
            || original.selected != self.emission.selected
        {
            return Err(err("retained original caller projection differs"));
        }
        if serialize(&original)? != self.object {
            return Err(err("retained own caller object differs"));
        }
        verify_object(&self.object, &original)
    }
}
fn serialize(e: &PrefixEmission<'_>) -> R<Vec<u8>> {
    if e.bytes.is_empty()
        || e.bytes.len() > 1024 * 1024
        || e.calls.len() > 4096
        || e.imports.contains(ENTRY)
    {
        return Err(err("caller object extent/imports outside exact scope"));
    }
    let mut object = Writer::new(BinaryFormat::Elf, Architecture::X86_64, Endianness::Little);
    let text = object.add_section(vec![], b".text".to_vec(), SectionKind::Text);
    object.append_section_data(text, &e.bytes, 16);
    object.add_symbol(Symbol {
        name: ENTRY.as_bytes().to_vec(),
        value: 0,
        size: e.bytes.len() as u64,
        kind: SymbolKind::Text,
        scope: SymbolScope::Dynamic,
        weak: false,
        section: SymbolSection::Section(text),
        flags: SymbolFlags::None,
    });
    let imports = e
        .imports
        .iter()
        .map(|&name| {
            (
                name,
                object.add_symbol(Symbol {
                    name: name.as_bytes().to_vec(),
                    value: 0,
                    size: 0,
                    kind: SymbolKind::Text,
                    scope: SymbolScope::Dynamic,
                    weak: false,
                    section: SymbolSection::Undefined,
                    flags: SymbolFlags::None,
                }),
            )
        })
        .collect::<BTreeMap<_, _>>();
    let mut seen = BTreeSet::new();
    for call in &e.calls {
        if call.next != call.opcode + 5
            || e.bytes.get(call.opcode..call.next) != Some(&[0xe8, 0, 0, 0, 0])
            || !seen.insert(call.opcode)
        {
            return Err(err("exact E8 displacement absent or duplicate"));
        }
        let name = call.runtime.signature().0;
        let symbol = *imports
            .get(name)
            .ok_or_else(|| err("source relocation symbol absent"))?;
        object
            .add_relocation(
                text,
                Relocation {
                    offset: (call.opcode + 1) as u64,
                    symbol,
                    addend: -4,
                    flags: RelocationFlags::Elf { r_type: 2 },
                },
            )
            .map_err(|why| why.to_string())?;
    }
    object.add_section(vec![], b".note.GNU-stack".to_vec(), SectionKind::Other);
    object.write().map_err(|why| why.to_string())
}
fn verify_object(bytes: &[u8], e: &PrefixEmission<'_>) -> R<()> {
    crate::buffer_link::validate_object(bytes, &e.imports, &[ENTRY].into())?;
    let file = ElfFile64::<cranelift_object::object::Endianness>::parse(bytes)
        .map_err(|why| why.to_string())?;
    let text = file
        .section_by_name(".text")
        .ok_or_else(|| err("actual object .text absent"))?;
    if text.data().map_err(|why| why.to_string())? != e.bytes {
        return Err(err("actual object changed the caller bytes"));
    }
    let entry = file
        .symbols()
        .filter(|s| s.name() == Ok(ENTRY))
        .collect::<Vec<_>>();
    if entry.len() != 1
        || entry[0].address() != 0
        || entry[0].size() != e.bytes.len() as u64
        || entry[0].section_index() != Some(text.index())
    {
        return Err(err("actual caller definition extent differs"));
    }
    let mut actual = BTreeMap::new();
    for section in file.sections() {
        for (offset, rel) in section.relocations() {
            let RelocationTarget::Symbol(id) = rel.target() else {
                return Err(err("non-symbol call relocation"));
            };
            let symbol = file.symbol_by_index(id).map_err(|why| why.to_string())?;
            if section.index() != text.index()
                || rel.flags() != (RelocationFlags::Elf { r_type: 2 })
                || rel.addend() != -4
                || rel.has_implicit_addend()
                || !symbol.is_undefined()
                || actual
                    .insert(offset, symbol.name().map_err(|why| why.to_string())?)
                    .is_some()
            {
                return Err(err("actual call relocation kind/addend/target differs"));
            }
        }
    }
    let expected = e
        .calls
        .iter()
        .map(|c| ((c.opcode + 1) as u64, c.runtime.signature().0))
        .collect::<BTreeMap<_, _>>();
    if actual != expected {
        return Err(err("actual object relocation catalog differs"));
    }
    Ok(())
}
pub(crate) fn caller_part(proof: &VerifiedFilePrefixComposite) -> R<CallerPart<'_>> {
    let emission = emit_prefix(proof)?;
    let object = serialize(&emission)?;
    verify_object(&object, &emission)?;
    Ok(CallerPart { emission, object })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::file_prefix_composite::verify_file_prefix_composite;
    use rable_mir::file_prefix_composite::check_file_prefix_composite_source;
    #[test]
    fn exact_original_caller_object_no_fallback() {
        let a = include_str!(
            "../../../rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt"
        );
        let b = include_str!(
            "../../../rable-mir/tests/fixtures/file-prefix/composite-entry-draft.rb.txt"
        );
        let original =
            check_file_prefix_composite_source(&rable_syntax::parse(&format!("{a}\n{b}")).unwrap())
                .unwrap();
        let proof = verify_file_prefix_composite(&original).unwrap();
        let part = caller_part(&proof).unwrap();
        assert!(std::ptr::eq(part.proof(), &proof));
        assert_eq!(
            part.selected(),
            proof.private_abi().unwrap().wrapper_index()
        );
        assert!(part.imports().contains("rable_entry_scalar"));
        assert!(part.object().starts_with(b"\x7fELF"));
        part.recheck().unwrap();
        let mut bad = part.object.clone();
        bad[16] = 2;
        assert!(verify_object(&bad, &part.emission).is_err());
    }
}
