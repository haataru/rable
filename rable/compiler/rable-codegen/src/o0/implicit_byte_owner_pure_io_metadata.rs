use super::*;
use crate::o0::fixed_runtime_image::validate_unwind_and_inventory;

// Exact original compiler-owned byte IO support only. No caller/linked
// output or generated execution. Inventory derives from the actual ET_REL.
#[test]
fn actual_original_byte_bufferless_io_compiler_runtime_metadata_no_link() {
    let bytes = crate::io_link::compile_runtime().unwrap();
    let names = crate::io_link::IO_FUNCTIONS.map(|(name, _)| name).into();
    crate::buffer_link::validate_object(&bytes, &BTreeSet::new(), &names).unwrap();
    let file = Elf::parse(bytes.as_slice()).unwrap();
    assert_eq!(file.kind(), ObjectKind::Relocatable);
    assert_eq!(file.architecture(), Architecture::X86_64);
    assert!(file.is_64() && file.is_little_endian());
    assert!(file.dynamic_symbols().next().is_none());
    let mut funcs = BTreeSet::new();
    let mut text = vec![];
    for section in file.sections().filter(|s| s.size() != 0) {
        let name = section.name().unwrap();
        println!(
            "IO_ORIGINAL_SECTION {name} bytes={} alignment={} flags={:?} relocs={}",
            section.size(),
            section.align(),
            section.flags(),
            section.relocations().count()
        );
        let SectionFlags::Elf { sh_flags } = section.flags() else {
            panic!("non-ELF flags")
        };
        if sh_flags & 2 == 0 {
            continue;
        }
        assert_eq!(sh_flags & 1, 0, "pure IO has no writable allocated section");
        if section.kind() != SectionKind::Text {
            assert_eq!(name, ".eh_frame");
            continue;
        }
        let name = name.strip_prefix(".text.").unwrap();
        assert!(names.contains(name));
        assert!(funcs.insert(name));
        let mut definitions = file.symbols().filter(|s| {
            s.is_definition()
                && s.kind() == SymbolKind::Text
                && s.section_index() == Some(section.index())
        });
        let body = definitions.next().unwrap();
        assert!(definitions.next().is_none());
        assert_eq!(body.name(), Ok(name));
        assert_eq!(body.address(), 0);
        assert!(body.is_global() && !body.is_weak());
        assert_eq!(section.address(), 0);
        assert_eq!(sh_flags, 6);
        assert_eq!(section.size(), body.size());
        assert_eq!(section.data().unwrap().len() as u64, body.size());
        assert_eq!(section.relocations().count(), 0);
        text.push(section.index());
        println!(
            "IO_ORIGINAL_FUNCTION {name} bytes={} alignment={}",
            body.size(),
            section.align()
        );
    }
    assert_eq!(funcs, names);
    assert_eq!(
        file.symbols()
            .filter(|s| s.is_definition() && s.kind() == SymbolKind::Data)
            .count(),
        0
    );
    validate_unwind_and_inventory(&file, &text, &[]).unwrap();
    let unwind = file.section_by_name(".eh_frame").unwrap();
    println!(
        "IO_ORIGINAL_METADATA bytes={} sections={} symbols={} functions={} unw_bytes={} unw_relocs={} text_relocs=0 state=0",
        bytes.len(),
        file.sections().count(),
        file.symbols().count(),
        funcs.len(),
        unwind.size(),
        unwind.relocations().count()
    );
}
