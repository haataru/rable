//! Explicit metadata-only diagnostic for the ORIGINAL compiler-owned
//! Slots8 Map runtime object used by the typed Map model route. No external
//! source/object input, no link, no image execution, no model/artifact
//! authority. Measurements describe this pinned producer only.
use crate::buffer_link::{
    HeapMapRuntimeTier, compile_heap_map_runtime_tier, validate_tier_heap_runtime,
};
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationTarget, SectionKind,
    SymbolKind, read::elf::ElfFile64,
};
use std::collections::BTreeMap;

#[test]
#[ignore = "explicit metadata-only audit of original compiler-owned Slots8 Map object; no linking or generated process"]
fn exact_fixed_typed_map_slots8_runtime_metadata_no_launch() {
    // Reuse the exact existing mode selected by the normal typed Map
    // route. Already checks the closed ET_REL imports/exports/profile.
    let bytes = compile_heap_map_runtime_tier(HeapMapRuntimeTier::Slots8).unwrap();
    validate_tier_heap_runtime(&bytes, HeapMapRuntimeTier::Slots8).unwrap();
    let file = ElfFile64::<object_reader::Endianness>::parse(bytes.as_slice()).unwrap();
    assert_eq!(file.kind(), ObjectKind::Relocatable);
    assert_eq!(file.architecture(), Architecture::X86_64);
    assert!(file.is_64() && file.is_little_endian());
    println!(
        "FIXED-TYPED-MAP-SLOTS8 bytes={} kind={:?} arch={:?}",
        bytes.len(),
        file.kind(),
        file.architecture()
    );

    for s in file.symbols() {
        println!(
            "SYM {:?} name={:?} kind={:?} section={:?} value={:#x} size={} global={} weak={} flags={:?}",
            s.index(),
            s.name().unwrap(),
            s.kind(),
            s.section_index(),
            s.address(),
            s.size(),
            s.is_global(),
            s.is_weak(),
            s.flags(),
        );
        // Report the exact nonzero initializer offsets of every defined
        // data symbol. No assumed name, field offset or repr(Rust) layout.
        if s.kind() == SymbolKind::Data && s.is_definition() {
            let sec = file.section_by_index(s.section_index().unwrap()).unwrap();
            if sec.kind() == SectionKind::UninitializedData {
                println!(
                    "INIT name={:?} section={:?} uninitialized-sized={}",
                    s.name().unwrap(),
                    sec.index(),
                    s.size()
                );
            } else {
                let body = sec.data_range(s.address(), s.size()).unwrap().unwrap();
                // Only valid original bounded diagnostic data is printed.
                assert!(body.len() <= 1024 * 1024);
                let nonzero = body
                    .iter()
                    .enumerate()
                    .filter(|&(_, &byte)| byte != 0)
                    .map(|(i, &byte)| (i, byte))
                    .collect::<Vec<_>>();
                println!(
                    "INIT name={:?} section={:?} size={} nonzero={nonzero:?}",
                    s.name().unwrap(),
                    sec.index(),
                    body.len()
                );
            }
        }
    }

    let mut counts = BTreeMap::<String, usize>::new();
    let mut section_counts = BTreeMap::<(String, String), usize>::new();
    for section in file.sections() {
        let section_name = section.name().unwrap();
        println!(
            "SEC {:?} name={section_name:?} kind={:?} value={:#x} size={} align={} flags={:?} file_range={:?}",
            section.index(),
            section.kind(),
            section.address(),
            section.size(),
            section.align(),
            section.flags(),
            section.file_range(),
        );
        // Preserve the exact raw unwind metadata, then list each of its
        // relocation targets and fields below just as for code/data.
        if section_name == ".eh_frame" {
            let unwind = section.data().unwrap();
            assert!(unwind.len() <= 64 * 1024);
            println!("UNWIND size={} raw={unwind:02x?}", unwind.len());
        }
        for (offset, relocation) in section.relocations() {
            let target = match relocation.target() {
                RelocationTarget::Symbol(id) => {
                    let s = file.symbol_by_index(id).unwrap();
                    format!(
                        "symbol:{id:?}:{:?}:kind={:?}:section={:?}:value={:#x}:size={}:flags={:?}",
                        s.name().unwrap(),
                        s.kind(),
                        s.section_index(),
                        s.address(),
                        s.size(),
                        s.flags(),
                    )
                }
                RelocationTarget::Section(id) => {
                    let sec = file.section_by_index(id).unwrap();
                    format!(
                        "section:{id:?}:{:?}:kind={:?}:value={:#x}:size={}:flags={:?}",
                        sec.name().unwrap(),
                        sec.kind(),
                        sec.address(),
                        sec.size(),
                        sec.flags(),
                    )
                }
                other => format!("other:{other:?}"),
            };
            let flags = format!("{:?}", relocation.flags());
            *counts.entry(flags.clone()).or_default() += 1;
            *section_counts
                .entry((section_name.to_owned(), flags.clone()))
                .or_default() += 1;
            // Captured context is original object metadata, not itself
            // an independent instruction-boundary or relocation proof.
            let data = section.data().unwrap();
            let at = usize::try_from(offset).unwrap();
            assert!(at <= data.len());
            let lo = at.saturating_sub(12);
            let hi = at.saturating_add(16).min(data.len());
            let context = &data[lo..hi];
            println!(
                "RELA sec={section_name:?} off={offset:#x} kind={:?} encoding={:?} size={} addend={} implicit={} raw={flags} target={target} context@{lo:#x}={context:02x?}",
                relocation.kind(),
                relocation.encoding(),
                relocation.size(),
                relocation.addend(),
                relocation.has_implicit_addend(),
            );
        }
    }
    println!("FIXED-TYPED-MAP-SLOTS8 relocation counts: {counts:?}");
    println!("FIXED-TYPED-MAP-SLOTS8 relocation counts by section: {section_counts:?}");
}
