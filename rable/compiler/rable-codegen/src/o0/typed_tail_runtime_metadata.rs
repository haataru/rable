//! Opt-in metadata diagnostic for the ORIGINAL fixed typed-tail buffer runtime object.
//! No external object input, linked executable, generated execution, or
//! report authority. Reuse exactly the compiler-owned normal runtime mode.
use object_reader::{
    Object, ObjectSection, ObjectSymbol, RelocationTarget, SymbolKind, read::elf::ElfFile64,
};
use std::collections::BTreeMap;

#[test]
#[ignore = "explicit metadata-only compilation and audit of the fixed typed-tail runtime object; no linked output or generated process"]
fn exact_fixed_typed_tail_runtime_metadata_no_launch() {
    // The existing private tool compiles one runtime object from the
    // embedded source using the current pinned compiler; it already
    // validates closed ET_REL imports and exports. All metadata below
    // is read from THESE SAME retained bytes, never a path replacement.
    let bytes = crate::typed_mutation_fixture::compile_mutation_runtime(
        rable_logic::TypedMutationProfile::Mixed,
    )
    .unwrap();
    let file = ElfFile64::<object_reader::Endianness>::parse(&*bytes).unwrap();
    println!(
        "FIXED-TYPED-TAIL-RUNTIME bytes={} kind={:?} arch={:?}",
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
        // Retain exact nonzero initializer offsets of data symbols; no
        // assumption about repr(Rust) field order or a mangled name.
        if s.kind() == SymbolKind::Data && s.is_definition() {
            let sec = file.section_by_index(s.section_index().unwrap()).unwrap();
            let body = sec.data_range(s.address(), s.size()).ok().flatten();
            if let Some(body) = body {
                assert!(body.len() <= 16 * 1024);
                let nonzero = body
                    .iter()
                    .enumerate()
                    .filter(|&(_, &byte)| byte != 0)
                    .map(|(i, &byte)| (i, byte))
                    .collect::<Vec<_>>();
                println!(
                    "INIT name={:?} size={} nonzero={nonzero:?}",
                    s.name().unwrap(),
                    body.len()
                );
            } else {
                println!(
                    "INIT name={:?} uninitialized-sized={}",
                    s.name().unwrap(),
                    s.size()
                );
            }
        }
    }

    let mut counts = BTreeMap::<String, usize>::new();
    for section in file.sections() {
        let section_name = section.name().unwrap();
        println!(
            "SEC {:?} name={section_name:?} kind={:?} value={:#x} size={} align={} flags={:?}",
            section.index(),
            section.kind(),
            section.address(),
            section.size(),
            section.align(),
            section.flags(),
        );
        for (offset, r) in section.relocations() {
            let target = match r.target() {
                RelocationTarget::Symbol(id) => {
                    let s = file.symbol_by_index(id).unwrap();
                    format!(
                        "symbol:{id:?}:{:?}:section={:?}:value={:#x}:size={}",
                        s.name().unwrap(),
                        s.section_index(),
                        s.address(),
                        s.size()
                    )
                }
                RelocationTarget::Section(id) => {
                    let s = file.section_by_index(id).unwrap();
                    format!(
                        "section:{id:?}:{:?}:value={:#x}:size={}",
                        s.name().unwrap(),
                        s.address(),
                        s.size()
                    )
                }
                other => format!("other:{other:?}"),
            };
            let flags = format!("{:?}", r.flags());
            *counts.entry(flags.clone()).or_default() += 1;
            // Exact encoded context is metadata for a future independent
            // decoder; it is not itself an instruction-boundary proof.
            let data = section.data().unwrap();
            let at = usize::try_from(offset).unwrap();
            let lo = at.saturating_sub(8);
            let hi = at.saturating_add(12).min(data.len());
            let context = data.get(lo..hi).unwrap_or_default();
            println!(
                "RELA sec={section_name:?} off={offset:#x} kind={:?} encoding={:?} size={} addend={} implicit={} raw={flags} target={target} context@{lo:#x}={context:02x?}",
                r.kind(),
                r.encoding(),
                r.size(),
                r.addend(),
                r.has_implicit_addend(),
            );
        }
    }
    println!("FIXED-TYPED-TAIL-RUNTIME relocation counts: {counts:?}");
}
