//! Metadata-only audit of the actual compiler-owned Text conversion/move/
//! UTF-8 support object. No File, bulk append or external object input.
//! No linking, generated execution, publication or runtime binder claim.
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationTarget, SectionFlags,
    SectionKind, SymbolKind, read::elf::ElfFile64,
};
use std::collections::{BTreeMap, BTreeSet};

const MAX_OBJECT: usize = 16 * 1024 * 1024;
const MAX_SECTIONS: usize = 1024;
const MAX_SYMBOLS: usize = 4096;
const MAX_RELOCATIONS: usize = 8192;
const MAX_INITIALIZER_BYTES: usize = 64 * 1024;

fn nonzero(data: &[u8]) -> Vec<(usize, u8)> {
    data.iter()
        .copied()
        .enumerate()
        .filter(|(_, b)| *b != 0)
        .collect()
}
fn alloc(flags: SectionFlags) -> bool {
    matches!(flags,SectionFlags::Elf{sh_flags} if sh_flags & u64::from(object_reader::elf::SHF_ALLOC)!=0)
}

/// In-process readback from exactly one retained compiler-produced ET_REL.
/// This is an observed metadata inventory, not a relocation verifier.
pub(super) fn observe_catalog(bytes: &[u8], exports: &BTreeSet<&str>, label: &str) {
    assert!(!bytes.is_empty() && bytes.len() <= MAX_OBJECT);
    let file = ElfFile64::<object_reader::Endianness>::parse(bytes).unwrap();
    assert_eq!(file.kind(), ObjectKind::Relocatable);
    assert_eq!(file.architecture(), Architecture::X86_64);
    assert!(file.is_64() && file.is_little_endian() && file.dynamic_symbols().next().is_none());
    assert!(file.sections().count() <= MAX_SECTIONS && file.symbols().count() <= MAX_SYMBOLS);
    // Revalidate the exact mode catalog independently of the compile helper.
    crate::buffer_link::validate_object(bytes, &BTreeSet::new(), exports).unwrap();
    println!(
        "{label} bytes={} sections={} symbols={}",
        bytes.len(),
        file.sections().count(),
        file.symbols().count()
    );

    let mut globals = BTreeSet::new();
    for s in file.symbols() {
        let name = s.name().unwrap();
        println!(
            "SYM {:?} name={name:?} kind={:?} section={:?} value={:#x} size={} global={} weak={} flags={:?}",
            s.index(),
            s.kind(),
            s.section_index(),
            s.address(),
            s.size(),
            s.is_global(),
            s.is_weak(),
            s.flags()
        );
        if s.is_global() && s.is_definition() {
            assert!(s.kind() == SymbolKind::Text && globals.insert(name));
        }
        if s.kind() == SymbolKind::Data && s.is_definition() {
            let sec = file.section_by_index(s.section_index().unwrap()).unwrap();
            let body = sec.data_range(s.address(), s.size()).ok().flatten();
            if let Some(data) = body {
                assert!(data.len() <= MAX_INITIALIZER_BYTES);
                println!(
                    "SYM-INIT {name:?} size={} nonzero={:?}",
                    data.len(),
                    nonzero(data)
                );
            } else {
                // Metadata observation only; do not infer a Rust layout.
                println!("SYM-INIT {name:?} unavailable-sized={}", s.size());
            }
        }
    }
    assert_eq!(&globals, exports);

    let mut relocations = 0usize;
    let mut counts = BTreeMap::<String, usize>::new();
    for section in file.sections() {
        let name = section.name().unwrap();
        let data = section.data().unwrap();
        println!(
            "SEC {:?} name={name:?} kind={:?} value={:#x} size={} file_size={} align={} flags={:?}",
            section.index(),
            section.kind(),
            section.address(),
            section.size(),
            data.len(),
            section.align(),
            section.flags()
        );
        // Record whole allocated nontext sections, not only named data
        // symbols: padding, local statics, rodata, zero tails and unnamed
        // payloads matter for a later independent binding proof.
        if alloc(section.flags()) && section.kind() != SectionKind::Text {
            assert!(data.len() <= MAX_INITIALIZER_BYTES);
            println!(
                "SEC-INIT {name:?} logical_size={} file_size={} nonzero={:?}",
                section.size(),
                data.len(),
                nonzero(data)
            );
        }
        for (offset, r) in section.relocations() {
            relocations += 1;
            assert!(relocations <= MAX_RELOCATIONS && offset < section.size());
            let target = match r.target() {
                RelocationTarget::Symbol(id) => {
                    let target = file.symbol_by_index(id).unwrap();
                    format!(
                        "symbol:{id:?}:{:?}:section={:?}:value={:#x}:size={}:kind={:?}:global={}",
                        target.name().unwrap(),
                        target.section_index(),
                        target.address(),
                        target.size(),
                        target.kind(),
                        target.is_global()
                    )
                }
                RelocationTarget::Section(id) => {
                    let target = file.section_by_index(id).unwrap();
                    format!(
                        "section:{id:?}:{:?}:value={:#x}:size={}:kind={:?}:align={}",
                        target.name().unwrap(),
                        target.address(),
                        target.size(),
                        target.kind(),
                        target.align()
                    )
                }
                other => format!("other:{other:?}"),
            };
            let flags = format!("{:?}", r.flags());
            *counts.entry(flags.clone()).or_default() += 1;
            let at = usize::try_from(offset).unwrap();
            let lo = at.saturating_sub(8);
            let hi = at.saturating_add(12).min(data.len());
            let context = data.get(lo..hi).unwrap_or_default();
            let width = usize::from(r.size()).div_ceil(8);
            let field = at.checked_add(width).and_then(|end| data.get(at..end));
            // Do not turn observed raw relocation kinds into admission. Field
            // bytes and surrounding context support later exact classification.
            println!(
                "RELA sec={name:?} off={offset:#x} kind={:?} encoding={:?} size={} addend={} implicit={} raw={flags} target={target} field={field:02x?} context@{lo:#x}={context:02x?}",
                r.kind(),
                r.encoding(),
                r.size(),
                r.addend(),
                r.has_implicit_addend()
            );
        }
    }
    assert_eq!(counts.values().sum::<usize>(), relocations);
    println!("{label} relocation counts={counts:?} total={relocations}");
}

#[test]
#[ignore = "explicit metadata-only compilation/audit of the original Text-only runtime; no linking or generated process"]
fn exact_fixed_typed_text_runtime_metadata_no_launch() {
    // Same exact fixed support route as the accepted Text-only caller
    // fixtures and the normal report candidate. This is native compiler
    // metadata, not a proved alias of File mode100: file=false, path-valid=false,
    // UTF-8=true, bulk=false, stream=false. Compile exactly ONCE; no link.
    let bytes = crate::buffer_link::compile_buffer_runtime(true, false).unwrap();
    let mut exports: BTreeSet<_> = crate::buffer_link::FUNCTIONS.map(|(name, _)| name).into();
    exports.insert(crate::buffer_link::UTF8_FUNCTION.0);
    observe_catalog(&bytes, &exports, "FIXED-TEXT-RUNTIME");
}
