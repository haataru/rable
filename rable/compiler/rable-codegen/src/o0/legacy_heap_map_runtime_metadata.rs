//! One closed metadata-only diagnostic for the five original compiler-owned
//! legacy Map runtime tiers and their fixed retained caller images. No
//! external source/object/runtime/path, decoded execution, report authority,
//! or new linkage/publication decision. Measured values are observations of
//! the pinned trusted producer, not runtime relocation correspondence proof.
use super::{wide_map_abi::Proof, wide_map_reloc::WideMapObject, wide_map_validate::Retained};
use crate::{
    buffer_link::{
        HeapMapRuntimeTier as Runtime, compile_heap_map_runtime_tier, validate_tier_heap_runtime,
    },
    heap_map_compare::classify_source,
};
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationTarget, SectionFlags,
    SectionKind, SymbolKind, read::elf::ElfFile64,
};
use rable_mir::heap_map_graph::HeapMapTier;
use std::collections::BTreeMap;

type Elf<'a> = ElfFile64<'a, object_reader::Endianness>;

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

fn parse(bytes: &[u8], kind: ObjectKind) -> Elf<'_> {
    assert!(!bytes.is_empty() && bytes.len() <= MAX_OBJECT);
    let file = Elf::parse(bytes).unwrap();
    assert_eq!(file.kind(), kind);
    assert_eq!(file.architecture(), Architecture::X86_64);
    assert!(file.is_64() && file.is_little_endian());
    assert!(file.sections().count() <= MAX_SECTIONS);
    assert!(file.symbols().count() <= MAX_SYMBOLS);
    file
}

fn observe_catalog(tag: &str, bytes: &[u8], file: &Elf<'_>) {
    println!(
        "{tag} bytes={} kind={:?} sections={} symbols={} entry={:#x}",
        bytes.len(),
        file.kind(),
        file.sections().count(),
        file.symbols().count(),
        file.entry()
    );
    for s in file.symbols() {
        let name = s.name().unwrap();
        println!(
            "{tag} SYM {:?} name={name:?} kind={:?} section={:?} value={:#x} size={} scope={:?} global={} weak={} flags={:?}",
            s.index(),
            s.kind(),
            s.section_index(),
            s.address(),
            s.size(),
            s.scope(),
            s.is_global(),
            s.is_weak(),
            s.flags()
        );
        if s.kind() == SymbolKind::Data && s.is_definition() {
            let sec = file.section_by_index(s.section_index().unwrap()).unwrap();
            let body = sec.data_range(s.address(), s.size()).unwrap();
            if let Some(data) = body {
                assert!(data.len() <= MAX_INITIALIZER_BYTES);
                println!(
                    "{tag} SYM-INIT {name:?} size={} nonzero={:?}",
                    data.len(),
                    nonzero(data)
                );
            } else {
                println!("{tag} SYM-INIT {name:?} unavailable-sized={}", s.size());
            }
        }
    }

    let mut total = 0usize;
    let mut counts = BTreeMap::<String, usize>::new();
    let mut section_counts = BTreeMap::<(String, String), usize>::new();
    for section in file.sections() {
        let name = section.name().unwrap();
        let data = section.data().unwrap();
        println!(
            "{tag} SEC {:?} name={name:?} kind={:?} addr={:#x} size={} file_size={} file_range={:?} align={} flags={:?}",
            section.index(),
            section.kind(),
            section.address(),
            section.size(),
            data.len(),
            section.file_range(),
            section.align(),
            section.flags()
        );
        // Preserve the actual whole allocated nontext initializer inventory,
        // including unrelated statics/padding, not a guessed Rust layout.
        if matches!(section.flags(), SectionFlags::Elf { sh_flags } if sh_flags & u64::from(object_reader::elf::SHF_ALLOC) != 0)
            && section.kind() != SectionKind::Text
        {
            assert!(data.len() <= MAX_INITIALIZER_BYTES);
            println!(
                "{tag} SEC-INIT {name:?} logical_size={} file_size={} nonzero={:?}",
                section.size(),
                data.len(),
                nonzero(data)
            );
        }
        if name == ".eh_frame" {
            assert!(data.len() <= MAX_INITIALIZER_BYTES);
            println!("{tag} UNWIND bytes={} raw={data:02x?}", data.len());
        }
        for (off, r) in section.relocations() {
            total += 1;
            assert!(total <= MAX_RELOCATIONS && off < section.size());
            let target = match r.target() {
                RelocationTarget::Symbol(id) => {
                    let s = file.symbol_by_index(id).unwrap();
                    format!(
                        "symbol:{id:?}:{:?}:kind={:?}:section={:?}:value={:#x}:size={}:scope={:?}:flags={:?}",
                        s.name().unwrap(),
                        s.kind(),
                        s.section_index(),
                        s.address(),
                        s.size(),
                        s.scope(),
                        s.flags()
                    )
                }
                RelocationTarget::Section(id) => {
                    let s = file.section_by_index(id).unwrap();
                    format!(
                        "section:{id:?}:{:?}:kind={:?}:value={:#x}:size={}:align={}:flags={:?}",
                        s.name().unwrap(),
                        s.kind(),
                        s.address(),
                        s.size(),
                        s.align(),
                        s.flags()
                    )
                }
                other => format!("other:{other:?}"),
            };
            let flags = format!("{:?}", r.flags());
            *counts.entry(flags.clone()).or_default() += 1;
            *section_counts
                .entry((name.to_owned(), flags.clone()))
                .or_default() += 1;
            let at = usize::try_from(off).unwrap();
            let width = usize::from(r.size()).div_ceil(8);
            let field = at.checked_add(width).and_then(|end| data.get(at..end));
            let lo = at.saturating_sub(12);
            let hi = at.saturating_add(16).min(data.len());
            println!(
                "{tag} RELA sec={name:?} off={off:#x} kind={:?} encoding={:?} size={} addend={} implicit={} raw={flags} target={target} field={field:02x?} context@{lo:#x}={:02x?}",
                r.kind(),
                r.encoding(),
                r.size(),
                r.addend(),
                r.has_implicit_addend(),
                data.get(lo..hi).unwrap_or_default()
            );
        }
    }
    assert_eq!(counts.values().sum::<usize>(), total);
    assert_eq!(section_counts.values().sum::<usize>(), total);
    println!("{tag} relocation counts={counts:?} total={total}");
    println!("{tag} relocation counts by section={section_counts:?}");
}

fn word(bytes: &[u8], at: usize, n: usize) -> u64 {
    let mut value = [0; 8];
    value[..n].copy_from_slice(&bytes[at..at.checked_add(n).unwrap()]);
    u64::from_le_bytes(value)
}

fn observe_program_headers(tag: &str, image: &[u8]) {
    // Already parsed as static little-endian ELF64. Print raw program header
    // ranges/flags, including the non-load stack hint; this is metadata,
    // not independent loader validation.
    let start = usize::try_from(word(image, 32, 8)).unwrap();
    let stride = usize::try_from(word(image, 54, 2)).unwrap();
    let count = usize::try_from(word(image, 56, 2)).unwrap();
    assert_eq!(stride, 56);
    assert!((1..=16).contains(&count));
    println!("{tag} PROGRAM-HEADERS count={count} stride={stride} offset={start:#x}");
    for i in 0..count {
        let at = start.checked_add(i.checked_mul(stride).unwrap()).unwrap();
        let p = &image[at..at.checked_add(stride).unwrap()];
        println!(
            "{tag} PHDR {i} type={:#x} flags={:#x} offset={:#x} vaddr={:#x} paddr={:#x} file_size={} mem_size={} align={}",
            word(p, 0, 4),
            word(p, 4, 4),
            word(p, 8, 8),
            word(p, 16, 8),
            word(p, 24, 8),
            word(p, 32, 8),
            word(p, 40, 8),
            word(p, 48, 8)
        );
    }
}

fn observe_linked_runtime_fields(tag: &str, original: &Elf<'_>, linked: &Elf<'_>) {
    let mut observed = 0usize;
    let raw_text_relocations = original
        .sections()
        .filter(|s| s.kind() == SectionKind::Text)
        .map(|s| s.relocations().count())
        .sum::<usize>();
    for owner in original
        .symbols()
        .filter(|s| s.is_definition() && s.kind() == SymbolKind::Text && s.size() != 0)
    {
        let name = owner.name().unwrap();
        let source = original
            .section_by_index(owner.section_index().unwrap())
            .unwrap();
        let mut matches = linked.symbols().filter(|s| s.name() == Ok(name));
        let target = matches.next();
        let Some(target) = target else {
            println!("{tag} LINKED-FUNC {name:?} absent");
            continue;
        };
        if matches.next().is_some() {
            println!("{tag} LINKED-FUNC {name:?} nonunique");
            continue;
        }
        let section = linked
            .section_by_index(target.section_index().unwrap())
            .unwrap();
        let body = section
            .data_range(target.address(), target.size())
            .unwrap()
            .unwrap();
        println!(
            "{tag} LINKED-FUNC {name:?} original_section={:?} original_addr={:#x} original_size={} linked_section={:?} linked_addr={:#x} linked_size={}",
            source.name().unwrap(),
            owner.address(),
            owner.size(),
            section.name().unwrap(),
            target.address(),
            target.size()
        );
        let owner_end = owner.address().checked_add(owner.size()).unwrap();
        for (off, r) in source.relocations() {
            if off < owner.address() || off >= owner_end {
                continue;
            }
            observed += 1;
            assert!(observed <= MAX_RELOCATIONS);
            let rel = usize::try_from(off - owner.address()).unwrap();
            let width = usize::from(r.size()).div_ceil(8);
            let field = rel.checked_add(width).and_then(|end| body.get(rel..end));
            let lo = rel.saturating_sub(12);
            let hi = rel.saturating_add(16).min(body.len());
            // Log actual immutable readback, not a declared relocation,
            // effective address or independent instruction proof.
            println!(
                "{tag} LINKED-FIELD {name:?} source_off={off:#x} rel={rel:#x} address={:#x} flags={:?} field={field:02x?} context@{lo:#x}={:02x?}",
                target
                    .address()
                    .checked_add(u64::try_from(rel).unwrap())
                    .unwrap(),
                r.flags(),
                body.get(lo..hi).unwrap_or_default()
            );
        }
    }
    println!(
        "{tag} LINKED-RUNTIME-FIELDS observed={observed} original_text_relocations={raw_text_relocations}"
    );
}

#[test]
#[ignore = "explicit metadata-only compiler-owned original five-tier Map runtimes and fixed retained caller linkage; no generated process"]
fn exact_fixed_legacy_map_five_tier_runtime_metadata_no_launch() {
    // Fixed original sources only, as used in the original classified map
    // tests. Each closes the same selected tier before its object is built.
    let fixtures = [
        (
            Runtime::Slots8,
            HeapMapTier::Slots8,
            "SLOTS8",
            include_str!("../../tests/fixtures/public_heap_map_collision.rb"),
        ),
        (
            Runtime::Slots16,
            HeapMapTier::Slots16,
            "SLOTS16",
            include_str!("../../tests/fixtures/public_heap_map_16.rb"),
        ),
        (
            Runtime::Slots64,
            HeapMapTier::Slots64,
            "SLOTS64",
            include_str!("../../tests/fixtures/public_heap_map_64.rb"),
        ),
        (
            Runtime::Slots256,
            HeapMapTier::Slots256,
            "SLOTS256",
            include_str!("../../tests/fixtures/public_heap_map_256.rb"),
        ),
        (
            Runtime::Slots4096,
            HeapMapTier::Slots4096,
            "SLOTS4096",
            include_str!("../../tests/fixtures/public_heap_map_4096.rb"),
        ),
    ];
    for (runtime_tier, tier, tag, source) in fixtures {
        let runtime = compile_heap_map_runtime_tier(runtime_tier).unwrap();
        validate_tier_heap_runtime(&runtime, runtime_tier).unwrap();
        let original = parse(&runtime, ObjectKind::Relocatable);
        observe_catalog(&format!("{tag}-RUNTIME"), &runtime, &original);

        // Only fixed compiler-owned support object linkage. No call to
        // compare_retained, observe(), or any generated ELF machine runner.
        let classified = classify_source(source).unwrap();
        let proof = classified.into_legacy().unwrap();
        assert_eq!(proof.graph().source(), source);
        assert_eq!(proof.graph().tier(), tier);
        let candidate = WideMapObject::build(Proof::Legacy(&proof)).unwrap();
        assert_eq!(candidate.runtime().tier, runtime_tier);
        candidate.validate_fixed_runtime(&runtime).unwrap();
        let caller = parse(candidate.object(), ObjectKind::Relocatable);
        observe_catalog(&format!("{tag}-CALLER"), candidate.object(), &caller);
        let retained = Retained::link(&candidate, &runtime).unwrap();
        retained.check().unwrap();
        candidate.bind_linked_image(&retained.bytes).unwrap();
        let linked = parse(&retained.bytes, ObjectKind::Executable);
        assert!(linked.dynamic_symbols().next().is_none());
        let linked_tag = format!("{tag}-LINKED");
        observe_catalog(&linked_tag, &retained.bytes, &linked);
        observe_program_headers(&linked_tag, &retained.bytes);
        observe_linked_runtime_fields(&linked_tag, &original, &linked);
        retained.check().unwrap();
        candidate.bind_linked_image(&retained.bytes).unwrap();
        retained.finish().unwrap();
    }
}
