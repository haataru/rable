//! Explicit metadata-only diagnostic for the ORIGINAL non-file bulk+UTF8
//! runtime object and its actual linked private Append fixture. No external
//! source/object input, model admission or generated image execution. These
//! are measurements, not an independent relocation/data correspondence proof.
use super::{
    fixed_runtime_image::{loads, mapped},
    typed_resource_abi::{TypedProfile, TypedResourceAbi},
    typed_text_loan_reloc::Candidate,
    typed_text_runtime_metadata::observe_catalog,
    typed_vector_retained::Retained,
};
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionFlags, SectionKind,
    SymbolKind, read::elf::ElfFile64,
};
use rable_logic::{
    prepare_composed_text_append_layout, prepare_composed_text_graph, verify_sequence_module,
};
use rable_mir::owned_sequence as ir;
use std::collections::BTreeSet;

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

fn observe_linked(runtime: &[u8], image: &[u8], exports: &BTreeSet<&str>) {
    assert!(!image.is_empty() && image.len() <= MAX_OBJECT);
    let linked = ElfFile64::<object_reader::Endianness>::parse(image).unwrap();
    let original = ElfFile64::<object_reader::Endianness>::parse(runtime).unwrap();
    assert_eq!(linked.kind(), ObjectKind::Executable);
    assert_eq!(linked.architecture(), Architecture::X86_64);
    assert!(linked.is_64() && linked.is_little_endian());
    assert!(linked.dynamic_symbols().next().is_none());
    assert!(linked.sections().count() <= MAX_SECTIONS && linked.symbols().count() <= MAX_SYMBOLS);
    println!(
        "LINKED-APPEND-RUNTIME bytes={} sections={} symbols={} entry={:#x}",
        image.len(),
        linked.sections().count(),
        linked.symbols().count(),
        linked.entry()
    );
    let loads = loads(image).unwrap();
    for load in &loads {
        println!("LINKED-LOAD {load:?}");
    }
    for sec in linked.sections() {
        let name = sec.name().unwrap();
        let data = sec.data().unwrap();
        println!(
            "LINKED-SEC {:?} name={name:?} kind={:?} address={:#x} size={} file_size={} file_range={:?} align={} flags={:?}",
            sec.index(),
            sec.kind(),
            sec.address(),
            sec.size(),
            data.len(),
            sec.file_range(),
            sec.align(),
            sec.flags()
        );
        if matches!(sec.flags(), SectionFlags::Elf { sh_flags } if sh_flags & u64::from(object_reader::elf::SHF_ALLOC) != 0)
            && sec.kind() != SectionKind::Text
        {
            assert!(data.len() <= MAX_INITIALIZER_BYTES);
            println!(
                "LINKED-SEC-INIT {name:?} logical_size={} file_size={} nonzero={:?}",
                sec.size(),
                data.len(),
                nonzero(data)
            );
        }
    }
    for sym in linked.symbols() {
        println!(
            "LINKED-SYM {:?} name={:?} kind={:?} section={:?} value={:#x} size={} global={} weak={} flags={:?}",
            sym.index(),
            sym.name().unwrap(),
            sym.kind(),
            sym.section_index(),
            sym.address(),
            sym.size(),
            sym.is_global(),
            sym.is_weak(),
            sym.flags()
        );
        if sym.is_definition() && sym.kind() == SymbolKind::Data {
            let sec = linked
                .section_by_index(sym.section_index().unwrap())
                .unwrap();
            let body = sec.data_range(sym.address(), sym.size()).ok().flatten();
            if let Some(data) = body {
                assert!(data.len() <= MAX_INITIALIZER_BYTES);
                println!(
                    "LINKED-SYM-INIT {:?} size={} nonzero={:?}",
                    sym.name().unwrap(),
                    data.len(),
                    nonzero(data)
                );
            } else {
                println!(
                    "LINKED-SYM-INIT {:?} unavailable-sized={}",
                    sym.name().unwrap(),
                    sym.size()
                );
            }
        }
    }
    // Read each original exported function from the actual loader's RX
    // extent as well as its linked section, identify the corresponding
    // original text subsection, and record its actual relocated fields.
    // No relocation kind, value or anchor is assumed correct here.
    let mut count = 0usize;
    for name in exports {
        let mut origins = original.symbols().filter(|s| s.name() == Ok(*name));
        let origin = origins.next().unwrap();
        assert!(origins.next().is_none());
        let original_sec = original
            .section_by_index(origin.section_index().unwrap())
            .unwrap();
        let mut targets = linked.symbols().filter(|s| s.name() == Ok(*name));
        let target = targets.next().unwrap();
        assert!(targets.next().is_none());
        let linked_sec = linked
            .section_by_index(target.section_index().unwrap())
            .unwrap();
        let linked_body = linked_sec
            .data_range(target.address(), target.size())
            .unwrap()
            .unwrap();
        assert_eq!(
            mapped(image, &loads, target.address(), target.size(), 5).unwrap(),
            linked_body
        );
        println!(
            "LINKED-FUNC {name:?} original_section={:?} original_value={:#x} original_size={} linked_address={:#x} linked_size={}",
            original_sec.name().unwrap(),
            origin.address(),
            origin.size(),
            target.address(),
            target.size()
        );
        let original_end = origin.address().checked_add(origin.size()).unwrap();
        for (off, r) in original_sec.relocations() {
            if off < origin.address() || off >= original_end {
                continue;
            }
            count += 1;
            assert!(count <= MAX_RELOCATIONS);
            let relative = usize::try_from(off - origin.address()).unwrap();
            let width = usize::from(r.size()).div_ceil(8);
            let field = relative
                .checked_add(width)
                .and_then(|end| linked_body.get(relative..end));
            let lo = relative.saturating_sub(8);
            let hi = relative.saturating_add(12).min(linked_body.len());
            println!(
                "LINKED-FIELD {name:?} source_off={off:#x} relative={relative:#x} address={:#x} flags={:?} field={field:02x?} context@{lo:#x}={:02x?}",
                target.address().checked_add(relative as u64).unwrap(),
                r.flags(),
                linked_body.get(lo..hi).unwrap_or_default()
            );
        }
    }
    println!("LINKED-APPEND-RUNTIME exported relocation fields observed={count}");
}

#[test]
#[ignore = "explicit metadata-only compilation and private fixed Append linkage/readback; no generated process"]
fn exact_fixed_typed_append_runtime_metadata_no_launch() {
    // Exactly one compile of the trusted non-file bulk+UTF8 configuration.
    // This is NOT a Text-only or File runtime alias.
    let runtime = crate::buffer_link::compile_buffer_runtime(true, true).unwrap();
    let mut exports: BTreeSet<_> = crate::buffer_link::FUNCTIONS.map(|(name, _)| name).into();
    exports.insert(crate::buffer_link::UTF8_FUNCTION.0);
    exports.insert("rable_buffer_reserve_additional");
    exports.insert(crate::buffer_link::APPEND_FUNCTION.0);
    observe_catalog(&runtime, &exports, "FIXED-APPEND-RUNTIME");

    // Same exact fixed original caller used by the prior private gate, using
    // the same retained runtime object. No generated process or model run.
    let (source, _) = crate::typed_sequence_kernel::own_append_sources()[0];
    let ir = ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
    let verified = verify_sequence_module(&ir).unwrap();
    let graph = prepare_composed_text_graph(&verified).unwrap();
    let plan = prepare_composed_text_append_layout(&graph).unwrap();
    let abi = TypedResourceAbi::new(TypedProfile::TextAppend(&plan)).unwrap();
    let candidate = Candidate::build(&abi).unwrap();
    candidate.validate_fixed_runtime(&runtime).unwrap();
    let held = Retained::link(candidate.object(), &runtime).unwrap();
    held.check().unwrap();
    candidate.bind_append_report_image(&held.bytes).unwrap();
    observe_linked(&runtime, &held.bytes, &exports);
    held.check().unwrap();
    candidate.bind_append_report_image(&held.bytes).unwrap();
}
