use super::*;
use crate::o0::fixed_runtime_image::{section_anchor, validate_unwind_and_inventory};
use object_reader::{RelocationFlags, RelocationTarget};

pub(super) fn source() -> String {
    Case::IoWithEmptyOwner.source().replace(
        "vec_drop(v);",
        "let valid: bool = vec_utf8_valid(&v); vec_drop(v);",
    )
}

// Actual original source selects two independently compiled support objects.
// Do not infer the combined correspondence from prior linked images.
#[test]
fn actual_original_byte_utf8_io_support_pair_metadata_no_link() {
    let proof = source_proof(&source());
    let prepared = Prepared::new(&proof).unwrap();
    let needs = &prepared.plan.payload().needs;
    assert!(needs.buffer && needs.utf8 && !needs.bulk && needs.io);
    assert_eq!(
        (prepared.full, prepared.missing, prepared.rows.len()),
        (514, 257, 1032)
    );
    let buffer = crate::buffer_link::compile_buffer_runtime(needs.utf8, needs.bulk).unwrap();
    let io = crate::io_link::compile_runtime().unwrap();
    measure_pair(&buffer, &io, false);
}

// Decode the actual two independently compiled original objects. The
// caller passes only the source-selected UTF8 or UTF8+Append mode.
pub(super) fn measure_pair(buffer: &[u8], io: &[u8], append: bool) {
    for (bytes, utf8) in [(buffer, true), (io, false)] {
        let names = if utf8 {
            if append {
                Mode::Utf8Append.names()
            } else {
                Mode::Utf8.names()
            }
        } else {
            Mode::PureIo.names()
        };
        crate::buffer_link::validate_object(bytes, &BTreeSet::new(), &names).unwrap();
        let file = Elf::parse(bytes).unwrap();
        assert_eq!(file.kind(), ObjectKind::Relocatable);
        assert!(file.is_64() && file.is_little_endian());
        assert_eq!(file.architecture(), Architecture::X86_64);
        assert!(file.dynamic_symbols().next().is_none());
        let mut anchors = BTreeMap::new();
        let mut data = vec![];
        let mut text = vec![];
        let mut funcs = BTreeSet::new();
        let mut fields = BTreeMap::<(String, u32), usize>::new();
        for sec in file.sections().filter(|s| {
            s.size() != 0 && matches!(s.kind(), SectionKind::Data | SectionKind::ReadOnlyData)
        }) {
            assert!(utf8);
            let name = sec.name().unwrap();
            let raw = sec.data().unwrap();
            println!(
                "UTF8_IO_DATA {name} bytes={} alignment={} flags={:?}",
                raw.len(),
                sec.align(),
                sec.flags()
            );
            assert!(sec.relocations().next().is_none());
            assert_eq!(raw.len() as u64, sec.size());
            if sec.kind() == SectionKind::Data {
                assert!(name.ends_with("STATE"));
                assert_eq!(raw.len(), 520);
                assert!(
                    raw.iter()
                        .enumerate()
                        .all(|(i, b)| *b == u8::from(i == 512))
                );
                assert!(elf_flags(sec.flags(), 3));
            } else {
                assert!(name.starts_with(".rodata..Lswitch.table.rable_buffer_utf8_valid"));
                assert_eq!(raw.len(), 21);
                assert!(elf_flags(sec.flags(), 2));
                println!("UTF8_IO_TABLE {name} {raw:?}");
            }
            assert!(
                anchors
                    .insert(
                        section_anchor(&file, sec.index()).unwrap().0,
                        name.to_owned()
                    )
                    .is_none()
            );
            data.push(sec.index());
        }
        for sec in file
            .sections()
            .filter(|s| s.kind() == SectionKind::Text && s.size() != 0)
        {
            let name = sec.name().unwrap().strip_prefix(".text.").unwrap();
            assert!(names.contains(name) && funcs.insert(name));
            let mut defs = file.symbols().filter(|s| {
                s.is_definition()
                    && s.kind() == SymbolKind::Text
                    && s.section_index() == Some(sec.index())
            });
            let body = defs.next().unwrap();
            assert!(defs.next().is_none());
            assert!(body.is_global() && !body.is_weak());
            assert_eq!(body.name(), Ok(name));
            assert_eq!(body.size(), sec.size());
            assert_eq!((body.address(), sec.address()), (0, 0));
            assert!(elf_flags(sec.flags(), 6));
            let raw = sec.data().unwrap();
            let mut seen = BTreeSet::new();
            for (off, r) in sec.relocations() {
                let RelocationFlags::Elf { r_type: kind } = r.flags() else {
                    panic!("reloc flags")
                };
                let RelocationTarget::Symbol(anchor) = r.target() else {
                    panic!("reloc anchor")
                };
                let role = anchors.get(&anchor.0).unwrap();
                assert!(matches!(kind, 2 | 10 | 11) && r.size() == 32 && !r.has_implicit_addend());
                assert_eq!(bytes_at(raw, off, 4).unwrap(), [0; 4]);
                assert!((off..off + 4).all(|n| seen.insert(n)));
                *fields.entry((role.clone(), kind)).or_default() += 1;
            }
            println!(
                "UTF8_IO_FUNCTION {name} bytes={} align={} fields={}",
                sec.size(),
                sec.align(),
                seen.len() / 4
            );
            text.push(sec.index());
        }
        assert_eq!(funcs, names);
        assert_eq!(data.len(), if utf8 { 4 } else { 0 });
        validate_unwind_and_inventory(&file, &text, &data).unwrap();
        let u = file.section_by_name(".eh_frame").unwrap();
        let actual = (
            file.sections().count(),
            file.symbols().count(),
            funcs.len(),
            u.size(),
            u.relocations().count(),
            fields.values().sum::<usize>(),
        );
        if utf8 && append {
            // Previously independently bound standalone Append object
            // exact shape; measurement here must agree for selected pair.
            assert_eq!(actual, (33, 28, 11, 432, 11, 243));
            let count = |kind| {
                fields
                    .iter()
                    .filter(|((_, k), _)| *k == kind)
                    .map(|(_, n)| *n)
                    .sum::<usize>()
            };
            assert_eq!((count(2), count(10), count(11)), (179, 16, 48));
        }
        println!(
            "UTF8_IO_ORIGINAL_OBJECT utf8={utf8} bytes={} sections={} symbols={} functions={} unwind_bytes={} unwind_relocs={} text_relocs={}",
            bytes.len(),
            file.sections().count(),
            file.symbols().count(),
            funcs.len(),
            u.size(),
            u.relocations().count(),
            fields.values().sum::<usize>()
        );
        for ((role, kind), count) in fields {
            println!("UTF8_IO_ORIGINAL_FIELDS {role} kind={kind} count={count}");
        }
    }
}
