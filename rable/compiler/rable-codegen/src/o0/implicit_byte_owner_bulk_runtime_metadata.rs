//! One isolated compiler-owned bulk-only support metadata diagnostic.
//! Compare actual original object functions and relocation target roles to
//! previously bound Plain and UTF8+Append objects, never linked bytes or
//! a guessed equivalence. Does not link, observe CPU, or launch any output.
use super::*;
use crate::o0::fixed_runtime_image::{section_anchor, validate_unwind_and_inventory};
use object_reader::{RelocationFlags, RelocationTarget};
#[derive(Clone, Debug, Eq, PartialEq)]
struct Field {
    offset: u64,
    kind: u32,
    addend: i64,
    size: u8,
}
#[derive(Clone, Debug, Eq, PartialEq)]
struct Body {
    bytes: Vec<u8>,
    align: u64,
    fields: Vec<Field>,
}
fn inventory(bytes: &[u8], names: &BTreeSet<&str>) -> R<BTreeMap<String, Body>> {
    crate::buffer_link::validate_object(bytes, &BTreeSet::new(), names)?;
    let file = Elf::parse(bytes).map_err(|why| why.to_string())?;
    if file.kind() != ObjectKind::Relocatable
        || file.architecture() != Architecture::X86_64
        || !file.is_little_endian()
    {
        return Err(err("bulk diagnostic object differs"));
    }
    let mut states = file
        .symbols()
        .filter(|s| s.is_definition() && s.kind() == SymbolKind::Data);
    let s = states
        .next()
        .ok_or_else(|| err("bulk diagnostic STATE absent"))?;
    let state = s
        .section_index()
        .ok_or_else(|| err("bulk diagnostic STATE section absent"))?;
    let sec = file
        .section_by_index(state)
        .map_err(|why| why.to_string())?;
    let data = sec.data().map_err(|why| why.to_string())?;
    if states.next().is_some()
        || !s.name().is_ok_and(|n| n.ends_with("STATE"))
        || s.size() != 520
        || s.address() != 0
        || s.is_global()
        || s.is_weak()
        || sec.size() != 520
        || sec.align() != 8
        || !elf_flags(sec.flags(), 3)
        || data
            .iter()
            .enumerate()
            .any(|(i, b)| *b != u8::from(i == 512))
    {
        return Err(err(
            "bulk diagnostic original private state identity differs",
        ));
    }
    let anchor = section_anchor(&file, state)?;
    let mut map = BTreeMap::new();
    let mut texts = vec![];
    for section in file
        .sections()
        .filter(|s| s.kind() == SectionKind::Text && s.size() != 0)
    {
        let section_name = section.name().map_err(|why| why.to_string())?;
        let name = section_name
            .strip_prefix(".text.")
            .ok_or_else(|| err("unexpected original diagnostic code section"))?;
        let mut symbols = file.symbols().filter(|s| {
            s.is_definition()
                && s.kind() == SymbolKind::Text
                && s.section_index() == Some(section.index())
        });
        let body = symbols
            .next()
            .ok_or_else(|| err("diagnostic text definition absent"))?;
        if symbols.next().is_some()
            || body.name() != Ok(name)
            || !body.is_global()
            || body.is_weak()
            || body.address() != 0
            || body.size() != section.size()
            || !elf_flags(section.flags(), 6)
            || !names.contains(name)
        {
            return Err(err("diagnostic original text identity differs"));
        }
        let text = section.data().map_err(|why| why.to_string())?;
        let mut fields = vec![];
        let mut sites = BTreeSet::new();
        for (off, r) in section.relocations() {
            let RelocationFlags::Elf { r_type: kind } = r.flags() else {
                return Err(err("diagnostic unexpected relocation kind"));
            };
            if r.target() != RelocationTarget::Symbol(anchor)
                || !matches!(kind, 2 | 10 | 11)
                || r.size() != 32
                || r.has_implicit_addend()
                || bytes_at(text, off, 4)? != [0; 4]
                || !(off..off + 4).all(|i| sites.insert(i))
            {
                return Err(err(
                    "diagnostic original STATE-only relocation field differs",
                ));
            }
            fields.push(Field {
                offset: off,
                kind,
                addend: r.addend(),
                size: r.size(),
            });
        }
        if fields.is_empty()
            || map
                .insert(
                    name.into(),
                    Body {
                        bytes: text.to_vec(),
                        align: section.align(),
                        fields,
                    },
                )
                .is_some()
        {
            return Err(err("diagnostic duplicate/empty original body"));
        }
        texts.push(section.index());
    }
    if map.keys().map(String::as_str).collect::<BTreeSet<_>>() != *names {
        return Err(err("diagnostic original nonempty text inventory differs"));
    }
    validate_unwind_and_inventory(&file, &texts, &[state])?;
    let u = file.section_by_name(".eh_frame").unwrap();
    let count = |kind| {
        map.values()
            .flat_map(|b| &b.fields)
            .filter(|r| r.kind == kind)
            .count()
    };
    println!(
        "BULK_ONLY_ACTUAL_METADATA bytes={} sections={} symbols={} funcs={} unwind_bytes={} unwind_relocs={} PC32={} ABS32={} ABS32S={}",
        bytes.len(),
        file.sections().count(),
        file.symbols().count(),
        map.len(),
        u.size(),
        u.relocations().count(),
        count(2),
        count(10),
        count(11)
    );
    for (name, b) in &map {
        println!(
            "BULK_ONLY_FUNCTION {name} bytes={} alignment={} fields={}",
            b.bytes.len(),
            b.align,
            b.fields.len()
        );
    }
    Ok(map)
}
// Re-measure independently compiled original bulk support from a source
// requiring the separate IO object. This checks only actual ET_REL data.
pub(super) fn measure_bulk_only_member(bytes: &[u8]) -> R<()> {
    let map = inventory(bytes, &Mode::BulkOnly.names())?;
    let file = Elf::parse(bytes).map_err(|why| why.to_string())?;
    let count = |kind| {
        map.values()
            .flat_map(|b| &b.fields)
            .filter(|r| r.kind == kind)
            .count()
    };
    let unwind = file
        .section_by_name(".eh_frame")
        .ok_or_else(|| err("bulk pair unwind absent"))?;
    if (
        file.sections().count(),
        file.symbols().count(),
        map.len(),
        unwind.size(),
        unwind.relocations().count(),
    ) != (28, 23, 10, 392, 10)
        || (count(2), count(10), count(11)) != (163, 16, 43)
        || map.values().any(|b| b.align != 16)
    {
        return Err(err("actual selected bulk-only pair member differs"));
    }
    Ok(())
}

#[test]
fn actual_original_byte_bulk_only_compiler_runtime_metadata_no_link() {
    let plain = crate::buffer_link::compile_buffer_runtime(false, false).unwrap();
    let bulk = crate::buffer_link::compile_buffer_runtime(false, true).unwrap();
    let append = crate::buffer_link::compile_buffer_runtime(true, true).unwrap();
    let base_names = Mode::Plain.names();
    let mut bulk_names = base_names.clone();
    bulk_names.extend([
        "rable_buffer_reserve_additional",
        crate::buffer_link::APPEND_FUNCTION.0,
    ]);
    let bulk_bodies = inventory(&bulk, &bulk_names).unwrap();
    // Cross-check actual common functions by exact original bytes and
    // normalized STATE relocation roles; compiler object symbol indexes
    // differ across modes, so compare roles, not those numeric indexes.
    let p = Elf::parse(&*plain).unwrap();
    let a = Elf::parse(&*append).unwrap();
    for (name, body) in &bulk_bodies {
        let mode = if base_names.contains(name.as_str()) {
            &p
        } else {
            &a
        };
        let section = mode.section_by_name(&format!(".text.{name}")).unwrap();
        let state = mode
            .symbols()
            .find(|s| {
                s.is_definition()
                    && s.kind() == SymbolKind::Data
                    && s.name().is_ok_and(|n| n.ends_with("STATE"))
            })
            .unwrap();
        let anchor = section_anchor(mode, state.section_index().unwrap()).unwrap();
        let fields = section
            .relocations()
            .map(|(off, r)| {
                let RelocationFlags::Elf { r_type: kind } = r.flags() else {
                    panic!("actual original relocation encoding");
                };
                assert_eq!(r.target(), RelocationTarget::Symbol(anchor));
                assert!(!r.has_implicit_addend());
                Field {
                    offset: off,
                    kind,
                    addend: r.addend(),
                    size: r.size(),
                }
            })
            .collect::<Vec<_>>();
        let identical = body.bytes == section.data().unwrap()
            && body.align == section.align()
            && body.fields == fields;
        println!("BULK_ONLY_COMPARISON {name} equal_to_previous_original_mode={identical}");
    }
    // Diagnostic only: a difference is not a failure or authorization to
    // assume equivalence. Future binder must use actual measured fields.
    assert_eq!(bulk_bodies.len(), 10);
}
