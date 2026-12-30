//! Exact compiler-owned non-File Text and TextAppend runtime correspondence.
//! Each entry point selects its own fixed catalog; neither accepts the other
//! object mode or the File runtime. Only the relocation algorithm is shared.
//! No external object input, executable admission or generated execution.
//! The Rust runtime is trusted compiler input; unwind references are
//! accounted for but linker CIE/FDE rewriting is not independently proved.
use super::fixed_runtime_image::{
    bind_startup, bytes_at, elf_flags, loads, mapped, section_anchor, validate_unwind_and_inventory,
};
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationFlags,
    RelocationTarget, SectionFlags, SectionIndex, SectionKind, SymbolKind, read::elf::ElfFile64,
};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
type Elf<'a> = ElfFile64<'a, object_reader::Endianness>;
const PC32: u32 = 2;
const ABS32: u32 = 10;
const ABS32S: u32 = 11;
const STATE_LEN: u64 = 520;
const STATE_NEXT: usize = 512;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Anchor {
    State,
    Table0,
    Table1,
    Table2,
}
type Site = (usize, u32, Anchor, i64, [u8; 3], u8);
type FunctionSites = (&'static str, usize, &'static [Site]);
#[cfg(feature = "own-o0-typed-append-model")]
#[path = "typed_append_runtime_sites.rs"]
mod append_sites;
#[path = "typed_text_runtime_sites.rs"]
mod sites;

// Chosen by the entry point, never inferred from untrusted object contents.
struct Catalog {
    extra: &'static [FunctionSites],
    utf8: bool,
    sections: usize,
    symbols: usize,
    functions: usize,
    unwind_bytes: u64,
    field_counts: (usize, usize, usize),
}

const TEXT: Catalog = Catalog {
    extra: &[],
    utf8: true,
    sections: 29,
    symbols: 24,
    functions: 9,
    unwind_bytes: 280,
    field_counts: (147, 16, 23),
};

#[cfg(feature = "own-o0-typed-append-model")]
const APPEND: Catalog = Catalog {
    extra: &append_sites::EXTRA,
    utf8: true,
    sections: 33,
    symbols: 28,
    functions: 11,
    unwind_bytes: 432,
    field_counts: (179, 16, 48),
};

// Exact original bulk-only object, independently measured at 92681779.
// Its ten callable bodies, alignment and normalized relocation fields
// were compared to the prior compiler-owned plain/append originals.
#[cfg(any(
    feature = "own-o0-original-byte-model",
    all(
        test,
        feature = "own-o0-typed-append-model",
        feature = "own-o0-scalar-stream-model"
    )
))]
const BULK_ONLY: Catalog = Catalog {
    extra: &append_sites::EXTRA,
    utf8: false,
    sections: 28,
    symbols: 23,
    functions: 10,
    unwind_bytes: 392,
    field_counts: (163, 16, 43),
};

// Measured directly in the non-File Text object, section roles distinct.
const TABLES: [(&str, u64, [u8; 21]); 3] = [
    (
        ".rodata..Lswitch.table.rable_buffer_utf8_valid",
        8,
        [
            2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 0, 0, 3,
        ],
    ),
    (
        ".rodata..Lswitch.table.rable_buffer_utf8_valid.1",
        1,
        [
            160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 144, 0, 0, 0, 128,
        ],
    ),
    (
        ".rodata..Lswitch.table.rable_buffer_utf8_valid.2",
        1,
        [
            191, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 159, 0, 0, 191, 0, 0, 0, 143,
        ],
    ),
];

fn err(reason: &str) -> String {
    format!("own O0 fixed Text runtime correspondence: {reason}")
}

/// Checked correspondence counts, not a certificate of arbitrary Rust
/// runtime semantics, executable admission or physical execution.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OwnO0TypedTextRuntimeCorrespondence {
    pub functions: usize,
    pub relative_text: usize,
    pub absolute_text: usize,
    pub signed_absolute_text: usize,
    pub state_bytes: u64,
    pub table_bytes: usize,
    pub linked_rodata_bytes: usize,
    pub alignment_padding_bytes: usize,
    pub original_unwind_references: usize,
}

struct Text<'a> {
    section: SectionIndex,
    original: &'a [u8],
    sites: &'static [Site],
}
struct Table<'a> {
    section: SectionIndex,
    original: &'a [u8],
}
struct Runtime<'a> {
    state_name: &'a str,
    state: &'a [u8],
    tables: Vec<Table<'a>>,
    text: BTreeMap<&'static str, Text<'a>>,
}

fn original_runtime<'a>(bytes: &'a [u8], catalog: &Catalog) -> R<Runtime<'a>> {
    let mut names: BTreeSet<_> = crate::buffer_link::FUNCTIONS.map(|(n, _)| n).into();
    if catalog.utf8 {
        names.insert(crate::buffer_link::UTF8_FUNCTION.0);
    }
    names.extend(catalog.extra.iter().map(|(name, _, _)| *name));
    crate::buffer_link::validate_object(bytes, &BTreeSet::new(), &names)?;
    let file = Elf::parse(bytes).map_err(|why| why.to_string())?;
    if file.kind() != ObjectKind::Relocatable
        || file.architecture() != Architecture::X86_64
        || !file.is_64()
        || !file.is_little_endian()
        || file.dynamic_symbols().next().is_some()
        || file.sections().count() != catalog.sections
        || file.symbols().count() != catalog.symbols
        || file
            .symbols()
            .filter(|s| s.is_definition() && s.kind() == SymbolKind::Text)
            .count()
            != catalog.functions
    {
        return Err(err("original Text object inventory differs"));
    }
    let mut state_defs = file
        .symbols()
        .filter(|s| s.is_definition() && s.kind() == SymbolKind::Data);
    let s = state_defs
        .next()
        .ok_or_else(|| err("original unique STATE absent"))?;
    let state_name = s.name().map_err(|why| why.to_string())?;
    if state_defs.next().is_some()
        || !state_name.ends_with("STATE")
        || s.is_global()
        || s.is_weak()
        || s.address() != 0
        || s.size() != STATE_LEN
    {
        return Err(err("original unique STATE identity differs"));
    }
    let state_section = s
        .section_index()
        .ok_or_else(|| err("original STATE section absent"))?;
    let sec = file
        .section_by_index(state_section)
        .map_err(|why| why.to_string())?;
    let state = sec.data().map_err(|why| why.to_string())?;
    if sec.name() != Ok(format!(".data.{state_name}").as_str())
        || sec.kind() != SectionKind::Data
        || !elf_flags(sec.flags(), 3)
        || sec.address() != 0
        || sec.align() != 8
        || sec.size() != STATE_LEN
        || sec.relocations().next().is_some()
        || state.len() as u64 != STATE_LEN
        || state
            .iter()
            .enumerate()
            .any(|(i, b)| *b != u8::from(i == STATE_NEXT))
    {
        return Err(err("original STATE initializer or extent differs"));
    }
    let a_state = section_anchor(&file, state_section)?;
    let mut tables = Vec::new();
    for (name, align, expected) in TABLES.into_iter().filter(|_| catalog.utf8) {
        let mut sections = file.sections().filter(|s| s.name() == Ok(name));
        let sec = sections
            .next()
            .ok_or_else(|| err("original Text table absent"))?;
        let original = sec.data().map_err(|why| why.to_string())?;
        if sections.next().is_some()
            || sec.kind() != SectionKind::ReadOnlyData
            || !elf_flags(sec.flags(), 2)
            || sec.address() != 0
            || sec.align() != align
            || sec.size() != 21
            || original != expected
            || sec.relocations().next().is_some()
        {
            return Err(err("original Text table role/initializer differs"));
        }
        tables.push(Table {
            section: sec.index(),
            original,
        });
    }
    let anchors = tables
        .iter()
        .zip([Anchor::Table0, Anchor::Table1, Anchor::Table2])
        .map(|(table, role)| Ok((section_anchor(&file, table.section)?, role)))
        .collect::<R<Vec<_>>>()?;
    let mut text = BTreeMap::new();
    for &(name, len, expected) in sites::TEXT
        .iter()
        .chain(catalog.extra)
        .filter(|(name, _, _)| catalog.utf8 || *name != crate::buffer_link::UTF8_FUNCTION.0)
    {
        let mut symbols = file.symbols().filter(|s| s.name() == Ok(name));
        let s = symbols
            .next()
            .ok_or_else(|| err("original runtime function absent"))?;
        let section = s
            .section_index()
            .ok_or_else(|| err("original runtime section absent"))?;
        let sec = file
            .section_by_index(section)
            .map_err(|why| why.to_string())?;
        let original = sec.data().map_err(|why| why.to_string())?;
        if symbols.next().is_some()
            || !s.is_definition()
            || !s.is_global()
            || s.is_weak()
            || s.kind() != SymbolKind::Text
            || s.address() != 0
            || s.size() != len as u64
            || sec.kind() != SectionKind::Text
            || !elf_flags(sec.flags(), 6)
            || sec.name() != Ok(format!(".text.{name}").as_str())
            || sec.address() != 0
            || sec.size() != len as u64
            || sec.align() != 16
            || original.len() != len
        {
            return Err(err("original Text function identity/section differs"));
        }
        let mut observed = vec![];
        let mut occupied = BTreeSet::new();
        for (off, r) in sec.relocations() {
            let at = usize::try_from(off).map_err(|_| err("relocation offset"))?;
            let end = at.checked_add(4).ok_or_else(|| err("relocation extent"))?;
            let RelocationFlags::Elf { r_type } = r.flags() else {
                return Err(err("unsupported relocation encoding"));
            };
            let RelocationTarget::Symbol(anchor) = r.target() else {
                return Err(err("unbound original relocation anchor"));
            };
            let role = if anchor == a_state {
                Anchor::State
            } else if let Some((_, role)) = anchors.iter().find(|(id, _)| *id == anchor) {
                *role
            } else {
                return Err(err("unexpected original Text relocation target"));
            };
            if !matches!(r_type, PC32 | ABS32 | ABS32S)
                || r.has_implicit_addend()
                || r.size() != 32
                || bytes_at(original, off, 4)? != [0; 4]
                || !(at..end).all(|n| occupied.insert(n))
                || (role != Anchor::State && (r_type != ABS32S || r.addend() != 0))
            {
                return Err(err("unknown, overlapping or invalid original Text field"));
            }
            let prior: [u8; 3] = original
                .get(at.checked_sub(3).ok_or_else(|| err("relocation prefix"))?..at)
                .ok_or_else(|| err("relocation prefix"))?
                .try_into()
                .map_err(|_| err("relocation prefix"))?;
            let next = *original.get(end).ok_or_else(|| err("relocation suffix"))?;
            observed.push((at, r_type, role, r.addend(), prior, next));
        }
        observed.sort_by_key(|r| r.0);
        if observed != expected
            || text
                .insert(
                    name,
                    Text {
                        section,
                        original,
                        sites: expected,
                    },
                )
                .is_some()
        {
            return Err(err(
                "exact original Text relocation site/anchor/addend/context differs",
            ));
        }
    }
    if text.keys().copied().collect::<BTreeSet<_>>() != names
        || file
            .section_by_name(".eh_frame")
            .is_none_or(|s| s.size() != catalog.unwind_bytes || s.align() != 8)
    {
        return Err(err("original Text function/unwind inventory differs"));
    }
    let mut data_sections = vec![state_section];
    data_sections.extend(tables.iter().map(|t| t.section));
    validate_unwind_and_inventory(
        &file,
        &text.values().map(|t| t.section).collect::<Vec<_>>(),
        &data_sections,
    )?;
    Ok(Runtime {
        state_name,
        state,
        tables,
        text,
    })
}

fn relocate(kind: u32, anchor: u64, addend: i64, place: u64) -> R<[u8; 4]> {
    let value = i128::from(anchor) + i128::from(addend);
    match kind {
        PC32 => i32::try_from(value - i128::from(place))
            .map(i32::to_le_bytes)
            .map_err(|_| err("PC32 field overflow")),
        ABS32 => u32::try_from(value)
            .map(u32::to_le_bytes)
            .map_err(|_| err("ABS32 field overflow")),
        ABS32S => i32::try_from(value)
            .map(i32::to_le_bytes)
            .map_err(|_| err("ABS32S field overflow")),
        _ => Err(err("unsupported retained field kind")),
    }
}

/// Only the exact compiler-created Text object is admitted, never the File
/// or append/bulk modes. The caller separately binds source bodies and calls.
pub(super) fn bind_text_runtime(
    runtime: &[u8],
    image: &[u8],
) -> R<OwnO0TypedTextRuntimeCorrespondence> {
    bind(runtime, image, &TEXT, None)
}

#[cfg(feature = "own-o0-typed-append-model")]
pub(super) fn bind_append_runtime(
    runtime: &[u8],
    image: &[u8],
) -> R<OwnO0TypedTextRuntimeCorrespondence> {
    bind(runtime, image, &APPEND, None)
}

#[cfg(any(
    feature = "own-o0-original-byte-model",
    all(
        test,
        feature = "own-o0-typed-append-model",
        feature = "own-o0-scalar-stream-model"
    )
))]
pub(super) fn bind_original_bulk_only_runtime(
    runtime: &[u8],
    image: &[u8],
) -> R<OwnO0TypedTextRuntimeCorrespondence> {
    bind(runtime, image, &BULK_ONLY, None)
}

// Only the separately measured original UTF8+IO support object pair:
// caller independently validates the exact original relocation-free IO
// object before passing its two sealed bodies. No general extra imports.
#[cfg(any(
    feature = "own-o0-original-byte-model",
    all(
        test,
        feature = "own-o0-typed-append-model",
        feature = "own-o0-scalar-stream-model"
    )
))]
pub(super) fn bind_original_utf8_io_runtime(
    runtime: &[u8],
    image: &[u8],
    io: &BTreeMap<&'static str, &[u8]>,
) -> R<OwnO0TypedTextRuntimeCorrespondence> {
    if io.len() != 2
        || io.get("rable_io_read_byte").is_none_or(|b| b.len() != 52)
        || io.get("rable_io_write_byte").is_none_or(|b| b.len() != 59)
    {
        return Err(err("exact original UTF8+IO support body inventory differs"));
    }
    bind(runtime, image, &TEXT, Some(io))
}

// Independently selected/remeasured original bulk-only+IO pair at
// d67c2092. Distinct from UTF8+IO (no tables); no extra support imports.
#[cfg(any(
    feature = "own-o0-original-byte-model",
    all(
        test,
        feature = "own-o0-typed-append-model",
        feature = "own-o0-scalar-stream-model"
    )
))]
pub(super) fn bind_original_bulk_io_runtime(
    runtime: &[u8],
    image: &[u8],
    io: &BTreeMap<&'static str, &[u8]>,
) -> R<OwnO0TypedTextRuntimeCorrespondence> {
    if io.len() != 2
        || io.get("rable_io_read_byte").is_none_or(|b| b.len() != 52)
        || io.get("rable_io_write_byte").is_none_or(|b| b.len() != 59)
    {
        return Err(err("exact original bulk+IO support body inventory differs"));
    }
    bind(runtime, image, &BULK_ONLY, Some(io))
}

// Independently selected/remeasured original UTF8+Append+IO pair at
// 4b2ccffe, distinct exact APPEND catalogue and relocation-free IO.
#[cfg(any(
    feature = "own-o0-original-byte-model",
    all(
        test,
        feature = "own-o0-typed-append-model",
        feature = "own-o0-scalar-stream-model"
    )
))]
pub(super) fn bind_original_utf8_append_io_runtime(
    runtime: &[u8],
    image: &[u8],
    io: &BTreeMap<&'static str, &[u8]>,
) -> R<OwnO0TypedTextRuntimeCorrespondence> {
    if io.len() != 2
        || io.get("rable_io_read_byte").is_none_or(|b| b.len() != 52)
        || io.get("rable_io_write_byte").is_none_or(|b| b.len() != 59)
    {
        return Err(err(
            "exact original UTF8+Append+IO support body inventory differs",
        ));
    }
    bind(runtime, image, &APPEND, Some(io))
}

fn bind(
    runtime: &[u8],
    image: &[u8],
    catalog: &Catalog,
    additional_io: Option<&BTreeMap<&'static str, &[u8]>>,
) -> R<OwnO0TypedTextRuntimeCorrespondence> {
    let raw = original_runtime(runtime, catalog)?;
    bind_startup(image)?;
    let file = Elf::parse(image).map_err(|why| why.to_string())?;
    let loads = loads(image)?;
    let mut states = file
        .symbols()
        .filter(|s| s.is_definition() && s.kind() == SymbolKind::Data);
    let s = states.next().ok_or_else(|| err("linked STATE absent"))?;
    let state = s.address();
    if states.next().is_some()
        || s.name() != Ok(raw.state_name)
        || s.is_global()
        || s.is_weak()
        || s.size() != STATE_LEN
        || !state.is_multiple_of(8)
    {
        return Err(err("linked unique STATE identity differs"));
    }
    let state_sec = file
        .section_by_index(
            s.section_index()
                .ok_or_else(|| err("linked STATE section absent"))?,
        )
        .map_err(|why| why.to_string())?;
    let writable = loads
        .iter()
        .find(|r| r.flags == 6)
        .ok_or_else(|| err("writable load absent"))?;
    if state_sec.name() != Ok(".data")
        || state_sec.kind() != SectionKind::Data
        || !elf_flags(state_sec.flags(), 3)
        || state_sec.address() != state
        || state_sec.size() != STATE_LEN
        || state_sec.data().map_err(|why| why.to_string())? != raw.state
        || mapped(image, &loads, state, STATE_LEN, 6)? != raw.state
        || writable.address != state
        || writable.file_size != STATE_LEN
        || writable.end - writable.address != STATE_LEN
    {
        return Err(err("linked Text STATE/loaded extent or extra BSS differs"));
    }
    let ro = file.section_by_name(".rodata");
    let (bases, linked_rodata_bytes, padding) = if catalog.utf8 {
        let ro = ro
            .as_ref()
            .ok_or_else(|| err("linked Text readonly tables absent"))?;
        let rodata = ro.data().map_err(|why| why.to_string())?;
        if ro.kind() != SectionKind::ReadOnlyData
            || !elf_flags(ro.flags(), 2)
            || ro.align() != 8
            || !ro.address().is_multiple_of(8)
            || ro.size() != rodata.len() as u64
            || mapped(image, &loads, ro.address(), ro.size(), 4)? != rodata
        {
            return Err(err(
                "linked Text readonly table extent or permissions differ",
            ));
        }
        // Begin with the exact original table order and alignments, derive every
        // address from the read-only segment rather than the relocated fields.
        let mut end = 0usize;
        let mut padding = 0;
        let mut bases = Vec::new();
        for (table, (_, align, _)) in raw.tables.iter().zip(TABLES) {
            let at = end
                .checked_next_multiple_of(align as usize)
                .ok_or_else(|| err("table alignment overflow"))?;
            let stop = at
                .checked_add(table.original.len())
                .ok_or_else(|| err("table extent overflow"))?;
            let address = ro
                .address()
                .checked_add(at as u64)
                .ok_or_else(|| err("table address overflow"))?;
            if !address.is_multiple_of(align)
                || rodata
                    .get(end..at)
                    .is_none_or(|gap| gap.iter().any(|b| *b != 0))
                || rodata.get(at..stop) != Some(table.original)
            {
                return Err(err("linked Text table order/bytes/padding differs"));
            }
            padding += at - end;
            bases.push(address);
            end = stop;
        }
        if bases.len() != 3 {
            return Err(err("linked Text table count differs"));
        }
        if end != rodata.len() {
            return Err(err("unexpected extra linked readonly data"));
        }
        (bases, rodata.len(), padding)
    } else {
        if ro.is_some() || !raw.tables.is_empty() {
            return Err(err("unexpected original bulk-only readonly table"));
        }
        (Vec::new(), 0, 0)
    };
    let text = file
        .section_by_name(".text")
        .ok_or_else(|| err("linked text absent"))?;
    let executable = loads
        .iter()
        .find(|r| r.flags == 5)
        .ok_or_else(|| err("executable load absent"))?;
    if text.kind() != SectionKind::Text
        || !elf_flags(text.flags(), 6)
        || text.address() != executable.address
        || text.size() != executable.end - executable.address
        || text.size() != executable.file_size
        || mapped(image, &loads, text.address(), text.size(), 5)?
            != text.data().map_err(|why| why.to_string())?
    {
        return Err(err("linked executable section/load differs"));
    }
    let mut facts = OwnO0TypedTextRuntimeCorrespondence {
        functions: 0,
        relative_text: 0,
        absolute_text: 0,
        signed_absolute_text: 0,
        state_bytes: STATE_LEN,
        table_bytes: raw.tables.iter().map(|t| t.original.len()).sum(),
        linked_rodata_bytes,
        alignment_padding_bytes: padding,
        original_unwind_references: raw.text.len(),
    };
    let mut seen = BTreeSet::new();
    let mut seen_io = BTreeSet::new();
    let mut ranges: Vec<(u64, u64)> = vec![];
    for s in file
        .symbols()
        .filter(|s| s.is_definition() && s.kind() == SymbolKind::Text)
    {
        let name = s.name().map_err(|why| why.to_string())?;
        let address = s.address();
        let end = address
            .checked_add(s.size())
            .ok_or_else(|| err("linked function extent"))?;
        if !seen.insert(name)
            || s.is_weak()
            || s.size() == 0
            || s.section_index() != Some(text.index())
            || ranges.iter().any(|&(a, b)| address < b && a < end)
        {
            return Err(err("linked Text function identity or overlap differs"));
        }
        ranges.push((address, end));
        let body = text
            .data_range(address, s.size())
            .map_err(|why| why.to_string())?
            .ok_or_else(|| err("linked body absent"))?;
        if mapped(image, &loads, address, s.size(), 5)? != body {
            return Err(err("linked Text body mapping differs"));
        }
        if let Some(t) = raw.text.get(name) {
            if !s.is_global() || body.len() != t.original.len() {
                return Err(err("linked runtime function identity/extent differs"));
            }
            let mut expected = t.original.to_vec();
            for &(at, kind, role, addend, _, _) in t.sites {
                let base = match role {
                    Anchor::State => state,
                    Anchor::Table0 => *bases.first().ok_or_else(|| err("linked table0 absent"))?,
                    Anchor::Table1 => *bases.get(1).ok_or_else(|| err("linked table1 absent"))?,
                    Anchor::Table2 => *bases.get(2).ok_or_else(|| err("linked table2 absent"))?,
                };
                let place = address
                    .checked_add(at as u64)
                    .ok_or_else(|| err("linked relocation place overflow"))?;
                expected[at..at + 4].copy_from_slice(&relocate(kind, base, addend, place)?);
                match kind {
                    PC32 => facts.relative_text += 1,
                    ABS32 => facts.absolute_text += 1,
                    ABS32S => facts.signed_absolute_text += 1,
                    _ => return Err(err("unsupported linked relocation")),
                }
            }
            if body != expected {
                return Err(err(
                    "linked Text runtime bytes differ outside exact relocation correspondence",
                ));
            }
            facts.functions += 1;
        } else if let Some(expected) = additional_io.and_then(|io| io.get(name)) {
            if !s.is_global() || body != *expected || !seen_io.insert(name) {
                return Err(err("linked original UTF8+IO relocation-free body differs"));
            }
        } else if !matches!(name, "_start" | "rable_main")
            && !name.starts_with("rable_resource_fn_")
        {
            return Err(err("unexpected linked executable function"));
        }
    }
    if facts.functions != catalog.functions
        || !seen.contains("_start")
        || !seen.contains("rable_main")
        || (
            facts.relative_text,
            facts.absolute_text,
            facts.signed_absolute_text,
        ) != catalog.field_counts
        || facts.table_bytes != if catalog.utf8 { 63 } else { 0 }
        || facts.original_unwind_references != catalog.functions
    {
        return Err(err("linked exact Text runtime inventory differs"));
    }
    if seen_io.len() != additional_io.map_or(0, BTreeMap::len) {
        return Err(err("linked complete UTF8+IO support inventory differs"));
    }
    // Original IO's references are independently checked in its own object
    // prior to this call. Linked nonexecuting unwind extent is checked below.
    facts.functions += seen_io.len();
    facts.original_unwind_references += seen_io.len();
    let unwind = file
        .section_by_name(".eh_frame")
        .ok_or_else(|| err("linked unwind absent"))?;
    if !elf_flags(unwind.flags(), 2)
        || unwind.size() == 0
        || mapped(image, &loads, unwind.address(), unwind.size(), 4)?
            != unwind.data().map_err(|why| why.to_string())?
    {
        return Err(err("linked unwind not readonly nonexecuted data"));
    }
    for sec in file.sections() {
        if let SectionFlags::Elf { sh_flags } = sec.flags()
            && sh_flags & 2 != 0
            && sec.size() != 0
            && ![state_sec.index(), unwind.index(), text.index()].contains(&sec.index())
            && ro.as_ref().is_none_or(|s| s.index() != sec.index())
        {
            return Err(err("unexpected linked Text allocated section"));
        }
    }
    Ok(facts)
}

#[cfg(test)]
mod tests {
    use super::super::{
        fixed_runtime_image::scalar,
        typed_resource_abi::{TypedProfile, TypedResourceAbi},
        typed_text_loan_reloc::Candidate,
        typed_vector_retained::Retained,
        typed_vector_runtime_binding::bind_fixed_runtime,
    };
    use super::*;
    use rable_logic::{
        prepare_composed_text_graph, prepare_composed_text_machine_layout, verify_sequence_module,
    };
    use rable_mir::owned_sequence as ir;

    #[test]
    fn exact_text_runtime_binding_rejects_all_fields_and_paired_state_table_context_and_mode_changes_no_launch()
     {
        let source = ir::lower_module(
            &rable_syntax::parse(
                r#"
#[verified] fn main()->u8 effects [Alloc]
ensures{result==11 || result==57 || result==58}
{
 let mut v:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut v,2);
 if ready{}else{vec_drop(v);return 11;}
 let a:bool=vec_try_push(&mut v,195);
 let b:bool=vec_try_push(&mut v,169);
 match string_try_from_utf8(v){
  Result::<String,Vec<u8>>::Ok(t)=>{string_drop(t);return 57;},
  Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);return 58;},
 }
}
"#,
            )
            .unwrap(),
        )
        .unwrap();
        let verified = verify_sequence_module(&source).unwrap();
        let graph = prepare_composed_text_graph(&verified).unwrap();
        let proof = prepare_composed_text_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Text(&proof)).unwrap();
        let candidate = Candidate::build(&abi).unwrap();
        let runtime = crate::buffer_link::compile_buffer_runtime(true, false).unwrap();
        candidate.validate_fixed_runtime(&runtime).unwrap();
        let held = Retained::link(candidate.object(), &runtime).unwrap();
        let bind = |original: &[u8], image: &[u8]| {
            candidate.bind_text_report_image(image)?;
            bind_text_runtime(original, image)
        };
        let facts = bind(&runtime, &held.bytes).unwrap();
        assert_eq!(
            facts,
            OwnO0TypedTextRuntimeCorrespondence {
                functions: 9,
                relative_text: 147,
                absolute_text: 16,
                signed_absolute_text: 23,
                state_bytes: 520,
                table_bytes: 63,
                linked_rodata_bytes: 63,
                alignment_padding_bytes: 0,
                original_unwind_references: 9,
            }
        );
        // Mode is explicit; even non-File append and File UTF8 runtime with
        // similar table values cannot substitute this compiler-owned object.
        for (utf8, bulk, file, path) in [
            (false, false, false, false),
            (true, true, false, false),
            (true, false, true, false),
            (false, false, true, true),
        ] {
            let other =
                crate::buffer_link::compile_buffer_runtime_config(utf8, bulk, file, path).unwrap();
            assert!(bind(&other, &held.bytes).is_err());
        }
        assert!(bind_fixed_runtime(&runtime, &held.bytes).is_err());
        exercise_field_and_data_mutations(&runtime, &held, &TEXT, 186, facts, bind);
    }

    #[cfg(feature = "own-o0-typed-append-model")]
    #[test]
    fn exact_append_runtime_binding_rejects_all_fields_and_paired_state_table_context_and_mode_changes_no_launch()
     {
        let (source, _) = crate::typed_sequence_kernel::own_append_sources()[0];
        let source = ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
        let verified = verify_sequence_module(&source).unwrap();
        let graph = prepare_composed_text_graph(&verified).unwrap();
        let proof = rable_logic::prepare_composed_text_append_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::TextAppend(&proof)).unwrap();
        let candidate = Candidate::build(&abi).unwrap();
        let runtime = crate::buffer_link::compile_buffer_runtime(true, true).unwrap();
        candidate.validate_fixed_runtime(&runtime).unwrap();
        let held = Retained::link(candidate.object(), &runtime).unwrap();
        let bind = |original: &[u8], image: &[u8]| {
            candidate.bind_append_report_image(image)?;
            bind_append_runtime(original, image)
        };
        let facts = bind(&runtime, &held.bytes).unwrap();
        assert_eq!(
            facts,
            OwnO0TypedTextRuntimeCorrespondence {
                functions: 11,
                relative_text: 179,
                absolute_text: 16,
                signed_absolute_text: 48,
                state_bytes: 520,
                table_bytes: 63,
                linked_rodata_bytes: 63,
                alignment_padding_bytes: 0,
                original_unwind_references: 11,
            }
        );
        for (utf8, bulk, file, path) in [
            (true, false, false, false),
            (false, true, false, false),
            (true, true, true, false),
            (true, true, true, true),
        ] {
            let other =
                crate::buffer_link::compile_buffer_runtime_config(utf8, bulk, file, path).unwrap();
            assert!(bind(&other, &held.bytes).is_err());
        }
        assert!(bind_text_runtime(&runtime, &held.bytes).is_err());
        assert!(bind_fixed_runtime(&runtime, &held.bytes).is_err());
        exercise_field_and_data_mutations(&runtime, &held, &APPEND, 243, facts, bind);
    }

    fn exercise_field_and_data_mutations(
        runtime: &[u8],
        held: &Retained,
        catalog: &Catalog,
        expected_field_count: usize,
        facts: OwnO0TypedTextRuntimeCorrespondence,
        bind: impl Fn(&[u8], &[u8]) -> R<OwnO0TypedTextRuntimeCorrespondence>,
    ) {
        let original = Elf::parse(runtime).unwrap();
        let linked = Elf::parse(&*held.bytes).unwrap();
        let raw = original_runtime(runtime, catalog).unwrap();
        let linked_offset = |name: &str| {
            let s = linked.symbols().find(|s| s.name() == Ok(name)).unwrap();
            let sec = linked.section_by_index(s.section_index().unwrap()).unwrap();
            usize::try_from(sec.file_range().unwrap().0 + s.address() - sec.address()).unwrap()
        };
        let original_offset = |name: &str| {
            original
                .section_by_name(name)
                .unwrap()
                .file_range()
                .unwrap()
                .0 as usize
        };
        let old_state = original_offset(&format!(".data.{}", raw.state_name));
        let linked_state = linked_offset(raw.state_name);
        let linked_ro = linked.section_by_name(".rodata").unwrap();
        let linked_ro_off = linked_ro.file_range().unwrap().0 as usize;

        // Mutate every retained linked relocation field independently,
        // including uncalled write() and all three UTF8 table references.
        let mut count = 0;
        for (&name, t) in &raw.text {
            for &(at, _, _, _, _, _) in t.sites {
                let mut changed = held.bytes.clone();
                changed[linked_offset(name) + at] ^= 1;
                assert!(bind(runtime, &changed).is_err());
                count += 1;
            }
        }
        assert_eq!(count, expected_field_count);
        // For each bulk-only function, changing matching linked and object
        // bytes beside a relocation must still fail the independently measured
        // context. A mere equality of the two unrelocated byte regions is not
        // a sufficient check.
        for &(name, _, extra_sites) in catalog.extra {
            let original_off = original_offset(&format!(".text.{name}"));
            for &(at, _, _, _, _, _) in extra_sites {
                let mut changed_original = runtime.to_vec();
                let mut changed = held.bytes.clone();
                changed_original[original_off + at - 1] ^= 1;
                changed[linked_offset(name) + at - 1] ^= 1;
                assert!(bind(&changed_original, &changed).is_err());
            }
        }
        let mut changed_original = runtime.to_vec();
        let mut changed = held.bytes.clone();
        changed_original[old_state + STATE_NEXT] = 2;
        changed[linked_state + STATE_NEXT] = 2;
        assert!(bind(runtime, &changed).is_err());
        assert!(bind(&changed_original, &held.bytes).is_err());
        assert!(bind(&changed_original, &changed).is_err());
        for (i, (name, _, _)) in TABLES.iter().enumerate() {
            let mut changed_original = runtime.to_vec();
            let mut changed = held.bytes.clone();
            changed_original[original_offset(name)] ^= 1;
            changed[linked_ro_off + 21 * i] ^= 1;
            assert!(bind(runtime, &changed).is_err());
            assert!(bind(&changed_original, &held.bytes).is_err());
            assert!(bind(&changed_original, &changed).is_err());
        }
        for at in [0x111, 0x122, 0x178, 0x180, 0x188] {
            let mut changed_original = runtime.to_vec();
            let mut changed = held.bytes.clone();
            let offset = at - 3;
            changed_original[original_offset(".text.rable_buffer_utf8_valid") + offset] ^= 1;
            changed[linked_offset("rable_buffer_utf8_valid") + offset] ^= 1;
            assert!(bind(&changed_original, &changed).is_err());
        }
        // Pair original relocation target swap with the corresponding
        // rewritten linked address. The exact table role must still reject.
        let rela = original
            .section_by_name(".rela.text.rable_buffer_utf8_valid")
            .unwrap();
        let (base, len) = rela.file_range().unwrap();
        let rec = (0..len / 24)
            .map(|i| base + i * 24)
            .find(|at| scalar(runtime, *at, 8).unwrap() == 0x178)
            .unwrap() as usize;
        let table1_anchor = section_anchor(&original, raw.tables[1].section).unwrap().0 as u64;
        let mut changed_original = runtime.to_vec();
        let mut changed = held.bytes.clone();
        let info = (table1_anchor << 32) | u64::from(ABS32S);
        changed_original[rec + 8..rec + 16].copy_from_slice(&info.to_le_bytes());
        let shifted = i32::try_from(linked_ro.address() + 21).unwrap();
        let at = linked_offset("rable_buffer_utf8_valid") + 0x178;
        changed[at..at + 4].copy_from_slice(&shifted.to_le_bytes());
        assert!(bind(&changed_original, &changed).is_err());

        for (offset, value) in [(0usize, 0x180u64), (8, 1u64), (16, 1u64)] {
            let mut changed_original = runtime.to_vec();
            changed_original[rec + offset..rec + offset + 8].copy_from_slice(&value.to_le_bytes());
            assert!(bind(&changed_original, &held.bytes).is_err());
        }
        // Original and linked identities must stay tied to loader mappings.
        let phoff = scalar(&held.bytes, 32, 8).unwrap() as usize;
        let phnum = scalar(&held.bytes, 56, 2).unwrap() as usize;
        let data_header = (0..phnum)
            .map(|i| phoff + i * 56)
            .find(|&at| {
                scalar(&held.bytes, at as u64, 4).unwrap() == 1
                    && scalar(&held.bytes, at as u64 + 4, 4).unwrap() == 6
            })
            .unwrap();
        let ro_header = (0..phnum)
            .map(|i| phoff + i * 56)
            .find(|&at| {
                if scalar(&held.bytes, at as u64, 4).unwrap() != 1
                    || scalar(&held.bytes, at as u64 + 4, 4).unwrap() != 4
                {
                    return false;
                }
                let base = scalar(&held.bytes, at as u64 + 16, 8).unwrap();
                let size = scalar(&held.bytes, at as u64 + 40, 8).unwrap();
                base <= linked_ro.address() && linked_ro.address() < base + size
            })
            .unwrap();
        for header in [data_header, ro_header] {
            let mut changed = held.bytes.clone();
            changed[header + 4] = 7;
            assert!(bind(runtime, &changed).is_err());
        }
        let mut changed = held.bytes.clone();
        let size = scalar(&changed, data_header as u64 + 40, 8).unwrap();
        changed[data_header + 40..data_header + 48].copy_from_slice(&(size + 8).to_le_bytes());
        assert!(bind(runtime, &changed).is_err());
        for name in ["_start", "rable_main", "rable_buffer_write"] {
            let mut changed = held.bytes.clone();
            changed[linked_offset(name)] ^= 1;
            assert!(bind(runtime, &changed).is_err());
        }
        held.check().unwrap();
        assert_eq!(bind(runtime, &held.bytes).unwrap(), facts);
    }
}
