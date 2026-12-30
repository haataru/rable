//! Exact original raw, path-valid and standalone UTF-8 FileBuffer runtime correspondence.
//! Only compiler-owned modes000,001,100, with separate closed inventories.
//! No external runtime selection, user path, execution or publication.
//! Separate sealed Prefix mode001 image accepts only its exact source-bound
//! scalar companion closure; original ordinary FileBuffer gates stay closed.
use super::fixed_runtime_image::{
    Load, bind_startup, bytes_at, elf_flags, loads, mapped, section_anchor,
    validate_unwind_and_inventory,
};
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationFlags,
    RelocationTarget, SectionFlags, SectionIndex, SectionKind, SymbolKind, read::elf::ElfFile64,
};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
type Elf<'a> = ElfFile64<'a, object_reader::Endianness>;
const STATE_LEN: u64 = 520;
const FILES_LEN: u64 = 392;
// Original compiler-owned mergeable string data in this exact raw mode.
// This is an inert object initializer. No host lookup is performed.
const STRINGS: &[u8] = b"\0/proc/self/fd\0";
const PC32: u32 = 2;
const ABS32: u32 = 10;
const ABS32S: u32 = 11;

fn err(reason: &str) -> String {
    format!("own O0 fixed File runtime correspondence: {reason}")
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Anchor {
    State,
    Files,
    Strings,
    Table0,
    Table1,
    Table2,
}
type Site = (usize, u32, Anchor, i64, [u8; 3], u8);
type FunctionSites = (&'static str, usize, &'static [Site]);
#[path = "implicit_file_raw_sites.rs"]
mod sites;

#[derive(Clone, Copy, Eq, PartialEq)]
enum Mode {
    #[cfg(feature = "own-o0-file-buffer-model")]
    Raw,
    PathValid,
    #[cfg(feature = "own-o0-file-buffer-model")]
    Utf8Valid,
}
impl Mode {
    fn has_tables(self) -> bool {
        #[cfg(feature = "own-o0-file-buffer-model")]
        {
            self != Self::Raw
        }
        #[cfg(not(feature = "own-o0-file-buffer-model"))]
        {
            matches!(self, Self::PathValid)
        }
    }
    fn extra(self) -> Option<&'static FunctionSites> {
        match self {
            #[cfg(feature = "own-o0-file-buffer-model")]
            Self::Raw => None,
            Self::PathValid => Some(&sites::PATH_VALID),
            #[cfg(feature = "own-o0-file-buffer-model")]
            Self::Utf8Valid => Some(&sites::UTF8_VALID),
        }
    }
    fn text_count(self) -> usize {
        sites::RAW.len() + usize::from(self.has_tables())
    }
    fn reloc_counts(self) -> (usize, usize, usize) {
        match self {
            #[cfg(feature = "own-o0-file-buffer-model")]
            Self::Raw => (214, 67, 24),
            Self::PathValid => (230, 67, 29),
            #[cfg(feature = "own-o0-file-buffer-model")]
            Self::Utf8Valid => (230, 67, 29),
        }
    }
    fn unwind_extent(self) -> u64 {
        match self {
            #[cfg(feature = "own-o0-file-buffer-model")]
            Self::Raw => 384,
            Self::PathValid => 400,
            #[cfg(feature = "own-o0-file-buffer-model")]
            Self::Utf8Valid => 424,
        }
    }
}

/// Observed fixed runtime correspondence counts. This data is not a
/// certificate of arbitrary runtime semantics or executable admission.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OwnO0RawFileRuntimeCorrespondence {
    pub functions: usize,
    pub relative_text: usize,
    pub absolute_text: usize,
    pub signed_absolute_text: usize,
    pub state_bytes: u64,
    pub files_bytes: u64,
    pub original_string_bytes: usize,
    pub linked_string_bytes: usize,
    pub original_unwind_references: usize,
}

/// Mode001 adds three separate immutable source table roles. Only the
/// original compiler-owned path-valid runtime can produce these facts.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[cfg(feature = "own-o0-file-buffer-model")]
pub struct OwnO0PathValidFileRuntimeCorrespondence {
    pub functions: usize,
    pub relative_text: usize,
    pub absolute_text: usize,
    pub signed_absolute_text: usize,
    pub state_bytes: u64,
    pub files_bytes: u64,
    pub original_string_bytes: usize,
    pub linked_string_bytes: usize,
    pub original_unwind_references: usize,
    pub table_bytes: usize,
    pub linked_rodata_bytes: usize,
    pub alignment_padding_bytes: usize,
}

/// Mode100 adds standalone UTF-8 validation with its own immutable table
/// roles and distinct original text/relocation catalog.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[cfg(feature = "own-o0-file-buffer-model")]
pub struct OwnO0Utf8FileRuntimeCorrespondence {
    pub functions: usize,
    pub relative_text: usize,
    pub absolute_text: usize,
    pub signed_absolute_text: usize,
    pub state_bytes: u64,
    pub files_bytes: u64,
    pub original_string_bytes: usize,
    pub linked_string_bytes: usize,
    pub original_unwind_references: usize,
    pub table_bytes: usize,
    pub linked_rodata_bytes: usize,
    pub alignment_padding_bytes: usize,
}

struct FixedCorrespondence {
    common: OwnO0RawFileRuntimeCorrespondence,
    table_bytes: usize,
    linked_rodata_bytes: usize,
    alignment_padding_bytes: usize,
}

struct Data<'a> {
    name: &'a str,
    section: SectionIndex,
    original: &'a [u8],
}

struct Text<'a> {
    section: SectionIndex,
    original: &'a [u8],
    sites: &'static [Site],
}

struct FixedRuntime<'a> {
    state: Data<'a>,
    files: Data<'a>,
    strings: &'a [u8],
    tables: Vec<Table<'a>>,
    text: BTreeMap<&'static str, Text<'a>>,
}

fn original_data<'a>(
    file: &Elf<'a>,
    suffix: &str,
    len: u64,
    initialized_byte: usize,
) -> R<Data<'a>> {
    let mut found = file.symbols().filter(|s| {
        s.kind() == SymbolKind::Data
            && s.is_definition()
            && s.name().is_ok_and(|n| n.ends_with(suffix))
    });
    let s = found
        .next()
        .ok_or_else(|| err("original private state symbol absent"))?;
    let name = s.name().map_err(|why| why.to_string())?;
    if found.next().is_some() || s.is_global() || s.is_weak() || s.address() != 0 || s.size() != len
    {
        return Err(err("original private state identity differs"));
    }
    let index = s
        .section_index()
        .ok_or_else(|| err("original state section absent"))?;
    let sec = file
        .section_by_index(index)
        .map_err(|why| why.to_string())?;
    let data = sec.data().map_err(|why| why.to_string())?;
    if sec.name() != Ok(format!(".data.{name}").as_str())
        || sec.kind() != SectionKind::Data
        || !elf_flags(sec.flags(), 3)
        || sec.address() != 0
        || sec.align() != 8
        || sec.size() != len
        || data.len() as u64 != len
        || sec.relocations().next().is_some()
        || data
            .iter()
            .enumerate()
            .any(|(i, b)| *b != u8::from(i == initialized_byte))
    {
        return Err(err("original private state extent or initializer differs"));
    }
    Ok(Data {
        name,
        section: index,
        original: data,
    })
}

struct Table<'a> {
    section: SectionIndex,
    original: &'a [u8],
}

const TABLES: [(&str, u64, [u8; 21]); 3] = [
    (
        ".rodata..Lswitch.table.rable_file_path_valid",
        8,
        [
            2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 0, 0, 3,
        ],
    ),
    (
        ".rodata..Lswitch.table.rable_file_path_valid.1",
        1,
        [
            160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 144, 0, 0, 0, 128,
        ],
    ),
    (
        ".rodata..Lswitch.table.rable_file_path_valid.2",
        1,
        [
            191, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 159, 0, 0, 191, 0, 0, 0, 143,
        ],
    ),
];

fn original_tables<'a>(file: &Elf<'a>, mode: Mode) -> R<Vec<Table<'a>>> {
    if !mode.has_tables() {
        return Ok(vec![]);
    }
    let mut tables = Vec::new();
    for (path_name, align, expected) in TABLES {
        let name = match mode {
            Mode::PathValid => path_name.to_owned(),
            #[cfg(feature = "own-o0-file-buffer-model")]
            Mode::Utf8Valid => {
                path_name.replace("rable_file_path_valid", "rable_buffer_utf8_valid")
            }
            #[cfg(feature = "own-o0-file-buffer-model")]
            Mode::Raw => return Err(err("unexpected raw readonly table role")),
        };
        let sec = file
            .section_by_name(&name)
            .ok_or_else(|| err("original fixed path table absent"))?;
        let original = sec.data().map_err(|why| why.to_string())?;
        if sec.kind() != SectionKind::ReadOnlyData
            || !elf_flags(sec.flags(), 2)
            || sec.address() != 0
            || sec.align() != align
            || sec.size() != 21
            || original != expected
            || sec.relocations().next().is_some()
        {
            return Err(err(
                "original fixed path table initializer/identity differs",
            ));
        }
        tables.push(Table {
            section: sec.index(),
            original,
        });
    }
    Ok(tables)
}

fn original_runtime(bytes: &[u8], mode: Mode) -> R<FixedRuntime<'_>> {
    let mut names: BTreeSet<_> = crate::buffer_link::FUNCTIONS.map(|(n, _)| n).into();
    names.extend(crate::buffer_link::FILE_FUNCTIONS.map(|(n, _)| n));
    if let Some(extra) = mode.extra() {
        names.insert(extra.0);
    }
    crate::buffer_link::validate_object(bytes, &BTreeSet::new(), &names)?;
    let file = Elf::parse(bytes).map_err(|why| why.to_string())?;
    if file.kind() != ObjectKind::Relocatable
        || file.architecture() != Architecture::X86_64
        || !file.is_64()
        || !file.is_little_endian()
        || file.dynamic_symbols().next().is_some()
        || file
            .symbols()
            .filter(|s| s.kind() == SymbolKind::Data && s.is_definition())
            .count()
            != 2
        || file
            .symbols()
            .filter(|s| s.kind() == SymbolKind::Text && s.is_definition())
            .count()
            != mode.text_count()
    {
        return Err(err("original raw File object inventory differs"));
    }
    let state = original_data(&file, "STATE", STATE_LEN, 512)?;
    let files = original_data(&file, "FILES", FILES_LEN, 384)?;
    if state.section == files.section {
        return Err(err("original private state sections overlap"));
    }
    let string_section = file
        .section_by_name(".rodata.str1.1")
        .ok_or_else(|| err("original fixed string section absent"))?;
    let strings = string_section.data().map_err(|why| why.to_string())?;
    if !elf_flags(string_section.flags(), 50)
        || string_section.kind() != SectionKind::ReadOnlyString
        || string_section.address() != 0
        || string_section.align() != 1
        || strings != STRINGS
        || string_section.size() != strings.len() as u64
        || string_section.relocations().next().is_some()
    {
        return Err(err("original mergeable string initializer differs"));
    }
    let a_state = section_anchor(&file, state.section)?;
    let a_files = section_anchor(&file, files.section)?;
    let a_strings = section_anchor(&file, string_section.index())?;
    let tables = original_tables(&file, mode)?;
    let table_anchors = tables
        .iter()
        .zip([Anchor::Table0, Anchor::Table1, Anchor::Table2])
        .map(|(table, role)| Ok((section_anchor(&file, table.section)?, role)))
        .collect::<R<Vec<_>>>()?;
    let mut text = BTreeMap::new();
    for &(name, len, expected) in sites::RAW.iter().chain(mode.extra()) {
        let mut found = file.symbols().filter(|s| s.name() == Ok(name));
        let s = found
            .next()
            .ok_or_else(|| err("original raw File function absent"))?;
        let index = s
            .section_index()
            .ok_or_else(|| err("original text section absent"))?;
        let section = file
            .section_by_index(index)
            .map_err(|why| why.to_string())?;
        let original = section.data().map_err(|why| why.to_string())?;
        if found.next().is_some()
            || !s.is_definition()
            || !s.is_global()
            || s.is_weak()
            || s.kind() != SymbolKind::Text
            || s.address() != 0
            || s.size() != len as u64
            || section.kind() != SectionKind::Text
            || !elf_flags(section.flags(), 6)
            || section.name() != Ok(format!(".text.{name}").as_str())
            || section.address() != 0
            || section.size() != len as u64
            || section.align() != 16
            || original.len() != len
        {
            return Err(err("original raw File function/section extent differs"));
        }
        let mut observed = vec![];
        let mut occupied = BTreeSet::new();
        for (off, r) in section.relocations() {
            let at = usize::try_from(off).map_err(|_| err("original relocation offset"))?;
            let end = at
                .checked_add(4)
                .ok_or_else(|| err("original relocation extent"))?;
            let RelocationFlags::Elf { r_type } = r.flags() else {
                return Err(err("unsupported relocation encoding"));
            };
            let RelocationTarget::Symbol(anchor) = r.target() else {
                return Err(err("unbound original relocation anchor"));
            };
            let anchor = if anchor == a_state {
                Anchor::State
            } else if anchor == a_files {
                Anchor::Files
            } else if anchor == a_strings {
                Anchor::Strings
            } else if let Some((_, role)) = table_anchors.iter().find(|(id, _)| *id == anchor) {
                *role
            } else {
                return Err(err("unexpected original fixed File target"));
            };
            if !matches!(r_type, PC32 | ABS32 | ABS32S)
                || r.has_implicit_addend()
                || r.size() != 32
                || bytes_at(original, off, 4)? != [0; 4]
                || !(at..end).all(|n| occupied.insert(n))
                || (anchor == Anchor::Strings && (r_type != ABS32 || !matches!(r.addend(), 0 | 1)))
                || (matches!(anchor, Anchor::Table0 | Anchor::Table1 | Anchor::Table2)
                    && (!mode.has_tables() || r_type != ABS32S || r.addend() != 0))
            {
                return Err(err("unsupported or overlapping raw File relocation"));
            }
            let prior: [u8; 3] = original
                .get(
                    at.checked_sub(3)
                        .ok_or_else(|| err("original relocation prefix"))?..at,
                )
                .ok_or_else(|| err("original relocation prefix"))?
                .try_into()
                .map_err(|_| err("original relocation prefix"))?;
            let next = *original
                .get(end)
                .ok_or_else(|| err("original relocation suffix"))?;
            observed.push((at, r_type, anchor, r.addend(), prior, next));
        }
        observed.sort_by_key(|r| r.0);
        if observed != expected
            || text
                .insert(
                    name,
                    Text {
                        section: index,
                        original,
                        sites: expected,
                    },
                )
                .is_some()
        {
            return Err(err(
                "exact raw File original relocation site/anchor/addend/context catalog differs",
            ));
        }
    }
    if text.keys().copied().collect::<BTreeSet<_>>() != names {
        return Err(err("original raw File closed function names differ"));
    }
    if file
        .section_by_name(".eh_frame")
        .is_none_or(|s| s.size() != mode.unwind_extent())
    {
        return Err(err("original raw File unwind extent differs"));
    }
    let mut data_sections = vec![state.section, files.section, string_section.index()];
    data_sections.extend(tables.iter().map(|t| t.section));
    validate_unwind_and_inventory(
        &file,
        &text.values().map(|t| t.section).collect::<Vec<_>>(),
        &data_sections,
    )?;
    Ok(FixedRuntime {
        state,
        files,
        strings,
        tables,
        text,
    })
}

fn linked_data(
    file: &Elf<'_>,
    image: &[u8],
    loads: &[Load],
    original: &Data<'_>,
    section: SectionIndex,
) -> R<u64> {
    let mut found = file.symbols().filter(|s| s.name() == Ok(original.name));
    let s = found
        .next()
        .ok_or_else(|| err("linked private state absent"))?;
    let address = s.address();
    if found.next().is_some()
        || !s.is_definition()
        || s.kind() != SymbolKind::Data
        || s.is_global()
        || s.is_weak()
        || s.size() != original.original.len() as u64
        || !address.is_multiple_of(8)
        || s.section_index() != Some(section)
    {
        return Err(err("linked private state symbol identity differs"));
    }
    let sec = file
        .section_by_index(section)
        .map_err(|why| why.to_string())?;
    if sec
        .data_range(address, s.size())
        .map_err(|why| why.to_string())?
        != Some(original.original)
        || mapped(image, loads, address, s.size(), 6)? != original.original
    {
        return Err(err("linked private state bytes differ"));
    }
    Ok(address)
}

fn relocation_word(kind: u32, anchor: u64, addend: i64, place: u64) -> R<[u8; 4]> {
    let value = i128::from(anchor) + i128::from(addend);
    match kind {
        PC32 => i32::try_from(value - i128::from(place))
            .map(i32::to_le_bytes)
            .map_err(|_| err("PC32 field overflow")),
        ABS32 => u32::try_from(value)
            .map(u32::to_le_bytes)
            .map_err(|_| err("absolute32 field overflow")),
        ABS32S => i32::try_from(value)
            .map(i32::to_le_bytes)
            .map_err(|_| err("signed absolute32 field overflow")),
        _ => Err(err("unsupported raw File relocation")),
    }
}

struct ReadOnlyBinding {
    empty: u64,
    nonempty: u64,
    strings_len: usize,
    table_bases: [Option<u64>; 3],
    table_bytes: usize,
    alignment_padding_bytes: usize,
}

// Original mergeable strings are independently bound by byte identity.
// Modes001/100 additionally requires a closed composition of the three exact
// original readonly tables; only the compiler-owned original order,
// alignments and zero padding, no arbitrary relocation-supplied pointer.
fn bind_readonly(
    mode: Mode,
    raw: &FixedRuntime<'_>,
    base: u64,
    string_data: &[u8],
) -> R<ReadOnlyBinding> {
    if !mode.has_tables() {
        let (empty, nonempty) = if string_data == raw.strings {
            (
                base,
                base.checked_add(1)
                    .ok_or_else(|| err("nonempty string offset"))?,
            )
        } else if string_data == &raw.strings[1..] {
            (
                base.checked_add(string_data.len() as u64 - 1)
                    .ok_or_else(|| err("merged empty string offset"))?,
                base,
            )
        } else {
            return Err(err("linked fixed string initializer differs"));
        };
        return Ok(ReadOnlyBinding {
            empty,
            nonempty,
            strings_len: string_data.len(),
            table_bases: [None; 3],
            table_bytes: 0,
            alignment_padding_bytes: 0,
        });
    }
    let (empty_offset, nonempty_offset, strings_len) = if string_data.starts_with(raw.strings) {
        (0, 1, raw.strings.len())
    } else if string_data.starts_with(&raw.strings[1..]) {
        (raw.strings.len() - 2, 0, raw.strings.len() - 1)
    } else {
        return Err(err("linked path-valid string initializer differs"));
    };
    let mut end = strings_len;
    let mut padding = 0;
    let mut table_bases = [None; 3];
    for (i, (table, (_, align, _))) in raw.tables.iter().zip(TABLES).enumerate() {
        let align = usize::try_from(align).map_err(|_| err("path table alignment"))?;
        let start = end
            .checked_next_multiple_of(align)
            .ok_or_else(|| err("path table alignment overflow"))?;
        let stop = start
            .checked_add(table.original.len())
            .ok_or_else(|| err("path table extent overflow"))?;
        let address = base
            .checked_add(start as u64)
            .ok_or_else(|| err("path table address overflow"))?;
        if !address.is_multiple_of(align as u64)
            || string_data
                .get(end..start)
                .is_none_or(|gap| gap.iter().any(|b| *b != 0))
            || string_data.get(start..stop) != Some(table.original)
        {
            return Err(err("linked original path table bytes/order/padding differ"));
        }
        table_bases[i] = Some(address);
        padding += start - end;
        end = stop;
    }
    if raw.tables.len() != 3 || end != string_data.len() || table_bases.iter().any(Option::is_none)
    {
        return Err(err("linked path-valid readonly inventory differs"));
    }
    Ok(ReadOnlyBinding {
        empty: base
            .checked_add(empty_offset as u64)
            .ok_or_else(|| err("empty string offset"))?,
        nonempty: base
            .checked_add(nonempty_offset as u64)
            .ok_or_else(|| err("nonempty string offset"))?,
        strings_len,
        table_bases,
        table_bytes: raw.tables.iter().map(|t| t.original.len()).sum(),
        alignment_padding_bytes: padding,
    })
}

/// Only the existing exact compiler-created mode000 object, independently
/// checked closed original site catalog and retained linked image.
#[cfg(feature = "own-o0-file-buffer-model")]
pub(super) fn bind_raw_file_runtime(
    runtime: &[u8],
    image: &[u8],
) -> R<OwnO0RawFileRuntimeCorrespondence> {
    Ok(bind_fixed_file_runtime(runtime, image, Mode::Raw, None)?.common)
}

/// Separate explicit compiler-created mode001 object only. No raw fallback.
#[cfg(feature = "own-o0-file-buffer-model")]
pub(super) fn bind_path_valid_file_runtime(
    runtime: &[u8],
    image: &[u8],
) -> R<OwnO0PathValidFileRuntimeCorrespondence> {
    let facts = bind_fixed_file_runtime(runtime, image, Mode::PathValid, None)?;
    let r = facts.common;
    Ok(OwnO0PathValidFileRuntimeCorrespondence {
        functions: r.functions,
        relative_text: r.relative_text,
        absolute_text: r.absolute_text,
        signed_absolute_text: r.signed_absolute_text,
        state_bytes: r.state_bytes,
        files_bytes: r.files_bytes,
        original_string_bytes: r.original_string_bytes,
        linked_string_bytes: r.linked_string_bytes,
        original_unwind_references: r.original_unwind_references,
        table_bytes: facts.table_bytes,
        linked_rodata_bytes: facts.linked_rodata_bytes,
        alignment_padding_bytes: facts.alignment_padding_bytes,
    })
}

/// Exact joint-feature regression: the ordinary mode001 caller envelope
/// must still reject a Prefix image, despite the identical runtime provider.
#[cfg(all(
    test,
    feature = "own-o0-prefix-model",
    feature = "own-o0-file-buffer-model"
))]
pub(crate) fn ordinary_path_valid_rejects_prefix_image(runtime: &[u8], image: &[u8]) -> bool {
    bind_path_valid_file_runtime(runtime, image).is_err()
}

/// Separate explicit compiler-created mode100 object only. No raw fallback.
#[cfg(feature = "own-o0-file-buffer-model")]
pub(super) fn bind_utf8_file_runtime(
    runtime: &[u8],
    image: &[u8],
) -> R<OwnO0Utf8FileRuntimeCorrespondence> {
    let facts = bind_fixed_file_runtime(runtime, image, Mode::Utf8Valid, None)?;
    let r = facts.common;
    Ok(OwnO0Utf8FileRuntimeCorrespondence {
        functions: r.functions,
        relative_text: r.relative_text,
        absolute_text: r.absolute_text,
        signed_absolute_text: r.signed_absolute_text,
        state_bytes: r.state_bytes,
        files_bytes: r.files_bytes,
        original_string_bytes: r.original_string_bytes,
        linked_string_bytes: r.linked_string_bytes,
        original_unwind_references: r.original_unwind_references,
        table_bytes: facts.table_bytes,
        linked_rodata_bytes: facts.linked_rodata_bytes,
        alignment_padding_bytes: facts.alignment_padding_bytes,
    })
}

// A closed companion definition catalog is constructible only by the sealed
// Prefix adapter below. None preserves the exact original FileBuffer inventory.
struct PrefixCompanionCatalog {
    definitions: BTreeMap<String, bool>,
}

/// Separate mode001 Prefix runtime facts, never ordinary FileBuffer build
/// authority, arbitrary external runtime scope or full unwind proof.
#[cfg(feature = "own-o0-prefix-model")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OwnO0FilePrefixRuntimeCorrespondence {
    pub runtime_functions: usize,
    pub relative_text: usize,
    pub absolute_text: usize,
    pub signed_absolute_text: usize,
    pub state_bytes: u64,
    pub files_bytes: u64,
    pub original_string_bytes: usize,
    pub linked_string_bytes: usize,
    pub original_unwind_references: usize,
    pub table_bytes: usize,
    pub linked_rodata_bytes: usize,
    pub alignment_padding_bytes: usize,
    pub caller_relocations: usize,
    pub companion_functions: usize,
    pub companion_relocations: usize,
}

#[cfg(feature = "own-o0-prefix-model")]
pub(crate) fn bind_prefix_file_runtime(
    proof: &rable_logic::file_prefix_composite::VerifiedFilePrefixComposite,
    caller: &super::file_prefix_reloc::CallerPart<'_>,
    helper: &super::file_prefix_companion::Candidate<'_>,
    runtime: &[u8],
    image: &[u8],
) -> R<OwnO0FilePrefixRuntimeCorrespondence> {
    // All normal report/artifact checks enter here with fresh proof and
    // original-object validation; no prepared authority survives a call.
    PreparedPrefixRuntime::new(proof, caller, helper, runtime)?.bind_image(image)
}

/// Invariant original evidence for one operation. Keeps the exact originals
/// immutably borrowed, including caller and companion proof identities. A
/// per-image check must still derive and compare all linked facts anew.
#[cfg(feature = "own-o0-prefix-model")]
pub(crate) struct PreparedPrefixRuntime<'a, 'p> {
    _proof: &'p rable_logic::file_prefix_composite::VerifiedFilePrefixComposite,
    _caller: &'a super::file_prefix_reloc::CallerPart<'p>,
    helper: super::file_prefix_companion::PreparedCompanion<'a, 'p>,
    raw: FixedRuntime<'a>,
    captures: Vec<crate::file_prefix_common::TextBinding>,
    catalog: PrefixCompanionCatalog,
    caller_relocations: usize,
    companion_relocations: usize,
}

#[cfg(feature = "own-o0-prefix-model")]
impl<'a, 'p> PreparedPrefixRuntime<'a, 'p> {
    pub(crate) fn new(
        proof: &'p rable_logic::file_prefix_composite::VerifiedFilePrefixComposite,
        caller: &'a super::file_prefix_reloc::CallerPart<'p>,
        helper: &'a super::file_prefix_companion::Candidate<'p>,
        runtime: &'a [u8],
    ) -> R<Self> {
        use crate::file_prefix_common::{capture_text, check};
        check(proof)?;
        caller.recheck()?;
        let checked_helper = helper.prepare_linked_image(proof)?;
        let abi = proof.private_abi()?;
        if !std::ptr::eq(caller.proof(), proof)
            || caller.selected() != helper.selected()
            || helper.selected() != abi.wrapper_index()
            || abi.wrapper_index() == abi.helper_index()
        {
            return Err(err("exact original Prefix caller/companion proof differs"));
        }
        let captures = capture_text(
            caller.object(),
            &[("rable_main".to_owned(), true)].into(),
            &caller
                .imports()
                .iter()
                .map(|name| (*name).to_owned())
                .collect(),
        )?;
        let object = Elf::parse(helper.object()).map_err(|why| why.to_string())?;
        let mut definitions = BTreeMap::new();
        for s in object
            .symbols()
            .filter(|s| s.is_definition() && s.kind() == SymbolKind::Text)
        {
            if s.is_weak()
                || s.size() == 0
                || definitions
                    .insert(
                        s.name().map_err(|why| why.to_string())?.to_owned(),
                        s.is_global(),
                    )
                    .is_some()
            {
                return Err(err("exact original Prefix companion definition differs"));
            }
        }
        let expected = [
            ("rable_entry_scalar".to_owned(), true),
            (format!("rable_fn_{}", abi.wrapper_index()), false),
            (format!("rable_fn_{}", abi.helper_index()), false),
        ]
        .into();
        let companion_relocations = object
            .sections()
            .map(|s| s.relocations().count())
            .sum::<usize>();
        if definitions != expected || companion_relocations != 2 {
            return Err(err("exact sealed Prefix companion closure differs"));
        }
        let original_caller = Elf::parse(caller.object()).map_err(|why| why.to_string())?;
        let caller_relocations = original_caller
            .sections()
            .map(|s| s.relocations().count())
            .sum();
        let catalog = PrefixCompanionCatalog { definitions };
        let raw = original_runtime(runtime, Mode::PathValid)?;
        Ok(Self {
            _proof: proof,
            _caller: caller,
            helper: checked_helper,
            raw,
            captures,
            catalog,
            caller_relocations,
            companion_relocations,
        })
    }

    pub(crate) fn bind_image(&self, image: &[u8]) -> R<OwnO0FilePrefixRuntimeCorrespondence> {
        crate::file_prefix_common::bind_text(image, &self.captures)?;
        self.helper.audit_linked_image(image)?;
        // Existing independently measured mode001 original text/data/readonly
        // relocation catalog. The only extra linked functions are the sealed
        // exact companion definitions, each checked above and mapped below.
        let facts =
            bind_original_runtime_to_image(&self.raw, image, Mode::PathValid, Some(&self.catalog))?;
        let r = facts.common;
        Ok(OwnO0FilePrefixRuntimeCorrespondence {
            runtime_functions: r.functions,
            relative_text: r.relative_text,
            absolute_text: r.absolute_text,
            signed_absolute_text: r.signed_absolute_text,
            state_bytes: r.state_bytes,
            files_bytes: r.files_bytes,
            original_string_bytes: r.original_string_bytes,
            linked_string_bytes: r.linked_string_bytes,
            original_unwind_references: r.original_unwind_references,
            table_bytes: facts.table_bytes,
            linked_rodata_bytes: facts.linked_rodata_bytes,
            alignment_padding_bytes: facts.alignment_padding_bytes,
            caller_relocations: self.caller_relocations,
            companion_functions: self.catalog.definitions.len(),
            companion_relocations: self.companion_relocations,
        })
    }
}

#[cfg(feature = "own-o0-file-buffer-model")]
fn bind_fixed_file_runtime(
    runtime: &[u8],
    image: &[u8],
    mode: Mode,
    companion: Option<&PrefixCompanionCatalog>,
) -> R<FixedCorrespondence> {
    // Unchanged ordinary FileBuffer path: always fresh original validation.
    let raw = original_runtime(runtime, mode)?;
    bind_original_runtime_to_image(&raw, image, mode, companion)
}

fn bind_original_runtime_to_image(
    raw: &FixedRuntime<'_>,
    image: &[u8],
    mode: Mode,
    companion: Option<&PrefixCompanionCatalog>,
) -> R<FixedCorrespondence> {
    if companion.is_some() && mode != Mode::PathValid {
        return Err(err("Prefix companion requires exact mode001 runtime"));
    }
    bind_startup(image)?;
    let file = Elf::parse(image).map_err(|why| why.to_string())?;
    let loads = loads(image)?;
    if file
        .symbols()
        .filter(|s| s.is_definition() && s.kind() == SymbolKind::Data)
        .count()
        != 2
    {
        return Err(err("linked private data definition inventory differs"));
    }
    let writable = loads
        .iter()
        .find(|r| r.flags == 6)
        .ok_or_else(|| err("writable load absent"))?;
    let data = file
        .section_by_name(".data")
        .ok_or_else(|| err("linked raw data absent"))?;
    if data.kind() != SectionKind::Data
        || !elf_flags(data.flags(), 3)
        || data.size() != STATE_LEN + FILES_LEN
        || data.address() != writable.address
        || data.size() != writable.file_size
        || data.size() != writable.end - writable.address
        || mapped(image, &loads, data.address(), data.size(), 6)?
            != data.data().map_err(|why| why.to_string())?
    {
        return Err(err("raw File writable extent/permissions differ"));
    }
    let state = linked_data(&file, image, &loads, &raw.state, data.index())?;
    let files = linked_data(&file, image, &loads, &raw.files, data.index())?;
    if !((state == data.address() && state.checked_add(STATE_LEN) == Some(files))
        || (files == data.address() && files.checked_add(FILES_LEN) == Some(state)))
    {
        return Err(err(
            "linked STATE/FILES do not exactly partition writable data",
        ));
    }
    let strings = file
        .section_by_name(".rodata")
        .ok_or_else(|| err("linked string data absent"))?;
    let string_data = strings.data().map_err(|why| why.to_string())?;
    let valid_rodata_shape = if mode.has_tables() {
        elf_flags(strings.flags(), 2)
            && strings.kind() == SectionKind::ReadOnlyData
            && strings.align() == 8
            && strings.address().is_multiple_of(8)
    } else {
        matches!(strings.flags(), SectionFlags::Elf { sh_flags: 2 | 50 })
            && matches!(
                strings.kind(),
                SectionKind::ReadOnlyData | SectionKind::ReadOnlyString
            )
            && strings.align() == 1
    };
    if !valid_rodata_shape
        || strings.size() != string_data.len() as u64
        || mapped(image, &loads, strings.address(), strings.size(), 4)? != string_data
    {
        return Err(err("linked fixed string/table permissions/extent differ"));
    }
    let readonly = bind_readonly(mode, raw, strings.address(), string_data)?;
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
    let mut seen = BTreeSet::new();
    let mut ranges = vec![];
    let mut facts = OwnO0RawFileRuntimeCorrespondence {
        functions: 0,
        relative_text: 0,
        absolute_text: 0,
        signed_absolute_text: 0,
        state_bytes: STATE_LEN,
        files_bytes: FILES_LEN,
        original_string_bytes: raw.strings.len(),
        linked_string_bytes: readonly.strings_len,
        original_unwind_references: raw.text.len(),
    };
    for s in file
        .symbols()
        .filter(|s| s.is_definition() && s.kind() == SymbolKind::Text)
    {
        let name = s.name().map_err(|why| why.to_string())?;
        let address = s.address();
        let end = address
            .checked_add(s.size())
            .ok_or_else(|| err("linked function extent"))?;
        let companion_scope = companion.and_then(|catalog| catalog.definitions.get(name));
        if !seen.insert(name)
            || s.is_global() != companion_scope.copied().unwrap_or(true)
            || s.is_weak()
            || s.size() == 0
            || s.section_index() != Some(text.index())
            || ranges.iter().any(|&(a, b)| address < b && a < end)
        {
            return Err(err("linked raw File function identity/overlap differs"));
        }
        ranges.push((address, end));
        let body = text
            .data_range(address, s.size())
            .map_err(|why| why.to_string())?
            .ok_or_else(|| err("linked raw File body absent"))?;
        if mapped(image, &loads, address, s.size(), 5)? != body {
            return Err(err("linked raw File body mapping differs"));
        }
        if let Some(t) = raw.text.get(name) {
            if body.len() != t.original.len() {
                return Err(err("linked runtime function extent differs"));
            }
            let mut expected = t.original.to_vec();
            for &(at, kind, role, addend, _, _) in t.sites {
                let (base, delta) = match role {
                    Anchor::State => (state, addend),
                    Anchor::Files => (files, addend),
                    Anchor::Strings => match addend {
                        0 => (readonly.empty, 0),
                        1 => (readonly.nonempty, 0),
                        _ => return Err(err("original string role differs")),
                    },
                    Anchor::Table0 | Anchor::Table1 | Anchor::Table2 => {
                        let index = match role {
                            Anchor::Table0 => 0,
                            Anchor::Table1 => 1,
                            Anchor::Table2 => 2,
                            _ => unreachable!(),
                        };
                        if kind != ABS32S || addend != 0 {
                            return Err(err("original path table relocation differs"));
                        }
                        (
                            readonly.table_bases[index]
                                .ok_or_else(|| err("linked path table base absent"))?,
                            0,
                        )
                    }
                };
                let place = address
                    .checked_add(at as u64)
                    .ok_or_else(|| err("linked relocation place overflow"))?;
                expected[at..at + 4].copy_from_slice(&relocation_word(kind, base, delta, place)?);
                match kind {
                    PC32 => facts.relative_text += 1,
                    ABS32 => facts.absolute_text += 1,
                    ABS32S => facts.signed_absolute_text += 1,
                    _ => return Err(err("unsupported linked relocation")),
                }
            }
            if body != expected {
                return Err(err(
                    "linked raw File runtime bytes differ outside exact relocation correspondence",
                ));
            }
            facts.functions += 1;
        } else if name != "_start" && name != "rable_main" && companion_scope.is_none() {
            return Err(err("unexpected linked raw File executable function"));
        }
    }
    if facts.functions != raw.text.len()
        || !seen.contains("_start")
        || !seen.contains("rable_main")
        || companion.is_some_and(|catalog| {
            catalog
                .definitions
                .keys()
                .any(|name| !seen.contains(name.as_str()))
                || catalog.definitions.keys().any(|name| {
                    raw.text.contains_key(name.as_str()) || name == "_start" || name == "rable_main"
                })
                || seen.len() != raw.text.len() + 2 + catalog.definitions.len()
        })
        || (
            facts.relative_text,
            facts.absolute_text,
            facts.signed_absolute_text,
        ) != mode.reloc_counts()
    {
        return Err(err(
            "linked raw File runtime/startup/caller inventory differs",
        ));
    }
    let unwind = file
        .section_by_name(".eh_frame")
        .ok_or_else(|| err("linked unwind absent"))?;
    if !elf_flags(unwind.flags(), 2)
        || unwind.size() == 0
        || mapped(image, &loads, unwind.address(), unwind.size(), 4)?
            != unwind.data().map_err(|why| why.to_string())?
    {
        return Err(err("linked unwind metadata is not read-only data"));
    }
    if companion.is_some() {
        // Measured Prefix envelope: headers R, complete text RX, existing
        // merged tables/strings and unwind R, exact state/files RW. No
        // additional load or allocated section. Do not equate unwind extent
        // with a complete CIE/FDE relocation certificate.
        let ro_end = unwind
            .address()
            .checked_add(unwind.size())
            .ok_or_else(|| err("Prefix readonly extent overflow"))?;
        let ro_len = ro_end
            .checked_sub(strings.address())
            .ok_or_else(|| err("Prefix readonly ordering"))?;
        let (ro_off, _) = strings
            .file_range()
            .ok_or_else(|| err("Prefix readonly file extent"))?;
        let (unwind_off, _) = unwind
            .file_range()
            .ok_or_else(|| err("Prefix unwind file extent"))?;
        let readonly_loads = loads.iter().filter(|r| r.flags == 4).collect::<Vec<_>>();
        let headers = super::fixed_runtime_image::scalar(image, 32, 8)?
            .checked_add(
                super::fixed_runtime_image::scalar(image, 54, 2)?
                    * super::fixed_runtime_image::scalar(image, 56, 2)?,
            )
            .ok_or_else(|| err("Prefix header extent overflow"))?;
        let ro = readonly_loads
            .iter()
            .filter(|r| r.address == strings.address())
            .copied()
            .collect::<Vec<_>>();
        if loads.len() != 4
            || readonly_loads.len() != 2
            || unwind.size() != 400
            || readonly.strings_len != 14
            || readonly.table_bytes != 63
            || readonly.alignment_padding_bytes != 2
            || string_data.len() != 79
            || unwind.address()
                != strings
                    .address()
                    .checked_add(strings.size())
                    .and_then(|a| a.checked_add(7))
                    .map(|a| a & !7)
                    .ok_or_else(|| err("Prefix unwind alignment"))?
            || unwind_off.checked_sub(ro_off) != unwind.address().checked_sub(strings.address())
            || !matches!(ro.as_slice(), [r] if r.offset == ro_off && r.end == ro_end && r.file_size == ro_len)
            || readonly_loads
                .iter()
                .filter(|r| {
                    r.offset == 0
                        && r.file_size == headers
                        && r.end.checked_sub(r.address) == Some(headers)
                })
                .count()
                != 1
        {
            return Err(err("measured Prefix linked load envelope differs"));
        }
    }
    for sec in file.sections() {
        if let SectionFlags::Elf { sh_flags } = sec.flags()
            && sh_flags & 2 != 0
            && sec.size() != 0
            && ![data.index(), strings.index(), unwind.index(), text.index()].contains(&sec.index())
        {
            return Err(err("unexpected linked raw File allocated section"));
        }
    }
    Ok(FixedCorrespondence {
        common: facts,
        table_bytes: readonly.table_bytes,
        linked_rodata_bytes: string_data.len(),
        alignment_padding_bytes: readonly.alignment_padding_bytes,
    })
}
