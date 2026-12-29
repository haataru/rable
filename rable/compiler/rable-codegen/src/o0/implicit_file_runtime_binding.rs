//! Exact original raw FileBuffer runtime correspondence. Only the
//! compiler-owned (utf8=false, bulk=false, path_valid=false) mode is
//! admitted; observed optional modes have no authority here. No runtime
//! byte selection, user path, execution or artifact publication API.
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
    format!("own O0 fixed raw File runtime correspondence: {reason}")
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Anchor {
    State,
    Files,
    Strings,
}
type Site = (usize, u32, Anchor, i64, [u8; 3], u8);
type FunctionSites = (&'static str, usize, &'static [Site]);
#[path = "implicit_file_raw_sites.rs"]
mod sites;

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

struct RawRuntime<'a> {
    state: Data<'a>,
    files: Data<'a>,
    strings: &'a [u8],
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

fn original_runtime(bytes: &[u8]) -> R<RawRuntime<'_>> {
    let mut names: BTreeSet<_> = crate::buffer_link::FUNCTIONS.map(|(n, _)| n).into();
    names.extend(crate::buffer_link::FILE_FUNCTIONS.map(|(n, _)| n));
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
            != sites::RAW.len()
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
    let mut text = BTreeMap::new();
    for &(name, len, expected) in sites::RAW {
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
            } else {
                return Err(err("unexpected original raw File target"));
            };
            if !matches!(r_type, PC32 | ABS32 | ABS32S)
                || r.has_implicit_addend()
                || r.size() != 32
                || bytes_at(original, off, 4)? != [0; 4]
                || !(at..end).all(|n| occupied.insert(n))
                || (anchor == Anchor::Strings && (r_type != ABS32 || !matches!(r.addend(), 0 | 1)))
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
        .is_none_or(|s| s.size() != 384)
    {
        return Err(err("original raw File unwind extent differs"));
    }
    validate_unwind_and_inventory(
        &file,
        &text.values().map(|t| t.section).collect::<Vec<_>>(),
        &[state.section, files.section, string_section.index()],
    )?;
    Ok(RawRuntime {
        state,
        files,
        strings,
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

/// Only the existing exact compiler-created mode000 object, independently
/// checked closed original site catalog and retained linked image.
pub(super) fn bind_raw_file_runtime(
    runtime: &[u8],
    image: &[u8],
) -> R<OwnO0RawFileRuntimeCorrespondence> {
    let raw = original_runtime(runtime)?;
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
    if !matches!(strings.flags(), SectionFlags::Elf { sh_flags: 2 | 50 })
        || !matches!(
            strings.kind(),
            SectionKind::ReadOnlyData | SectionKind::ReadOnlyString
        )
        || strings.size() != string_data.len() as u64
        || strings.align() != 1
        || mapped(image, &loads, strings.address(), strings.size(), 4)? != string_data
    {
        return Err(err("linked raw string permissions/extent differ"));
    }
    // ELF SHF_MERGE|SHF_STRINGS may coalesce the original empty string
    // into the trailing NUL of the nonempty one. Admit only the exact
    // byte layouts and separately derive each original string address;
    // a generic section-base plus addend would be incorrect when merged.
    let (empty, nonempty) = if string_data == raw.strings {
        (
            strings.address(),
            strings
                .address()
                .checked_add(1)
                .ok_or_else(|| err("nonempty string offset"))?,
        )
    } else if string_data == &raw.strings[1..] {
        (
            strings
                .address()
                .checked_add(strings.size() - 1)
                .ok_or_else(|| err("merged empty string offset"))?,
            strings.address(),
        )
    } else {
        return Err(err("linked fixed string initializer differs"));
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
        linked_string_bytes: string_data.len(),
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
        if !seen.insert(name)
            || !s.is_global()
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
                        0 => (empty, 0),
                        1 => (nonempty, 0),
                        _ => return Err(err("original string role differs")),
                    },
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
        } else if name != "_start" && name != "rable_main" {
            return Err(err("unexpected linked raw File executable function"));
        }
    }
    if facts.functions != raw.text.len()
        || !seen.contains("_start")
        || !seen.contains("rable_main")
        || (
            facts.relative_text,
            facts.absolute_text,
            facts.signed_absolute_text,
        ) != (214, 67, 24)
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
    for sec in file.sections() {
        if let SectionFlags::Elf { sh_flags } = sec.flags()
            && sh_flags & 2 != 0
            && sec.size() != 0
            && ![data.index(), strings.index(), unwind.index(), text.index()].contains(&sec.index())
        {
            return Err(err("unexpected linked raw File allocated section"));
        }
    }
    Ok(facts)
}
