//! Original compiler-owned LegacyMap runtime correspondence, selected by
//! the already sealed minimum-tier source proof. Slots8 reuses the unchanged
//! original typed Map8 runtime correspondence (same support object only).
//! Each wider tier uses its own independently measured relocation catalog,
//! complete linked text reconstruction, exact initializer/marker and load
//! correspondence. No artifact or native/publication authority.
use super::{
    fixed_runtime_image::{
        Load, bind_startup_for, elf_flags, loads, mapped, scalar, section_anchor,
        validate_unwind_and_inventory,
    },
    typed_heap_map_runtime_binding::bind_typed_map_runtime,
    wide_map_abi::Proof,
    wide_map_reloc::WideMapObject,
};
use crate::buffer_link::{HeapMapRuntimeTier as Tier, validate_tier_heap_runtime};
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationEncoding,
    RelocationFlags, RelocationKind, RelocationTarget, SectionIndex, SectionKind, SymbolFlags,
    SymbolIndex, SymbolKind, SymbolScope, read::elf::ElfFile64,
};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
type Elf<'a> = ElfFile64<'a, object_reader::Endianness>;
const PC32: u32 = 2;
const ABS32: u32 = 10;
const STATE: &str = "rable_map_state";
const STATE_LEN: u64 = 520;
const STATE_NEXT: usize = 512;
const MARKER: &str = "rable_map_tier";
const FILE_NAME: &str = "runtime.62c108974cf827e7-cgu.0";
type Site = (u64, u32, i64, &'static [u8]);
type FunctionSites = (&'static str, u64, &'static [Site]);
#[derive(Clone, Copy)]
struct Catalog {
    marker: u64,
    functions: &'static [FunctionSites],
    unwind: &'static [u8],
    unwind_fields: &'static [(u64, &'static str)],
    linked_unwind: u64,
}
#[path = "legacy_heap_map_runtime_sites.rs"]
mod sites;

fn err(reason: &str) -> String {
    format!("own O0 original LegacyMap runtime correspondence: {reason}")
}

fn catalog(tier: Tier) -> Option<Catalog> {
    match tier {
        Tier::Slots8 => None,
        Tier::Slots16 => Some(sites::TIER16),
        Tier::Slots64 => Some(sites::TIER64),
        Tier::Slots256 => Some(sites::TIER256),
        Tier::Slots4096 => Some(sites::TIER4096),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct RuntimeCorrespondence {
    pub(super) marker: Option<u64>,
    pub(super) functions: usize,
    pub(super) relative: usize,
    pub(super) absolute: usize,
    pub(super) state_bytes: u64,
    pub(super) unwind_relocations: usize,
}
impl RuntimeCorrespondence {
    fn expected(marker: Option<u64>) -> Self {
        Self {
            marker,
            functions: 6,
            relative: 98,
            absolute: 96,
            state_bytes: STATE_LEN,
            unwind_relocations: 6,
        }
    }
}

#[derive(Debug)]
struct Text<'a> {
    section: SectionIndex,
    original: &'a [u8],
    sites: &'static [Site],
}
#[derive(Debug)]
struct Runtime<'a> {
    state: &'a [u8],
    marker: &'a [u8],
    text: BTreeMap<&'static str, Text<'a>>,
}

// Independent state effective-address interpretation for the only measured
// text relocation contexts. This check is additional to exact catalog
// offset, addend and context equality: a legal state slot at a different
// original site cannot substitute for the measured source object.
fn state_field(original: &[u8], off: usize, kind: u32, a: i64) -> Option<i64> {
    let end = off.checked_add(4)?;
    let preceding = original.get(off.checked_sub(3)?..off);
    let slot = |n: i64| (0..=480).contains(&n) && n.rem_euclid(32) == 0;
    match (kind, preceding) {
        (PC32, Some([0x48, 0x83, 0x3d])) if original.get(end) == Some(&0) => {
            a.checked_add(5).filter(|n| slot(*n))
        }
        (PC32, Some([0x48, 0x39, 0x3d])) => a.checked_add(4).filter(|n| slot(*n)),
        (PC32, Some([0x48, 0x8b, 0x0d] | [0x48, 0xff, 0x05])) => {
            a.checked_add(4).filter(|&n| n == STATE_NEXT as i64)
        }
        (ABS32, _)
            if matches!(
                original.get(off.checked_sub(1)?),
                Some(&0xb8) | Some(&0xb9) | Some(&0xba)
            ) || original.get(off.checked_sub(2)?..off) == Some(&[0x41, 0xbc]) =>
        {
            Some(a).filter(|n| slot(*n))
        }
        _ => None,
    }
}

fn object_data<'a>(
    file: &Elf<'a>,
    name: &str,
    section_name: &str,
    len: u64,
    kind: SectionKind,
    flags: u64,
) -> R<(&'a [u8], SectionIndex, SymbolIndex)> {
    let mut syms = file.symbols().filter(|s| s.name() == Ok(name));
    let s = syms
        .next()
        .ok_or_else(|| err("original data symbol absent"))?;
    if syms.next().is_some()
        || !s.is_definition()
        || !s.is_global()
        || s.is_weak()
        || s.scope() != SymbolScope::Dynamic
        || s.kind() != SymbolKind::Data
        || s.flags()
            != (SymbolFlags::Elf {
                st_info: 17,
                st_other: 0,
            })
        || s.address() != 0
        || s.size() != len
    {
        return Err(err("original exact data symbol identity differs"));
    }
    let index = s
        .section_index()
        .ok_or_else(|| err("original data section absent"))?;
    let sec = file
        .section_by_index(index)
        .map_err(|why| why.to_string())?;
    let data = sec.data().map_err(|why| why.to_string())?;
    if sec.name() != Ok(section_name)
        || sec.kind() != kind
        || !elf_flags(sec.flags(), flags)
        || sec.address() != 0
        || sec.size() != len
        || sec.align() != 8
        || sec.relocations().next().is_some()
        || data.len() as u64 != len
    {
        return Err(err("original exact data section differs"));
    }
    Ok((data, index, s.index()))
}

fn check_original_inventory(file: &Elf<'_>, c: Catalog) -> R<()> {
    let mut expected = BTreeSet::from([
        ".strtab".to_owned(),
        ".text".to_owned(),
        ".data.rable_map_state".to_owned(),
        ".rodata.rable_map_tier".to_owned(),
        ".comment".to_owned(),
        ".note.GNU-stack".to_owned(),
        ".eh_frame".to_owned(),
        ".rela.eh_frame".to_owned(),
        ".symtab".to_owned(),
    ]);
    for &(name, _, _) in c.functions {
        expected.insert(format!(".text.{name}"));
        expected.insert(format!(".rela.text.{name}"));
    }
    let mut actual = BTreeSet::new();
    for sec in file.sections() {
        let name = sec.name().map_err(|why| why.to_string())?;
        if !actual.insert(name.to_owned()) {
            return Err(err("duplicate original section name"));
        }
    }
    if expected != actual || actual.len() != 21 || file.symbols().count() != 15 {
        return Err(err(
            "original wider object section/symbol inventory differs",
        ));
    }
    let mut names = BTreeSet::new();
    let mut anchors = 0;
    let mut files = 0;
    for sym in file.symbols() {
        match sym.kind() {
            SymbolKind::Section => {
                if sym.scope() != SymbolScope::Compilation
                    || sym.flags()
                        != (SymbolFlags::Elf {
                            st_info: 3,
                            st_other: 0,
                        })
                {
                    return Err(err("original section anchor scope differs"));
                }
                anchors += 1;
            }
            SymbolKind::File => {
                if sym.name() != Ok(FILE_NAME)
                    || sym.scope() != SymbolScope::Compilation
                    || sym.flags()
                        != (SymbolFlags::Elf {
                            st_info: 4,
                            st_other: 0,
                        })
                    || sym.address() != 0
                    || sym.size() != 0
                {
                    return Err(err("original trusted producer file symbol differs"));
                }
                files += 1;
            }
            SymbolKind::Text | SymbolKind::Data if sym.is_definition() => {
                if !names.insert(sym.name().map_err(|why| why.to_string())?) {
                    return Err(err("duplicate original definition"));
                }
            }
            _ => return Err(err("unexpected original symbol kind/scope")),
        }
    }
    if anchors != 6
        || files != 1
        || names
            != c.functions
                .iter()
                .map(|r| r.0)
                .chain([STATE, MARKER])
                .collect::<BTreeSet<_>>()
    {
        return Err(err("original exact definition/scope inventory differs"));
    }
    Ok(())
}

fn original_runtime(bytes: &[u8], tier: Tier, c: Catalog) -> R<Runtime<'_>> {
    validate_tier_heap_runtime(bytes, tier)?;
    let file = Elf::parse(bytes).map_err(|why| why.to_string())?;
    if file.kind() != ObjectKind::Relocatable
        || file.architecture() != Architecture::X86_64
        || !file.is_64()
        || !file.is_little_endian()
    {
        return Err(err("original wider runtime ET_REL envelope differs"));
    }
    check_original_inventory(&file, c)?;
    let (state, state_index, state_symbol) = object_data(
        &file,
        STATE,
        ".data.rable_map_state",
        STATE_LEN,
        SectionKind::Data,
        3,
    )?;
    if state
        .iter()
        .enumerate()
        .any(|(i, b)| *b != u8::from(i == STATE_NEXT))
    {
        return Err(err("original STATE initializer differs"));
    }
    let (marker, marker_index, _) = object_data(
        &file,
        MARKER,
        ".rodata.rable_map_tier",
        8,
        SectionKind::ReadOnlyData,
        2,
    )?;
    if marker != c.marker.to_le_bytes() {
        return Err(err("original measured tier marker differs"));
    }

    let mut text = BTreeMap::new();
    let mut facts = RuntimeCorrespondence {
        marker: Some(c.marker),
        functions: 0,
        relative: 0,
        absolute: 0,
        state_bytes: STATE_LEN,
        unwind_relocations: 0,
    };
    for &(name, extent, expected) in c.functions {
        let mut found = file.symbols().filter(|s| s.name() == Ok(name));
        let s = found.next().ok_or_else(|| err("original export missing"))?;
        if found.next().is_some()
            || !s.is_definition()
            || !s.is_global()
            || s.is_weak()
            || s.scope() != SymbolScope::Dynamic
            || s.kind() != SymbolKind::Text
            || s.flags()
                != (SymbolFlags::Elf {
                    st_info: 18,
                    st_other: 0,
                })
            || s.address() != 0
            || s.size() != extent
        {
            return Err(err("original measured function identity differs"));
        }
        let index = s
            .section_index()
            .ok_or_else(|| err("original text section absent"))?;
        let section = file
            .section_by_index(index)
            .map_err(|why| why.to_string())?;
        let original = section.data().map_err(|why| why.to_string())?;
        if section.name() != Ok(format!(".text.{name}").as_str())
            || section.kind() != SectionKind::Text
            || !elf_flags(section.flags(), 6)
            || section.address() != 0
            || section.size() != extent
            || section.align() != 16
            || original.len() as u64 != extent
        {
            return Err(err("original measured function section differs"));
        }
        let raw_rela = file
            .section_by_name(&format!(".rela.text.{name}"))
            .ok_or_else(|| err("original raw RELA section missing"))?;
        if raw_rela.kind() != SectionKind::Metadata
            || !elf_flags(raw_rela.flags(), 64)
            || raw_rela.align() != 8
            || raw_rela.size() != expected.len() as u64 * 24
        {
            return Err(err("original raw RELA extent differs"));
        }
        let mut seen = BTreeSet::new();
        let mut occupied = BTreeSet::new();
        for (off, r) in section.relocations() {
            let &(_, kind, addend, context) = expected
                .iter()
                .find(|row| row.0 == off)
                .ok_or_else(|| err("unmeasured wider Map relocation site"))?;
            let wanted = match kind {
                PC32 => RelocationKind::Relative,
                ABS32 => RelocationKind::Absolute,
                _ => return Err(err("unmeasured wider Map kind")),
            };
            let at = usize::try_from(off).map_err(|_| err("relocation offset"))?;
            let end = at
                .checked_add(4)
                .filter(|&n| n <= original.len())
                .ok_or_else(|| err("relocation outside original extent"))?;
            let lo = at.saturating_sub(12);
            let hi = at.saturating_add(16).min(original.len());
            if !seen.insert(off)
                || r.flags() != (RelocationFlags::Elf { r_type: kind })
                || r.kind() != wanted
                || r.encoding() != RelocationEncoding::Generic
                || r.size() != 32
                || r.has_implicit_addend()
                || r.target() != RelocationTarget::Symbol(state_symbol)
                || r.addend() != addend
                || original.get(lo..hi) != Some(context)
                || state_field(original, at, kind, addend).is_none()
                || original[at..end] != [0; 4]
                || !(at..end).all(|n| occupied.insert(n))
            {
                return Err(err(
                    "original wider site/type/target/addend/context differs",
                ));
            }
            match kind {
                PC32 => facts.relative += 1,
                ABS32 => facts.absolute += 1,
                _ => return Err(err("unmeasured original relocation kind")),
            }
        }
        if seen.len() != expected.len()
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
                "original wider exact relocation/function inventory differs",
            ));
        }
        facts.functions += 1;
    }
    let unwind = file
        .section_by_name(".eh_frame")
        .ok_or_else(|| err("original unwind absent"))?;
    let unwind_rela = file
        .section_by_name(".rela.eh_frame")
        .ok_or_else(|| err("original unwind RELA absent"))?;
    if !elf_flags(unwind.flags(), 2)
        || unwind.align() != 8
        || unwind.size() != c.unwind.len() as u64
        || unwind.data().map_err(|why| why.to_string())? != c.unwind
        || unwind_rela.kind() != SectionKind::Metadata
        || !elf_flags(unwind_rela.flags(), 64)
        || unwind_rela.align() != 8
        || unwind_rela.size() != c.unwind_fields.len() as u64 * 24
    {
        return Err(err("original measured unwind metadata differs"));
    }
    let mut seen = BTreeSet::new();
    for (off, r) in unwind.relocations() {
        let &(_, name) = c
            .unwind_fields
            .iter()
            .find(|row| row.0 == off)
            .ok_or_else(|| err("unmeasured unwind site"))?;
        let index = text
            .get(name)
            .ok_or_else(|| err("unknown unwind target"))?
            .section;
        if !seen.insert(off)
            || r.flags() != (RelocationFlags::Elf { r_type: PC32 })
            || r.size() != 32
            || r.has_implicit_addend()
            || r.addend() != 0
            || r.target() != RelocationTarget::Symbol(section_anchor(&file, index)?)
        {
            return Err(err("original wider exact unwind relocation differs"));
        }
    }
    facts.unwind_relocations = seen.len();
    if facts != RuntimeCorrespondence::expected(Some(c.marker)) {
        return Err(err("original wider correspondence count differs"));
    }
    validate_unwind_and_inventory(
        &file,
        &text.values().map(|t| t.section).collect::<Vec<_>>(),
        &[state_index, marker_index],
    )?;
    Ok(Runtime {
        state,
        marker,
        text,
    })
}

fn relocated(site: Site, state: u64, address: u64) -> R<[u8; 4]> {
    let (offset, kind, addend, _) = site;
    let absolute = i128::from(state) + i128::from(addend);
    match kind {
        PC32 => i32::try_from(absolute - i128::from(address) - i128::from(offset))
            .map(i32::to_le_bytes)
            .map_err(|_| err("PC32 field overflow")),
        ABS32 => u32::try_from(absolute)
            .map(u32::to_le_bytes)
            .map_err(|_| err("ABS32 field overflow")),
        _ => Err(err("unmeasured linked relocation kind")),
    }
}

fn linked_data<'a>(
    file: &Elf<'a>,
    name: &str,
    section_name: &str,
    original: &[u8],
    kind: SectionKind,
    flags: u64,
) -> R<(u64, SectionIndex, u64)> {
    let mut syms = file.symbols().filter(|s| s.name() == Ok(name));
    let s = syms.next().ok_or_else(|| err("linked data absent"))?;
    let address = s.address();
    let len = original.len() as u64;
    if syms.next().is_some()
        || !s.is_definition()
        || !s.is_global()
        || s.is_weak()
        || s.scope() != SymbolScope::Dynamic
        || s.kind() != SymbolKind::Data
        || s.flags()
            != (SymbolFlags::Elf {
                st_info: 17,
                st_other: 0,
            })
        || s.size() != len
        || !address.is_multiple_of(8)
    {
        return Err(err("linked data symbol identity differs"));
    }
    let index = s
        .section_index()
        .ok_or_else(|| err("linked data section absent"))?;
    let sec = file
        .section_by_index(index)
        .map_err(|why| why.to_string())?;
    let (offset, file_size) = sec
        .file_range()
        .ok_or_else(|| err("linked data file extent absent"))?;
    if sec.name() != Ok(section_name)
        || sec.kind() != kind
        || !elf_flags(sec.flags(), flags)
        || sec.address() != address
        || sec.size() != len
        || sec.align() != 8
        || file_size != len
        || sec.data().map_err(|why| why.to_string())? != original
    {
        return Err(err("linked data section/initializer differs"));
    }
    Ok((address, index, offset))
}

fn verify_header_and_disjoint_loads(image: &[u8], loads: &[Load], readonly_address: u64) -> R<()> {
    let phoff = scalar(image, 32, 8)?;
    let phentsize = scalar(image, 54, 2)?;
    let phnum = scalar(image, 56, 2)?;
    if phoff != 64 || phentsize != 56 || phnum != 5 || scalar(image, 52, 2)? != 64 {
        return Err(err("linked measured header inventory differs"));
    }
    let header_size = phoff + phentsize * phnum;
    let header = loads
        .iter()
        .find(|l| l.flags == 4 && l.offset == 0)
        .ok_or_else(|| err("header load absent"))?;
    if header.address == readonly_address
        || header.file_size != header_size
        || header.end - header.address != header_size
        || mapped(image, loads, header.address, header_size, 4)? != &image[..header_size as usize]
    {
        return Err(err("linked exact header extent differs"));
    }
    for (i, a) in loads.iter().enumerate() {
        if loads
            .iter()
            .skip(i + 1)
            .any(|b| a.offset < b.offset + b.file_size && b.offset < a.offset + a.file_size)
        {
            return Err(err("linked loader file extents overlap"));
        }
    }
    Ok(())
}

// The existing typed8 runtime binder remains unchanged. This additional
// LegacyMap-only seal confirms all four measured load extents and their file
// identities, with no marker and the original narrow linked unwind extent.
fn bind_narrow_loader(image: &[u8]) -> R<()> {
    let file = Elf::parse(image).map_err(|why| why.to_string())?;
    let loads = loads(image)?;
    let names = file
        .sections()
        .map(|s| s.name().map_err(|why| why.to_string()))
        .collect::<R<BTreeSet<_>>>()?;
    if names
        != BTreeSet::from([
            ".text",
            ".eh_frame",
            ".data",
            ".comment",
            ".symtab",
            ".strtab",
            ".shstrtab",
        ])
        || file.sections().count() != 7
        || file.symbols().count() != 13
        || loads.len() != 4
    {
        return Err(err("legacy narrow exact linked inventory differs"));
    }
    for (name, flags, extent) in [
        (".text", 5, None),
        (".data", 6, Some(STATE_LEN)),
        (".eh_frame", 4, Some(252)),
    ] {
        let sec = file
            .section_by_name(name)
            .ok_or_else(|| err("legacy narrow section absent"))?;
        let load = loads
            .iter()
            .find(|l| l.flags == flags && l.address == sec.address())
            .ok_or_else(|| err("legacy narrow exact load absent"))?;
        if extent.is_some_and(|len| len != sec.size())
            || load.end - load.address != sec.size()
            || load.file_size != sec.size()
            || sec.file_range() != Some((load.offset, load.file_size))
            || mapped(image, &loads, sec.address(), sec.size(), flags)?
                != sec.data().map_err(|why| why.to_string())?
        {
            return Err(err("legacy narrow linked load/file extent differs"));
        }
    }
    let unwind = file
        .section_by_name(".eh_frame")
        .ok_or_else(|| err("legacy narrow unwind absent"))?;
    verify_header_and_disjoint_loads(image, &loads, unwind.address())
}

fn bind_wider(runtime: &[u8], image: &[u8], tier: Tier, c: Catalog) -> R<RuntimeCorrespondence> {
    let runtime = original_runtime(runtime, tier, c)?;
    bind_startup_for(image, c.functions.iter().map(|r| r.0))?;
    let file = Elf::parse(image).map_err(|why| why.to_string())?;
    let loads = loads(image)?;
    let mut section_names = BTreeSet::new();
    for sec in file.sections() {
        if !section_names.insert(sec.name().map_err(|why| why.to_string())?) {
            return Err(err("duplicate linked section"));
        }
    }
    if section_names
        != BTreeSet::from([
            ".text",
            ".rodata",
            ".eh_frame",
            ".data",
            ".comment",
            ".symtab",
            ".strtab",
            ".shstrtab",
        ])
        || file.symbols().count() != 14
        || loads.len() != 4
    {
        return Err(err("linked wider image inventory differs"));
    }
    let (state, state_index, state_offset) =
        linked_data(&file, STATE, ".data", runtime.state, SectionKind::Data, 3)?;
    let (marker, _, marker_offset) = linked_data(
        &file,
        MARKER,
        ".rodata",
        runtime.marker,
        SectionKind::ReadOnlyData,
        2,
    )?;
    if mapped(image, &loads, state, STATE_LEN, 6)? != runtime.state
        || mapped(image, &loads, marker, 8, 4)? != runtime.marker
    {
        return Err(err("actual loader STATE or tier bytes differ"));
    }
    let writable = loads
        .iter()
        .find(|l| l.flags == 6)
        .ok_or_else(|| err("writable load absent"))?;
    if writable.address != state
        || writable.file_size != STATE_LEN
        || writable.end - writable.address != STATE_LEN
        || writable.offset != state_offset
    {
        return Err(err("unexpected writable data/zero tail/file extent"));
    }
    // Require complete loader-visible readonly extent: the original exact
    // tier marker and the linked unwind section directly following it, no
    // other initialized bytes or zero tail. This validates original unwind
    // anchors and linked loader correspondence, not a CIE/FDE rewrite proof.
    let unwind = file
        .section_by_name(".eh_frame")
        .ok_or_else(|| err("linked unwind absent"))?;
    let (unwind_offset, unwind_file_size) = unwind
        .file_range()
        .ok_or_else(|| err("linked unwind extent absent"))?;
    let readonly = loads
        .iter()
        .find(|l| l.flags == 4 && l.address == marker)
        .ok_or_else(|| err("readonly marker load absent"))?;
    if !elf_flags(unwind.flags(), 2)
        || unwind.align() != 8
        || unwind.size() != c.linked_unwind
        || unwind_file_size != c.linked_unwind
        || marker.checked_add(8) != Some(unwind.address())
        || marker_offset.checked_add(8) != Some(unwind_offset)
        || readonly.file_size != 8 + c.linked_unwind
        || readonly.end - readonly.address != readonly.file_size
        || readonly.offset != marker_offset
        || mapped(image, &loads, unwind.address(), unwind.size(), 4)?
            != unwind.data().map_err(|why| why.to_string())?
    {
        return Err(err("linked readonly marker/unwind extent differs"));
    }
    verify_header_and_disjoint_loads(image, &loads, marker)?;
    let text = file
        .section_by_name(".text")
        .ok_or_else(|| err("linked text absent"))?;
    let executable = loads
        .iter()
        .find(|l| l.flags == 5)
        .ok_or_else(|| err("executable load absent"))?;
    if text.kind() != SectionKind::Text
        || !elf_flags(text.flags(), 6)
        || text.align() != 16
        || text.address() != executable.address
        || text.size() != executable.end - executable.address
        || text.size() != executable.file_size
        || text.file_range() != Some((executable.offset, executable.file_size))
        || mapped(image, &loads, text.address(), text.size(), 5)?
            != text.data().map_err(|why| why.to_string())?
    {
        return Err(err("actual executable section/load differs"));
    }
    let mut facts = RuntimeCorrespondence {
        marker: Some(c.marker),
        functions: 0,
        relative: 0,
        absolute: 0,
        state_bytes: STATE_LEN,
        unwind_relocations: c.unwind_fields.len(),
    };
    let mut names = BTreeSet::new();
    let mut intervals = vec![];
    let mut aliases = BTreeSet::new();
    let mut files = 0;
    let mut data = BTreeSet::new();
    for s in file.symbols() {
        let name = s.name().map_err(|why| why.to_string())?;
        match s.kind() {
            SymbolKind::Unknown => {
                if !matches!(name, "__bss_start" | "_edata" | "_end")
                    || !aliases.insert(name)
                    || s.size() != 0
                    || s.address() != state + STATE_LEN
                    || s.scope() != SymbolScope::Dynamic
                    || s.section_index() != Some(state_index)
                    || s.flags()
                        != (SymbolFlags::Elf {
                            st_info: 16,
                            st_other: 0,
                        })
                {
                    return Err(err("unexpected linked boundary symbol"));
                }
                continue;
            }
            SymbolKind::File => {
                if name != FILE_NAME
                    || s.scope() != SymbolScope::Compilation
                    || s.flags()
                        != (SymbolFlags::Elf {
                            st_info: 4,
                            st_other: 0,
                        })
                    || s.address() != 0
                    || s.size() != 0
                {
                    return Err(err("linked trusted producer file symbol differs"));
                }
                files += 1;
                continue;
            }
            SymbolKind::Data => {
                if !matches!(name, STATE | MARKER) || !data.insert(name) {
                    return Err(err("unexpected linked data symbol"));
                }
                continue;
            }
            SymbolKind::Text => {}
            _ => return Err(err("unexpected linked symbol kind")),
        }
        let start = s.address();
        let end = start
            .checked_add(s.size())
            .ok_or_else(|| err("function extent overflow"))?;
        if !names.insert(name)
            || !s.is_definition()
            || !s.is_global()
            || s.is_weak()
            || s.scope() != SymbolScope::Dynamic
            || s.flags()
                != (SymbolFlags::Elf {
                    st_info: 18,
                    st_other: 0,
                })
            || s.size() == 0
            || intervals.iter().any(|&(a, b)| start < b && a < end)
            || s.section_index() != Some(text.index())
        {
            return Err(err("linked exact function identity/extent differs"));
        }
        intervals.push((start, end));
        let body = text
            .data_range(start, s.size())
            .map_err(|why| why.to_string())?
            .ok_or_else(|| err("linked function absent"))?;
        if mapped(image, &loads, start, s.size(), 5)? != body {
            return Err(err("linked function loader bytes differ"));
        }
        if let Some(t) = runtime.text.get(name) {
            if body.len() != t.original.len() {
                return Err(err("linked wider function extent differs"));
            }
            let mut expected = t.original.to_vec();
            for &site in t.sites {
                let at = usize::try_from(site.0).map_err(|_| err("linked field offset"))?;
                expected[at..at + 4].copy_from_slice(&relocated(site, state, start)?);
                match site.1 {
                    PC32 => facts.relative += 1,
                    ABS32 => facts.absolute += 1,
                    _ => return Err(err("unmeasured linked field kind")),
                }
            }
            if body != expected {
                return Err(err(
                    "linked wider text differs from exact original reconstruction",
                ));
            }
            facts.functions += 1;
        } else if !matches!(name, "_start" | "rable_main") {
            return Err(err("unexpected linked function"));
        }
    }
    if facts != RuntimeCorrespondence::expected(Some(c.marker))
        || !names.contains("_start")
        || !names.contains("rable_main")
        || aliases.len() != 3
        || files != 1
        || data != BTreeSet::from([STATE, MARKER])
    {
        return Err(err(
            "linked wider runtime/caller/initializer inventory differs",
        ));
    }
    Ok(facts)
}

/// Only the original source-bound caller and its selected compiler-owned
/// runtime enter this internal report checker; do not accept a caller tier
/// override or infer a marker from ELF. The same candidate's exact caller
/// relocation binding is checked before either runtime implementation.
pub(super) fn bind_legacy_map_runtime(
    candidate: &WideMapObject<'_>,
    runtime: &[u8],
    image: &[u8],
) -> R<RuntimeCorrespondence> {
    if !matches!(candidate.proof(), Proof::Legacy(_)) {
        return Err(err("non-legacy original caller"));
    }
    candidate.validate_fixed_runtime(runtime)?;
    candidate.bind_linked_image(image)?;
    let selected = candidate.runtime();
    let facts = if let Some(c) = catalog(selected.tier) {
        if selected.marker != Some(c.marker) {
            return Err(err("legacy wider source-selected marker differs"));
        }
        bind_wider(runtime, image, selected.tier, c)?
    } else {
        if selected.tier != Tier::Slots8 || selected.marker.is_some() {
            return Err(err("legacy Slots8 source-selected marker differs"));
        }
        let narrow = bind_typed_map_runtime(runtime, image)?;
        bind_narrow_loader(image)?;
        RuntimeCorrespondence {
            marker: None,
            functions: narrow.functions,
            relative: narrow.relative,
            absolute: narrow.absolute,
            state_bytes: narrow.state_bytes,
            unwind_relocations: narrow.unwind_relocations,
        }
    };
    if facts != RuntimeCorrespondence::expected(selected.marker) {
        return Err(err("legacy runtime correspondence inventory differs"));
    }
    Ok(facts)
}

#[cfg(test)]
mod tests {
    use super::super::wide_map_validate::Retained;
    use super::*;
    use crate::{buffer_link::compile_heap_map_runtime_tier, heap_map_compare::classify_source};

    fn offset(file: &Elf<'_>, name: &str) -> usize {
        let s = file.symbols().find(|s| s.name() == Ok(name)).unwrap();
        let sec = file.section_by_index(s.section_index().unwrap()).unwrap();
        usize::try_from(sec.file_range().unwrap().0 + s.address() - sec.address()).unwrap()
    }

    fn rela_at(file: &Elf<'_>, name: &str, field: u64) -> usize {
        let sec = file.section_by_name(name).unwrap();
        let base = usize::try_from(sec.file_range().unwrap().0).unwrap();
        let data = sec.data().unwrap();
        assert_eq!(data.len() % 24, 0);
        let row = data
            .as_chunks::<24>()
            .0
            .iter()
            .position(|r| u64::from_le_bytes(r[..8].try_into().unwrap()) == field)
            .unwrap();
        base + row * 24
    }

    fn fixtures() -> [(Tier, &'static str); 5] {
        [
            (
                Tier::Slots8,
                include_str!("../../tests/fixtures/public_heap_map_collision.rb"),
            ),
            (
                Tier::Slots16,
                include_str!("../../tests/fixtures/public_heap_map_16.rb"),
            ),
            (
                Tier::Slots64,
                include_str!("../../tests/fixtures/public_heap_map_64.rb"),
            ),
            (
                Tier::Slots256,
                include_str!("../../tests/fixtures/public_heap_map_256.rb"),
            ),
            (
                Tier::Slots4096,
                include_str!("../../tests/fixtures/public_heap_map_4096.rb"),
            ),
        ]
    }

    #[test]
    fn exact_wider_legacy_map_all_measured_fields_pair_and_mapping_mutations_no_launch() {
        let mut linked_fields = 0;
        let mut paired_fields = 0;
        for (tier, source) in fixtures().into_iter().skip(1) {
            let c = catalog(tier).unwrap();
            let proof = classify_source(source).unwrap().into_legacy().unwrap();
            let candidate = WideMapObject::build(Proof::Legacy(&proof)).unwrap();
            let runtime = compile_heap_map_runtime_tier(tier).unwrap();
            let retained = Retained::link(&candidate, &runtime).unwrap();
            let original = Elf::parse(runtime.as_slice()).unwrap();
            let linked = Elf::parse(retained.bytes.as_slice()).unwrap();
            let expected = RuntimeCorrespondence::expected(Some(c.marker));
            assert_eq!(
                bind_legacy_map_runtime(&candidate, &runtime, &retained.bytes).unwrap(),
                expected
            );

            for &(name, _, sites) in c.functions {
                let base = offset(&linked, name);
                for &site in sites {
                    let field = base + site.0 as usize;
                    // Every actual linked field independently rejects even
                    // though the paired trusted object/caller is untouched.
                    let mut bad = retained.bytes.clone();
                    bad[field] ^= 1;
                    assert!(bind_legacy_map_runtime(&candidate, &runtime, &bad).is_err());
                    linked_fields += 1;

                    // Relocate a deliberately altered original addend to
                    // exactly the corresponding alternative linked field.
                    // Many changes stay inside aligned STATE slot range;
                    // no broad range/type-only check can replace exact sites.
                    let delta = if site.2 >= 448 { -32i64 } else { 32i64 };
                    let mut bad_original = runtime.clone();
                    let row = rela_at(&original, &format!(".rela.text.{name}"), site.0);
                    bad_original[row + 16..row + 24]
                        .copy_from_slice(&(site.2 + delta).to_le_bytes());
                    let value =
                        u32::from_le_bytes(retained.bytes[field..field + 4].try_into().unwrap())
                            .wrapping_add_signed(delta as i32);
                    let mut bad_linked = retained.bytes.clone();
                    bad_linked[field..field + 4].copy_from_slice(&value.to_le_bytes());
                    assert!(
                        bind_legacy_map_runtime(&candidate, &bad_original, &bad_linked).is_err()
                    );
                    paired_fields += 1;
                }
            }
            // Pair initializer, marker and measured non-field opcode
            // changes. The original object's exact measured data/catalog
            // must reject even if the linked image is changed to agree.
            for (name, at) in [(STATE, STATE_NEXT), (MARKER, 0), ("rable_map_create", 0)] {
                let mut bad_original = runtime.clone();
                let mut bad_linked = retained.bytes.clone();
                bad_original[offset(&original, name) + at] ^= 1;
                bad_linked[offset(&linked, name) + at] ^= 1;
                assert!(bind_legacy_map_runtime(&candidate, &bad_original, &bad_linked).is_err());
            }
            // Unpaired runtime opcode, caller, startup, data, and marker.
            for (name, at) in [
                (STATE, STATE_NEXT),
                (MARKER, 0),
                ("rable_map_create", 0),
                ("rable_main", 0),
                ("_start", 8),
            ] {
                let mut bad = retained.bytes.clone();
                bad[offset(&linked, name) + at] ^= 1;
                assert!(bind_legacy_map_runtime(&candidate, &runtime, &bad).is_err());
            }
            let mut bad_original = runtime.clone();
            let unwind = original.section_by_name(".eh_frame").unwrap();
            bad_original[unwind.file_range().unwrap().0 as usize] ^= 1;
            assert!(bind_legacy_map_runtime(&candidate, &bad_original, &retained.bytes).is_err());
            let mut bad_original = runtime.clone();
            let row = rela_at(
                &original,
                ".rela.text.rable_map_create",
                c.functions[0].2[0].0,
            );
            let info = u64::from_le_bytes(bad_original[row + 8..row + 16].try_into().unwrap());
            bad_original[row + 8..row + 16].copy_from_slice(&(info ^ (1u64 << 32)).to_le_bytes());
            assert!(bind_legacy_map_runtime(&candidate, &bad_original, &retained.bytes).is_err());
            let phoff = scalar(&retained.bytes, 32, 8).unwrap();
            let count = scalar(&retained.bytes, 56, 2).unwrap();
            for header in (0..count)
                .map(|i| phoff + i * 56)
                .filter(|&at| scalar(&retained.bytes, at, 4).unwrap() == 1)
            {
                let header = header as usize;
                let mut bad = retained.bytes.clone();
                bad[header + 4] ^= 1;
                assert!(bind_legacy_map_runtime(&candidate, &runtime, &bad).is_err());
                let mut bad = retained.bytes.clone();
                let size = u64::from_le_bytes(bad[header + 40..header + 48].try_into().unwrap());
                bad[header + 40..header + 48].copy_from_slice(&(size + 8).to_le_bytes());
                assert!(bind_legacy_map_runtime(&candidate, &runtime, &bad).is_err());
            }
            retained.check().unwrap();
            assert_eq!(
                bind_legacy_map_runtime(&candidate, &runtime, &retained.bytes).unwrap(),
                expected
            );
            retained.finish().unwrap();
        }
        assert_eq!((linked_fields, paired_fields), (776, 776));
    }

    #[test]
    fn exact_legacy_map_runtime_original_tier_selection_and_typed_disjoint_no_launch() {
        let fixtures = fixtures();
        let runtimes = fixtures.map(|(tier, _)| compile_heap_map_runtime_tier(tier).unwrap());
        for (i, (tier, source)) in fixtures.into_iter().enumerate() {
            let proof = classify_source(source).unwrap().into_legacy().unwrap();
            let candidate = WideMapObject::build(Proof::Legacy(&proof)).unwrap();
            let retained = Retained::link(&candidate, &runtimes[i]).unwrap();
            assert_eq!(candidate.runtime().tier, tier);
            let expected = RuntimeCorrespondence::expected(candidate.runtime().marker);
            assert_eq!(
                bind_legacy_map_runtime(&candidate, &runtimes[i], &retained.bytes).unwrap(),
                expected
            );
            if tier == Tier::Slots8 {
                let phoff = scalar(&retained.bytes, 32, 8).unwrap();
                let count = scalar(&retained.bytes, 56, 2).unwrap();
                for at in (0..count).map(|i| phoff + i * 56).filter(|&at| {
                    scalar(&retained.bytes, at, 4).unwrap() == 1
                        && scalar(&retained.bytes, at + 4, 4).unwrap() == 4
                }) {
                    let mut bad = retained.bytes.clone();
                    let at = at as usize + 40;
                    let size = u64::from_le_bytes(bad[at..at + 8].try_into().unwrap());
                    bad[at..at + 8].copy_from_slice(&(size + 8).to_le_bytes());
                    assert!(bind_legacy_map_runtime(&candidate, &runtimes[i], &bad).is_err());
                }
            }
            for (j, other) in runtimes.iter().enumerate() {
                if j != i {
                    assert!(bind_legacy_map_runtime(&candidate, other, &retained.bytes).is_err());
                }
            }
            retained.check().unwrap();
            retained.finish().unwrap();
        }
        let typed = rable_logic::heap_map_proof::verify_typed(include_str!(
            "../heap_map_gate_fixtures/typed_i16_bool_peer.rb"
        ))
        .unwrap();
        let candidate = WideMapObject::build(Proof::Typed(&typed)).unwrap();
        assert_eq!(
            bind_legacy_map_runtime(&candidate, &runtimes[0], &[]).unwrap_err(),
            err("non-legacy original caller")
        );
    }
}
