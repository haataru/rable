//! Exact original compiler-owned Slots8 Set runtime correspondence.
//! The measured six exports, global initializer and every admitted text
//! relocation are bound to the actual retained linked bytes and loader
//! permissions. No Map/larger tier/other runtime, artifact or host launch.
//! The trusted original Rust object is not a Rust-correctness proof.
use super::fixed_runtime_image::{
    bind_startup_for, elf_flags, loads, mapped, section_anchor, validate_unwind_and_inventory,
};
use crate::buffer_link::validate_narrow_heap_runtime;
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationEncoding,
    RelocationFlags, RelocationKind, RelocationTarget, SectionFlags, SectionIndex, SectionKind,
    SymbolFlags, SymbolKind, read::elf::ElfFile64,
};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
type Elf<'a> = ElfFile64<'a, object_reader::Endianness>;
const PC32: u32 = 2;
const ABS32: u32 = 10;
const STATE: &str = "rable_map_state";
const STATE_LEN: u64 = 520;
const STATE_NEXT: usize = 512;
const MARKER: &str = "rable_set_mode";
const MARKER_LEN: u64 = 8;
type Site = (u64, u32, i64, &'static [u8]);
type FunctionSites = (&'static str, u64, &'static [Site]);
#[path = "typed_heap_set_runtime_sites.rs"]
mod sites;

fn err(reason: &str) -> String {
    format!("own O0 fixed typed Set8 runtime correspondence: {reason}")
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct RuntimeCorrespondence {
    pub(super) functions: usize,
    pub(super) relative: usize,
    pub(super) absolute: usize,
    pub(super) state_bytes: u64,
    pub(super) marker_bytes: u64,
    pub(super) unwind_relocations: usize,
}
const EXPECTED: RuntimeCorrespondence = RuntimeCorrespondence {
    functions: 6,
    relative: 98,
    absolute: 96,
    state_bytes: STATE_LEN,
    marker_bytes: MARKER_LEN,
    unwind_relocations: 6,
};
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

/// Independent effective address interpretation for the only measured
/// relocation contexts. Exact site/target/addend/full context is checked
/// separately, so a recognized opcode cannot authorize an unknown site.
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
                original.get(off - 1),
                Some(&0xb8) | Some(&0xb9) | Some(&0xba)
            ) || original.get(off - 2..off) == Some(&[0x41, 0xbc]) =>
        {
            Some(a).filter(|n| slot(*n))
        }
        _ => None,
    }
}

fn original_runtime(bytes: &[u8]) -> R<Runtime<'_>> {
    validate_narrow_heap_runtime(bytes, true)?;
    let file = Elf::parse(bytes).map_err(|why| why.to_string())?;
    if file.kind() != ObjectKind::Relocatable
        || file.architecture() != Architecture::X86_64
        || !file.is_64()
        || !file.is_little_endian()
    {
        return Err(err("original runtime ET_REL envelope differs"));
    }
    let definitions = file
        .symbols()
        .filter(|s| s.is_definition() && matches!(s.kind(), SymbolKind::Text | SymbolKind::Data))
        .collect::<Vec<_>>();
    if definitions.len() != EXPECTED.functions + 2 {
        return Err(err("original exact Set definition inventory differs"));
    }
    let mut states = definitions.iter().filter(|s| s.name() == Ok(STATE));
    let state_symbol = states
        .next()
        .ok_or_else(|| err("original Set STATE absent"))?;
    if states.next().is_some()
        || state_symbol.kind() != SymbolKind::Data
        || !state_symbol.is_global()
        || state_symbol.is_weak()
        || state_symbol.flags()
            != (SymbolFlags::Elf {
                st_info: 17,
                st_other: 0,
            })
        || state_symbol.address() != 0
        || state_symbol.size() != STATE_LEN
    {
        return Err(err("original Set STATE symbol identity differs"));
    }
    let state_index = state_symbol
        .section_index()
        .ok_or_else(|| err("original STATE section absent"))?;
    let state_section = file
        .section_by_index(state_index)
        .map_err(|why| why.to_string())?;
    let state = state_section.data().map_err(|why| why.to_string())?;
    if state_section.name() != Ok(".data.rable_map_state")
        || state_section.kind() != SectionKind::Data
        || !elf_flags(state_section.flags(), 3)
        || state_section.address() != 0
        || state_section.size() != STATE_LEN
        || state_section.align() != 8
        || state_section.relocations().next().is_some()
        || state.len() as u64 != STATE_LEN
        || state
            .iter()
            .enumerate()
            .any(|(i, b)| *b != u8::from(i == STATE_NEXT))
    {
        return Err(err("original Set STATE initializer / section differs"));
    }
    // Distinct Set marker is a separately defined read-only original object,
    // not a Map tier marker or a writable extension of STATE.
    let mut markers = definitions.iter().filter(|s| s.name() == Ok(MARKER));
    let marker_symbol = markers
        .next()
        .ok_or_else(|| err("original Set marker absent"))?;
    if markers.next().is_some()
        || marker_symbol.kind() != SymbolKind::Data
        || !marker_symbol.is_global()
        || marker_symbol.is_weak()
        || marker_symbol.flags()
            != (SymbolFlags::Elf {
                st_info: 17,
                st_other: 0,
            })
        || marker_symbol.address() != 0
        || marker_symbol.size() != MARKER_LEN
    {
        return Err(err("original Set marker identity differs"));
    }
    let marker_index = marker_symbol
        .section_index()
        .ok_or_else(|| err("original Set marker section absent"))?;
    let marker_section = file
        .section_by_index(marker_index)
        .map_err(|why| why.to_string())?;
    let marker = marker_section.data().map_err(|why| why.to_string())?;
    if marker_index == state_index
        || marker_section.name() != Ok(".rodata.rable_set_mode")
        || marker_section.kind() != SectionKind::ReadOnlyData
        || !elf_flags(marker_section.flags(), 2)
        || marker_section.address() != 0
        || marker_section.size() != MARKER_LEN
        || marker_section.align() != 8
        || marker_section.relocations().next().is_some()
        || marker != 1u64.to_le_bytes()
    {
        return Err(err("original Set marker initializer / section differs"));
    }
    let mut text = BTreeMap::new();
    let mut facts = RuntimeCorrespondence {
        functions: 0,
        relative: 0,
        absolute: 0,
        state_bytes: STATE_LEN,
        marker_bytes: MARKER_LEN,
        unwind_relocations: 0,
    };
    for &(name, extent, expected) in sites::FUNCTIONS {
        let mut found = definitions.iter().filter(|s| s.name() == Ok(name));
        let s = found
            .next()
            .ok_or_else(|| err("original Set export missing"))?;
        if found.next().is_some()
            || !s.is_global()
            || s.is_weak()
            || s.kind() != SymbolKind::Text
            || s.flags()
                != (SymbolFlags::Elf {
                    st_info: 18,
                    st_other: 0,
                })
            || s.address() != 0
            || s.size() != extent
        {
            return Err(err("original exact Set function identity differs"));
        }
        let index = s
            .section_index()
            .ok_or_else(|| err("original Set text section absent"))?;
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
            return Err(err("original exact Set function section differs"));
        }
        let mut seen = BTreeSet::new();
        let mut occupied = BTreeSet::new();
        for (off, relocation) in section.relocations() {
            let &(_, kind, addend, context) = expected
                .iter()
                .find(|row| row.0 == off)
                .ok_or_else(|| err("unmeasured original Set relocation site"))?;
            let wanted_kind = match kind {
                PC32 => RelocationKind::Relative,
                ABS32 => RelocationKind::Absolute,
                _ => return Err(err("unmeasured Set relocation kind")),
            };
            let at = usize::try_from(off).map_err(|_| err("original relocation offset"))?;
            let end = at
                .checked_add(4)
                .filter(|&n| n <= original.len())
                .ok_or_else(|| err("original relocation outside function"))?;
            let lo = at.saturating_sub(12);
            let hi = at.saturating_add(16).min(original.len());
            if !seen.insert(off)
                || relocation.flags() != (RelocationFlags::Elf { r_type: kind })
                || relocation.kind() != wanted_kind
                || relocation.encoding() != RelocationEncoding::Generic
                || relocation.size() != 32
                || relocation.has_implicit_addend()
                || relocation.target() != RelocationTarget::Symbol(state_symbol.index())
                || relocation.addend() != addend
                || original.get(lo..hi) != Some(context)
                || state_field(original, at, kind, addend).is_none()
                || original[at..end] != [0; 4]
                || !(at..end).all(|n| occupied.insert(n))
            {
                return Err(err("original Set site/type/target/addend/context differs"));
            }
            match kind {
                PC32 => facts.relative += 1,
                ABS32 => facts.absolute += 1,
                _ => return Err(err("unmeasured original Set field kind")),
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
                "original exact Set relocation or function inventory differs",
            ));
        }
        facts.functions += 1;
    }
    // Original unwind anchors and exact recorded initializer/field sites.
    // The linked unwind metadata is verified to be loader-readable only;
    // no complete independent linker rewriting of CIE/FDE is claimed.
    let unwind = file
        .section_by_name(".eh_frame")
        .ok_or_else(|| err("original unwind absent"))?;
    if !elf_flags(unwind.flags(), 2)
        || unwind.align() != 8
        || unwind.size() != sites::UNWIND.len() as u64
        || unwind.data().map_err(|why| why.to_string())? != sites::UNWIND
    {
        return Err(err("original Set unwind initializer differs"));
    }
    let mut seen = BTreeSet::new();
    for (off, r) in unwind.relocations() {
        let &(_, name) = sites::UNWIND_FIELDS
            .iter()
            .find(|row| row.0 == off)
            .ok_or_else(|| err("unknown Set unwind site"))?;
        let index = text
            .get(name)
            .ok_or_else(|| err("unknown Set unwind target"))?
            .section;
        if !seen.insert(off)
            || r.flags() != (RelocationFlags::Elf { r_type: PC32 })
            || r.size() != 32
            || r.has_implicit_addend()
            || r.addend() != 0
            || r.target() != RelocationTarget::Symbol(section_anchor(&file, index)?)
        {
            return Err(err("original exact Set unwind relocation differs"));
        }
    }
    facts.unwind_relocations = seen.len();
    if facts != EXPECTED {
        return Err(err(
            "original measured Set runtime correspondence inventory differs",
        ));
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
            .map_err(|_| err("Set PC32 linked field overflow")),
        ABS32 => u32::try_from(absolute)
            .map(u32::to_le_bytes)
            .map_err(|_| err("Set ABS32 linked field overflow")),
        _ => Err(err("unmeasured Set linked field kind")),
    }
}

/// Internal: only the compiler-owned original Slots8 runtime object and
/// actual retained proof-bound linked image enter this checker.
pub(super) fn bind_typed_set_runtime(runtime: &[u8], image: &[u8]) -> R<RuntimeCorrespondence> {
    let runtime = original_runtime(runtime)?;
    bind_startup_for(image, sites::FUNCTIONS.iter().map(|row| row.0))?;
    let file = Elf::parse(image).map_err(|why| why.to_string())?;
    let loads = loads(image)?;
    let mut states = file.symbols().filter(|s| s.name() == Ok(STATE));
    let s = states
        .next()
        .ok_or_else(|| err("linked Set STATE absent"))?;
    let state = s.address();
    if states.next().is_some()
        || !s.is_definition()
        || !s.is_global()
        || s.is_weak()
        || s.kind() != SymbolKind::Data
        || s.flags()
            != (SymbolFlags::Elf {
                st_info: 17,
                st_other: 0,
            })
        || s.size() != STATE_LEN
        || !state.is_multiple_of(8)
    {
        return Err(err("linked Set STATE symbol differs"));
    }
    let state_sec = file
        .section_by_index(
            s.section_index()
                .ok_or_else(|| err("linked Set STATE section absent"))?,
        )
        .map_err(|why| why.to_string())?;
    if state_sec.kind() != SectionKind::Data
        || !elf_flags(state_sec.flags(), 3)
        || state_sec.address() != state
        || state_sec.size() != STATE_LEN
        || state_sec.data().map_err(|why| why.to_string())? != runtime.state
        || mapped(image, &loads, state, STATE_LEN, 6)? != runtime.state
    {
        return Err(err("linked Set STATE initializer or loader bytes differ"));
    }
    let writable = loads
        .iter()
        .find(|l| l.flags == 6)
        .ok_or_else(|| err("linked Set writable load absent"))?;
    if writable.address != state
        || writable.file_size != STATE_LEN
        || writable.end - writable.address != STATE_LEN
    {
        return Err(err("unexpected writable data or zero tail"));
    }

    let mut markers = file.symbols().filter(|s| s.name() == Ok(MARKER));
    let marker = markers
        .next()
        .ok_or_else(|| err("linked Set marker absent"))?;
    let address = marker.address();
    if markers.next().is_some()
        || !marker.is_definition()
        || !marker.is_global()
        || marker.is_weak()
        || marker.kind() != SymbolKind::Data
        || marker.flags()
            != (SymbolFlags::Elf {
                st_info: 17,
                st_other: 0,
            })
        || marker.size() != MARKER_LEN
        || !address.is_multiple_of(8)
    {
        return Err(err("linked Set marker symbol differs"));
    }
    let marker_sec = file
        .section_by_index(
            marker
                .section_index()
                .ok_or_else(|| err("linked Set marker section absent"))?,
        )
        .map_err(|why| why.to_string())?;
    if marker_sec.index() == state_sec.index()
        || marker_sec.kind() != SectionKind::ReadOnlyData
        || !elf_flags(marker_sec.flags(), 2)
        || marker_sec.address() != address
        || marker_sec.size() != MARKER_LEN
        || marker_sec.align() != 8
        || marker_sec.data().map_err(|why| why.to_string())? != runtime.marker
        || mapped(image, &loads, address, MARKER_LEN, 4)? != runtime.marker
    {
        return Err(err("linked Set marker initializer or loader bytes differ"));
    }

    let text = file
        .section_by_name(".text")
        .ok_or_else(|| err("linked Set text section absent"))?;
    let executable = loads
        .iter()
        .find(|l| l.flags == 5)
        .ok_or_else(|| err("linked Set executable load absent"))?;
    if text.kind() != SectionKind::Text
        || !elf_flags(text.flags(), 6)
        || text.address() != executable.address
        || text.size() != executable.end - executable.address
        || text.size() != executable.file_size
        || mapped(image, &loads, text.address(), text.size(), 5)?
            != text.data().map_err(|why| why.to_string())?
    {
        return Err(err("linked Set executable section / load differs"));
    }
    let mut facts = RuntimeCorrespondence {
        functions: 0,
        relative: 0,
        absolute: 0,
        state_bytes: STATE_LEN,
        marker_bytes: MARKER_LEN,
        unwind_relocations: sites::UNWIND_FIELDS.len(),
    };
    let mut names = BTreeSet::new();
    let mut intervals = vec![];
    for s in file
        .symbols()
        .filter(|s| s.is_definition() && s.kind() == SymbolKind::Text)
    {
        let name = s.name().map_err(|why| why.to_string())?;
        let start = s.address();
        let end = start
            .checked_add(s.size())
            .ok_or_else(|| err("linked function extent overflow"))?;
        if !names.insert(name)
            || !s.is_global()
            || s.is_weak()
            || s.flags()
                != (SymbolFlags::Elf {
                    st_info: 18,
                    st_other: 0,
                })
            || s.size() == 0
            || intervals.iter().any(|&(a, b)| start < b && a < end)
            || s.section_index() != Some(text.index())
        {
            return Err(err("linked Set function identity / range differs"));
        }
        intervals.push((start, end));
        let body = text
            .data_range(start, s.size())
            .map_err(|why| why.to_string())?
            .ok_or_else(|| err("linked body absent"))?;
        if mapped(image, &loads, start, s.size(), 5)? != body {
            return Err(err("linked function loader bytes differ"));
        }
        if let Some(t) = runtime.text.get(name) {
            if body.len() != t.original.len() {
                return Err(err("linked Set export extent differs"));
            }
            let mut expected = t.original.to_vec();
            for &site in t.sites {
                let at = usize::try_from(site.0).map_err(|_| err("linked field offset"))?;
                expected[at..at + 4].copy_from_slice(&relocated(site, state, start)?);
                match site.1 {
                    PC32 => facts.relative += 1,
                    ABS32 => facts.absolute += 1,
                    _ => return Err(err("unknown linked Set field kind")),
                }
            }
            if body != expected {
                return Err(err(
                    "linked Set function bytes differ outside exact relocation correspondence",
                ));
            }
            facts.functions += 1;
        } else if !matches!(name, "_start" | "rable_main") {
            return Err(err("unexpected linked Set function"));
        }
    }
    if facts != EXPECTED || !names.contains("_start") || !names.contains("rable_main") {
        return Err(err(
            "actual linked Set runtime / caller / startup inventory differs",
        ));
    }
    // Set8 has its own marker only, never Map insertion or tier/Iterator.
    // Original exact runtime shape validator also rejects those modes.
    if file.symbols().any(|s| {
        matches!(
            s.name(),
            Ok("rable_map_tier" | "rable_map_iter_mode" | "rable_map_iter_state" | "rable_map_put")
        )
    }) {
        return Err(err("foreign linked Set mode marker or export"));
    }
    let unwind = file
        .section_by_name(".eh_frame")
        .ok_or_else(|| err("linked Set unwind absent"))?;
    if !elf_flags(unwind.flags(), 2)
        || unwind.size() == 0
        || mapped(image, &loads, unwind.address(), unwind.size(), 4)?
            != unwind.data().map_err(|why| why.to_string())?
    {
        return Err(err(
            "linked Set unwind loader-visible permissions / extent differ",
        ));
    }
    for sec in file.sections() {
        if let SectionFlags::Elf { sh_flags } = sec.flags()
            && sh_flags & 2 != 0
            && sec.size() != 0
            && ![
                text.index(),
                state_sec.index(),
                marker_sec.index(),
                unwind.index(),
            ]
            .contains(&sec.index())
        {
            return Err(err("unexpected linked allocated Set section"));
        }
    }
    Ok(facts)
}

#[cfg(test)]
mod tests {
    use super::super::{
        heap_associative_lower::SourceProof, heap_associative_reloc::HeapAssociativeObject,
        heap_associative_validate::Retained,
    };
    use super::*;
    use crate::buffer_link::{
        HeapMapRuntimeTier, compile_heap_map_runtime_tier, compile_heap_set_runtime,
    };
    use crate::o0::fixed_runtime_image::scalar;
    use rable_logic::heap_map_proof::verify_set;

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

    #[test]
    fn exact_typed_set_slots8_runtime_correspondence_rejects_pair_and_mapping_mutations_no_launch()
    {
        let proof = verify_set(include_str!(
            "../heap_map_gate_fixtures/set_i16_bool_collision.rb"
        ))
        .unwrap();
        let candidate = HeapAssociativeObject::build(SourceProof::Set(&proof)).unwrap();
        let runtime = compile_heap_set_runtime().unwrap();
        let retained = Retained::link(&candidate, &runtime).unwrap();
        let original = Elf::parse(runtime.as_slice()).unwrap();
        let linked = Elf::parse(retained.bytes.as_slice()).unwrap();
        assert_eq!(
            bind_typed_set_runtime(&runtime, &retained.bytes).unwrap(),
            EXPECTED
        );

        // Linked-only fields and full function body are independently
        // matched against original object data, not final status.
        for &(name, _, rows) in sites::FUNCTIONS {
            for site in rows {
                let mut bad = retained.bytes.clone();
                bad[offset(&linked, name) + site.0 as usize] ^= 1;
                assert!(bind_typed_set_runtime(&runtime, &bad).is_err());
            }
        }
        let mut bad = retained.bytes.clone();
        bad[offset(&linked, "rable_set_insert") + 1220] ^= 1;
        assert!(bind_typed_set_runtime(&runtime, &bad).is_err());

        // Body/initializer corruption even if both the ET_REL object and
        // linked bytes are changed to agree, using a measured context site.
        let mut bad_original = runtime.clone();
        let mut bad_linked = retained.bytes.clone();
        bad_original[offset(&original, STATE) + STATE_NEXT] ^= 1;
        bad_linked[offset(&linked, STATE) + STATE_NEXT] ^= 1;
        assert!(bind_typed_set_runtime(&bad_original, &bad_linked).is_err());
        let mut bad_original = runtime.clone();
        let mut bad_linked = retained.bytes.clone();
        bad_original[offset(&original, MARKER)] ^= 1;
        bad_linked[offset(&linked, MARKER)] ^= 1;
        assert!(bind_typed_set_runtime(&bad_original, &bad_linked).is_err());
        let mut bad_linked = retained.bytes.clone();
        bad_linked[offset(&linked, MARKER) + 7] = 1;
        assert!(bind_typed_set_runtime(&runtime, &bad_linked).is_err());
        let mut bad_original = runtime.clone();
        let mut bad_linked = retained.bytes.clone();
        bad_original[offset(&original, "rable_map_create")] ^= 1;
        bad_linked[offset(&linked, "rable_map_create")] ^= 1;
        assert!(bind_typed_set_runtime(&bad_original, &bad_linked).is_err());

        // Change an actual original relocation addend along with its
        // corresponding linked field. Choose legal aligned state slots
        // but the WRONG original site, which a broad kind/range-only
        // validator could accidentally accept.
        for kind in [PC32, ABS32] {
            let (_, _, create) = sites::FUNCTIONS[0];
            let &site = create
                .iter()
                .find(|r| r.1 == kind && r.2 == if kind == PC32 { -5 } else { 0 })
                .unwrap();
            let original_row = rela_at(&original, ".rela.text.rable_map_create", site.0);
            let mut bad_original = runtime.clone();
            bad_original[original_row + 16..original_row + 24]
                .copy_from_slice(&(site.2 + 32).to_le_bytes());
            let mut bad_linked = retained.bytes.clone();
            let field = offset(&linked, "rable_map_create") + site.0 as usize;
            let value = u32::from_le_bytes(bad_linked[field..field + 4].try_into().unwrap())
                .wrapping_add(32);
            bad_linked[field..field + 4].copy_from_slice(&value.to_le_bytes());
            assert!(bind_typed_set_runtime(&bad_original, &bad_linked).is_err());
        }
        let mut bad_original = runtime.clone();
        let original_row = rela_at(
            &original,
            ".rela.text.rable_map_create",
            sites::FUNCTIONS[0].2[0].0,
        );
        let symbol_info = u64::from_le_bytes(
            bad_original[original_row + 8..original_row + 16]
                .try_into()
                .unwrap(),
        );
        bad_original[original_row + 8..original_row + 16]
            .copy_from_slice(&(symbol_info ^ (1u64 << 32)).to_le_bytes());
        assert!(bind_typed_set_runtime(&bad_original, &retained.bytes).is_err());
        let mut bad_original = runtime.clone();
        let unwind = original.section_by_name(".eh_frame").unwrap();
        bad_original[unwind.file_range().unwrap().0 as usize] ^= 1;
        assert!(bind_typed_set_runtime(&bad_original, &retained.bytes).is_err());

        // The exact caller proof and startup are independently checked in
        // addition to runtime correspondence; neither a different mode nor
        // merely matched runtime bytes can bypass these checks.
        let mut bad = retained.bytes.clone();
        bad[offset(&linked, "rable_main")] ^= 1;
        assert!(candidate.bind_linked_image(&bad).is_err());
        let mut bad = retained.bytes.clone();
        bad[offset(&linked, "_start") + 8] ^= 1;
        assert!(candidate.bind_linked_image(&bad).is_err());
        assert!(bind_typed_set_runtime(&runtime, &bad).is_err());

        // Actual loader region must account for the original initializer
        // as a file-backed RW/nonexecuted segment, not detached table data.
        let phoff = scalar(&retained.bytes, 32, 8).unwrap();
        let count = scalar(&retained.bytes, 56, 2).unwrap();
        let header = (0..count)
            .map(|i| phoff + i * 56)
            .find(|&at| {
                scalar(&retained.bytes, at, 4).unwrap() == 1
                    && scalar(&retained.bytes, at + 4, 4).unwrap() == 6
            })
            .unwrap() as usize;
        let mut bad = retained.bytes.clone();
        bad[header + 4] = 4;
        assert!(bind_typed_set_runtime(&runtime, &bad).is_err());
        let mut bad = retained.bytes.clone();
        let size = u64::from_le_bytes(bad[header + 40..header + 48].try_into().unwrap());
        bad[header + 40..header + 48].copy_from_slice(&(size + 8).to_le_bytes());
        assert!(bind_typed_set_runtime(&runtime, &bad).is_err());

        let marker_addr = linked
            .symbols()
            .find(|s| s.name() == Ok(MARKER))
            .unwrap()
            .address();
        let ro_header = (0..count)
            .map(|i| phoff + i * 56)
            .find(|&at| {
                let start = scalar(&retained.bytes, at + 16, 8).unwrap();
                scalar(&retained.bytes, at, 4).unwrap() == 1
                    && scalar(&retained.bytes, at + 4, 4).unwrap() == 4
                    && marker_addr >= start
                    && marker_addr - start < scalar(&retained.bytes, at + 32, 8).unwrap()
            })
            .unwrap() as usize;
        let mut bad = retained.bytes.clone();
        bad[ro_header + 4] = 6;
        assert!(bind_typed_set_runtime(&runtime, &bad).is_err());

        let map = compile_heap_map_runtime_tier(HeapMapRuntimeTier::Slots8).unwrap();
        let large = compile_heap_map_runtime_tier(HeapMapRuntimeTier::Slots16).unwrap();
        assert!(bind_typed_set_runtime(&map, &retained.bytes).is_err());
        assert!(bind_typed_set_runtime(&large, &retained.bytes).is_err());
        retained.check().unwrap();
        candidate.bind_linked_image(&retained.bytes).unwrap();
        assert_eq!(
            bind_typed_set_runtime(&runtime, &retained.bytes).unwrap(),
            EXPECTED
        );
        retained.finish().unwrap();
    }
}
