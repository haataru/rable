//! Private closed ET_REL layout scaffold. Relative calls inside one already
//! bound text section can remain resolved: moving the whole section preserves
//! their displacements. This component grants no function/ABI/source admission,
//! external symbol authority, object publication or host execution.

use std::collections::BTreeSet;

const HEADER: usize = 64;
const SHDR: usize = 64;
const SECTION_COUNT: usize = 7;
const SYM: usize = 24;
const TEXT_LIMIT: usize = 1024 * 1024;
const FUNCTION_LIMIT: usize = 64;
const ENTRY: &str = "rable_entry";
const SCALAR_ENTRY: &str = "rable_entry_scalar";
/// Reserved synthetic wrapper identity, never an original source function.
pub(super) const SCALAR_WRAPPER_ID: usize = 63;
const IDENT: [u8; 16] = [0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
const SH_NAMES: &[u8] = b"\0.text\0.rela.text\0.symtab\0.strtab\0.shstrtab\0.note.GNU-stack\0";

/// Source-ID range from an independently checked native artifact, not a
/// function signature or proof. Ranges must partition all emitted text;
/// linker padding and overlapping/interior target aliases are absent.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct FunctionRange {
    pub(super) source_id: usize,
    pub(super) start: usize,
    pub(super) end: usize,
}

/// Read-only emitter inputs. A future proof-owned freestanding gate must
/// derive these from its admitted graph and ABI; accepting this layout alone
/// does not make the exported function callable or source-correct.
#[derive(Clone, Copy)]
pub(super) struct ClosedText<'a> {
    pub(super) text: &'a [u8],
    pub(super) functions: &'a [FunctionRange],
    pub(super) entry_id: usize,
}

fn bounds(input: ClosedText<'_>) -> Result<(), String> {
    if !(1..=TEXT_LIMIT).contains(&input.text.len())
        || !(1..=FUNCTION_LIMIT).contains(&input.functions.len())
    {
        return Err("O0 object text or function catalog outside private bounds".into());
    }
    let mut ids = BTreeSet::new();
    let mut offset = 0;
    for r in input.functions {
        if r.source_id >= FUNCTION_LIMIT
            || !ids.insert(r.source_id)
            || r.start != offset
            || r.end <= r.start
            || r.end > input.text.len()
        {
            return Err("O0 object function range partition/identity differs".into());
        }
        offset = r.end;
    }
    if offset != input.text.len() || !ids.contains(&input.entry_id) {
        return Err("O0 object entry or exact text extent missing".into());
    }
    Ok(())
}

fn symbol_order(input: ClosedText<'_>, export: &str) -> Vec<(FunctionRange, String, bool)> {
    let mut out: Vec<_> = input
        .functions
        .iter()
        .filter(|r| r.source_id != input.entry_id)
        .map(|&r| (r, format!("rable_fn_{}", r.source_id), false))
        .collect();
    out.sort_by_key(|(r, _, _)| r.source_id);
    // The verified entry can be declared anywhere in the original graph;
    // ELF requires local symbols before global ones, not address order.
    let entry = *input
        .functions
        .iter()
        .find(|r| r.source_id == input.entry_id)
        .expect("checked entry catalog");
    out.push((entry, export.to_owned(), true));
    out
}

fn aligned(n: usize, align: usize) -> Result<usize, String> {
    n.checked_add(align - 1)
        .map(|v| v & !(align - 1))
        .ok_or_else(|| "O0 object alignment overflow".into())
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Section {
    name: u32,
    kind: u32,
    flags: u64,
    address: u64,
    offset: u64,
    size: u64,
    link: u32,
    info: u32,
    align: u64,
    stride: u64,
}

fn set(dst: &mut [u8], at: usize, bytes: &[u8]) {
    dst[at..at + bytes.len()].copy_from_slice(bytes);
}
fn write_section(dst: &mut [u8], s: Section) {
    set(dst, 0, &s.name.to_le_bytes());
    set(dst, 4, &s.kind.to_le_bytes());
    set(dst, 8, &s.flags.to_le_bytes());
    set(dst, 16, &s.address.to_le_bytes());
    set(dst, 24, &s.offset.to_le_bytes());
    set(dst, 32, &s.size.to_le_bytes());
    set(dst, 40, &s.link.to_le_bytes());
    set(dst, 44, &s.info.to_le_bytes());
    set(dst, 48, &s.align.to_le_bytes());
    set(dst, 56, &s.stride.to_le_bytes());
}

/// Deterministically encode the first no-import, relocation-free ET_REL
/// envelope. The empty `.rela.text` makes future extensions explicit without
/// allowing unresolved or external calls today. All padding is zero.
pub(super) fn encode(input: ClosedText<'_>) -> Result<Vec<u8>, String> {
    encode_with_export(input, ENTRY)
}
fn scalar_bounds(input: ClosedText<'_>) -> Result<(), String> {
    bounds(input)?;
    if input.functions.len() != 2
        || input.entry_id != SCALAR_WRAPPER_ID
        || input.functions[0].source_id != SCALAR_WRAPPER_ID
        || input.functions[1].source_id >= SCALAR_WRAPPER_ID
    {
        return Err("O0 checked scalar object wrapper/source partition differs".into());
    }
    Ok(())
}
pub(super) fn encode_scalar(input: ClosedText<'_>) -> Result<Vec<u8>, String> {
    scalar_bounds(input)?;
    encode_with_export(input, SCALAR_ENTRY)
}
fn encode_with_export(input: ClosedText<'_>, export: &str) -> Result<Vec<u8>, String> {
    bounds(input)?;
    let order = symbol_order(input, export);
    let mut strings = vec![0];
    let mut symbols = vec![0; SYM];
    for (r, name, global) in order {
        let name_offset = u32::try_from(strings.len()).map_err(|_| "O0 symbol name extent")?;
        strings.extend_from_slice(name.as_bytes());
        strings.push(0);
        let mut sym = [0; SYM];
        set(&mut sym, 0, &name_offset.to_le_bytes());
        sym[4] = if global { 0x12 } else { 0x02 }; // STB_LOCAL/GLOBAL | STT_FUNC
        set(&mut sym, 6, &1u16.to_le_bytes()); // .text
        set(&mut sym, 8, &(r.start as u64).to_le_bytes());
        set(&mut sym, 16, &((r.end - r.start) as u64).to_le_bytes());
        symbols.extend_from_slice(&sym);
    }
    let mut image = vec![0; HEADER];
    let text_offset = image.len();
    image.extend_from_slice(input.text);
    // Empty .rela.text shares the following aligned symbol-table offset.
    let rela_offset = aligned(image.len(), 8)?;
    image.resize(rela_offset, 0);
    let sym_offset = image.len();
    image.extend_from_slice(&symbols);
    let str_offset = image.len();
    image.extend_from_slice(&strings);
    let names_offset = image.len();
    image.extend_from_slice(SH_NAMES);
    let note_offset = image.len();
    let shoff = aligned(image.len(), 8)?;
    let extent = shoff
        .checked_add(SHDR * SECTION_COUNT)
        .ok_or("O0 object section table extent overflow")?;
    image.resize(extent, 0);
    set(&mut image, 0, &IDENT);
    set(&mut image, 16, &1u16.to_le_bytes()); // ET_REL
    set(&mut image, 18, &62u16.to_le_bytes());
    set(&mut image, 20, &1u32.to_le_bytes());
    set(&mut image, 40, &(shoff as u64).to_le_bytes());
    set(&mut image, 52, &(HEADER as u16).to_le_bytes());
    set(&mut image, 58, &(SHDR as u16).to_le_bytes());
    set(&mut image, 60, &(SECTION_COUNT as u16).to_le_bytes());
    set(&mut image, 62, &5u16.to_le_bytes()); // section-name table
    let sections = [
        Section::default(),
        Section {
            name: 1,
            kind: 1,
            flags: 6,
            offset: text_offset as u64,
            size: input.text.len() as u64,
            align: 16,
            ..Section::default()
        },
        Section {
            name: 7,
            kind: 4,
            flags: 0x40,
            offset: rela_offset as u64,
            link: 3,
            info: 1,
            align: 8,
            stride: 24,
            ..Section::default()
        },
        Section {
            name: 18,
            kind: 2,
            offset: sym_offset as u64,
            size: symbols.len() as u64,
            link: 4,
            info: input.functions.len() as u32,
            align: 8,
            stride: 24,
            ..Section::default()
        },
        Section {
            name: 26,
            kind: 3,
            offset: str_offset as u64,
            size: strings.len() as u64,
            align: 1,
            ..Section::default()
        },
        Section {
            name: 34,
            kind: 3,
            offset: names_offset as u64,
            size: SH_NAMES.len() as u64,
            align: 1,
            ..Section::default()
        },
        Section {
            name: 44,
            kind: 1,
            offset: note_offset as u64,
            align: 1,
            ..Section::default()
        },
    ];
    let (rows, tail) = image[shoff..].as_chunks_mut::<SHDR>();
    if !tail.is_empty() || rows.len() != SECTION_COUNT {
        return Err("O0 object encoded section table extent differs".into());
    }
    for (at, s) in rows.iter_mut().zip(sections) {
        write_section(at, s);
    }
    validate_with_export(&image, input, export)?;
    Ok(image)
}

fn read<const N: usize>(bytes: &[u8], at: usize) -> Result<[u8; N], String> {
    let end = at.checked_add(N).ok_or("O0 object field offset overflow")?;
    bytes
        .get(at..end)
        .ok_or("O0 object truncated field")?
        .try_into()
        .map_err(|_| "O0 object field extent".into())
}
fn u16_at(bytes: &[u8], at: usize) -> Result<u16, String> {
    Ok(u16::from_le_bytes(read(bytes, at)?))
}
fn u32_at(bytes: &[u8], at: usize) -> Result<u32, String> {
    Ok(u32::from_le_bytes(read(bytes, at)?))
}
fn u64_at(bytes: &[u8], at: usize) -> Result<u64, String> {
    Ok(u64::from_le_bytes(read(bytes, at)?))
}
fn read_section(bytes: &[u8]) -> Result<Section, String> {
    Ok(Section {
        name: u32_at(bytes, 0)?,
        kind: u32_at(bytes, 4)?,
        flags: u64_at(bytes, 8)?,
        address: u64_at(bytes, 16)?,
        offset: u64_at(bytes, 24)?,
        size: u64_at(bytes, 32)?,
        link: u32_at(bytes, 40)?,
        info: u32_at(bytes, 44)?,
        align: u64_at(bytes, 48)?,
        stride: u64_at(bytes, 56)?,
    })
}

/// Independently parse the actual ELF header, section table, symbol and
/// string payload. No re-encoding to validate, no external parser or tool.
/// Exact text/region binding is checked; source proof and instruction
/// semantics remain independent work at the enclosing admission boundary.
pub(super) fn validate(image: &[u8], input: ClosedText<'_>) -> Result<(), String> {
    validate_with_export(image, input, ENTRY)
}
pub(super) fn validate_scalar(image: &[u8], input: ClosedText<'_>) -> Result<(), String> {
    scalar_bounds(input)?;
    validate_with_export(image, input, SCALAR_ENTRY)
}
fn validate_with_export(image: &[u8], input: ClosedText<'_>, export: &str) -> Result<(), String> {
    bounds(input)?;
    if image.get(..16) != Some(IDENT.as_slice())
        || u16_at(image, 16)? != 1
        || u16_at(image, 18)? != 62
        || u32_at(image, 20)? != 1
        || u64_at(image, 24)? != 0
        || u64_at(image, 32)? != 0
        || u32_at(image, 48)? != 0
        || u16_at(image, 52)? != 64
        || u16_at(image, 54)? != 0
        || u16_at(image, 56)? != 0
        || u16_at(image, 58)? != 64
        || u16_at(image, 60)? != 7
        || u16_at(image, 62)? != 5
    {
        return Err("O0 object exact ET_REL header differs".into());
    }
    let shoff = usize::try_from(u64_at(image, 40)?).map_err(|_| "O0 section table offset bound")?;
    if !shoff.is_multiple_of(8) || shoff.checked_add(7 * 64) != Some(image.len()) || shoff < 64 {
        return Err("O0 object section table extent differs".into());
    }
    let actual = image[shoff..]
        .as_chunks::<64>()
        .0
        .iter()
        .map(|s| read_section(s))
        .collect::<Result<Vec<_>, _>>()?;
    let text_end = 64 + input.text.len();
    let sym_at = aligned(text_end, 8)?;
    let sym_size = 24 * (input.functions.len() + 1);
    let str_at = sym_at + sym_size;
    let mut expected_names = vec![0];
    let mut expected_symbols = Vec::new();
    let mut locals: Vec<_> = input
        .functions
        .iter()
        .filter(|r| r.source_id != input.entry_id)
        .collect();
    locals.sort_by_key(|r| r.source_id);
    let entry = input
        .functions
        .iter()
        .find(|r| r.source_id == input.entry_id)
        .ok_or("O0 entry absent")?;
    for r in locals.into_iter().chain([entry]) {
        let global = r.source_id == input.entry_id;
        let name = if global {
            export.to_owned()
        } else {
            format!("rable_fn_{}", r.source_id)
        };
        expected_symbols.push((r, global, expected_names.len()));
        expected_names.extend(name.as_bytes());
        expected_names.push(0);
    }
    let shstr_at = str_at + expected_names.len();
    let note_at = shstr_at + SH_NAMES.len();
    if aligned(note_at, 8)? != shoff {
        return Err("O0 object canonical section order/extent differs".into());
    }
    let expected = [
        Section::default(),
        Section {
            name: 1,
            kind: 1,
            flags: 6,
            offset: 64,
            size: input.text.len() as u64,
            align: 16,
            ..Section::default()
        },
        Section {
            name: 7,
            kind: 4,
            flags: 0x40,
            offset: sym_at as u64,
            link: 3,
            info: 1,
            align: 8,
            stride: 24,
            ..Section::default()
        },
        Section {
            name: 18,
            kind: 2,
            offset: sym_at as u64,
            size: sym_size as u64,
            link: 4,
            info: input.functions.len() as u32,
            align: 8,
            stride: 24,
            ..Section::default()
        },
        Section {
            name: 26,
            kind: 3,
            offset: str_at as u64,
            size: expected_names.len() as u64,
            align: 1,
            ..Section::default()
        },
        Section {
            name: 34,
            kind: 3,
            offset: shstr_at as u64,
            size: SH_NAMES.len() as u64,
            align: 1,
            ..Section::default()
        },
        Section {
            name: 44,
            kind: 1,
            offset: note_at as u64,
            align: 1,
            ..Section::default()
        },
    ];
    if actual != expected
        || image.get(64..text_end) != Some(input.text)
        || image.get(str_at..shstr_at) != Some(expected_names.as_slice())
        || image.get(shstr_at..note_at) != Some(SH_NAMES)
        || image
            .get(text_end..sym_at)
            .is_none_or(|b| b.iter().any(|&v| v != 0))
        || image
            .get(note_at..shoff)
            .is_none_or(|b| b.iter().any(|&v| v != 0))
    {
        return Err("O0 object exact sections/strings/text/padding differ".into());
    }
    let syms = &image[sym_at..str_at];
    if syms[..24].iter().any(|&v| v != 0) {
        return Err("O0 object null symbol differs".into());
    }
    for (sym, (r, global, name)) in syms[24..].as_chunks::<24>().0.iter().zip(expected_symbols) {
        if u32_at(sym, 0)? != name as u32
            || sym[4] != if global { 0x12 } else { 0x02 }
            || sym[5] != 0
            || u16_at(sym, 6)? != 1
            || u64_at(sym, 8)? != r.start as u64
            || u64_at(sym, 16)? != (r.end - r.start) as u64
        {
            return Err("O0 object exact function symbol differs".into());
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: [u8; 9] = [0x90, 0xc3, 0x90, 0x90, 0xc3, 0x90, 0x90, 0x90, 0xc3];
    const RANGES: [FunctionRange; 3] = [
        FunctionRange {
            source_id: 4,
            start: 0,
            end: 2,
        },
        FunctionRange {
            source_id: 2,
            start: 2,
            end: 5,
        },
        FunctionRange {
            source_id: 0,
            start: 5,
            end: 9,
        },
    ];
    fn input() -> ClosedText<'static> {
        ClosedText {
            text: &TEXT,
            functions: &RANGES,
            entry_id: 4,
        }
    }

    #[test]
    fn o0_closed_object_deterministic_exact_header_sections_and_symbols() {
        let a = encode(input()).unwrap();
        assert_eq!(a, encode(input()).unwrap());
        assert_eq!(&a[..7], b"\x7fELF\x02\x01\x01");
        assert_eq!(&a[16..18], &1u16.to_le_bytes());
        assert_eq!(&a[64..73], &TEXT);
        let shoff = u64_at(&a, 40).unwrap() as usize;
        assert_eq!(a.len(), shoff + 7 * 64);
        let sym = read_section(&a[shoff + 3 * 64..shoff + 4 * 64]).unwrap();
        assert_eq!(sym.info, 3); // null, source IDs 0 and 2, then export 4
        let names = read_section(&a[shoff + 4 * 64..shoff + 5 * 64]).unwrap();
        assert_eq!(
            &a[names.offset as usize..(names.offset + names.size) as usize],
            b"\0rable_fn_0\0rable_fn_2\0rable_entry\0"
        );
        validate(&a, input()).unwrap();
        assert!(
            validate(
                &a,
                ClosedText {
                    entry_id: 2,
                    ..input()
                }
            )
            .is_err()
        );
    }

    #[test]
    fn o0_closed_object_rejects_all_single_byte_tampering_and_truncations() {
        let good = encode(input()).unwrap();
        for at in 0..good.len() {
            let mut bad = good.clone();
            bad[at] ^= 1;
            assert!(validate(&bad, input()).is_err(), "byte {at}");
        }
        for len in 0..good.len() {
            assert!(validate(&good[..len], input()).is_err());
        }
        let mut bad = good;
        bad.push(0);
        assert!(validate(&bad, input()).is_err());
    }

    #[test]
    fn o0_closed_object_rejects_bad_function_catalog_and_bound() {
        let good = encode(input()).unwrap();
        for bad in [
            [
                RANGES[0],
                FunctionRange {
                    source_id: 4,
                    ..RANGES[1]
                },
                RANGES[2],
            ],
            [
                RANGES[0],
                FunctionRange {
                    start: 1,
                    ..RANGES[1]
                },
                RANGES[2],
            ],
            [
                RANGES[0],
                FunctionRange {
                    start: 3,
                    ..RANGES[1]
                },
                RANGES[2],
            ],
            [
                RANGES[0],
                RANGES[1],
                FunctionRange {
                    end: 10,
                    ..RANGES[2]
                },
            ],
            [
                RANGES[0],
                RANGES[1],
                FunctionRange {
                    source_id: 64,
                    ..RANGES[2]
                },
            ],
        ] {
            let i = ClosedText {
                functions: &bad,
                ..input()
            };
            assert!(encode(i).is_err());
            assert!(validate(&good, i).is_err());
        }
        assert!(
            encode(ClosedText {
                entry_id: 9,
                ..input()
            })
            .is_err()
        );
        assert!(
            encode(ClosedText {
                functions: &[],
                ..input()
            })
            .is_err()
        );
        assert!(
            encode(ClosedText {
                text: &[],
                ..input()
            })
            .is_err()
        );
        let huge = vec![0; TEXT_LIMIT + 1];
        assert!(
            encode(ClosedText {
                text: &huge,
                ..input()
            })
            .is_err()
        );
    }
}
