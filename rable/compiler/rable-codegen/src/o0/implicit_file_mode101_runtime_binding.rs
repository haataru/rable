//! Exact original FileBuffer mode101 support-object/runtime correspondence.
//! Reuses the independently accepted original ET_REL mode101 catalog from
//! ed9e03ac/0451e949 (same compiler-owned provider), independently verifies
//! current object inventory/data/fields and one original FileBuffer caller.
//! No Fold/Report I/O, native execution, path or publication authority.
//! Semantic no-op alignment gaps only; no unique linker-fill theorem.
use super::fixed_runtime_image::{
    Load, bind_startup_for, bytes_at, elf_flags, loads, mapped, scalar, section_anchor,
    validate_unwind_and_inventory,
};
use super::implicit_file_owner_reloc::Candidate;
use object_reader::{
    Architecture, Endianness, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationFlags,
    RelocationTarget, SectionIndex, SectionKind, SymbolKind, read::elf::ElfFile64,
};
use std::collections::{BTreeMap, BTreeSet};
#[path = "implicit_file_mode101_sites.rs"]
mod sites;
type Elf<'a> = ElfFile64<'a, Endianness>;
type R<T> = Result<T, String>;
fn err(why: &str) -> String {
    format!("own O0 original combined File runtime correspondence: {why}")
}

const STATE: &str = "_RNvCs8tFfT33ip8h_7runtime5STATE";
const FILES: &str = "_RNvNtCs8tFfT33ip8h_7runtime15file_capability5FILES";
const STRINGS: &[u8] = b"\0/proc/self/fd\0";
const TABLE_NAMES: [&str; 3] = [
    ".rodata..Lswitch.table._RNvCs8tFfT33ip8h_7runtime10valid_utf8",
    ".rodata..Lswitch.table._RNvCs8tFfT33ip8h_7runtime10valid_utf8.1",
    ".rodata..Lswitch.table._RNvCs8tFfT33ip8h_7runtime10valid_utf8.2",
];
const TABLES: [[u8; 21]; 3] = [
    [
        2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 0, 0, 3,
    ],
    [
        160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 144, 0, 0, 0, 128,
    ],
    [
        191, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 159, 0, 0, 191, 0, 0, 0, 143,
    ],
];
fn require(ok: bool, why: &str) -> R<()> {
    if ok { Ok(()) } else { Err(err(why)) }
}
fn parse(bytes: &[u8], kind: ObjectKind) -> R<Elf<'_>> {
    let file = Elf::parse(bytes).map_err(|why| why.to_string())?;
    require(
        file.kind() == kind
            && file.architecture() == Architecture::X86_64
            && file.is_64()
            && file.is_little_endian(),
        "exact mode101 ELF envelope",
    )?;
    Ok(file)
}
fn named<'a, 'b>(
    file: &'b Elf<'a>,
    name: &str,
) -> R<object_reader::read::elf::ElfSymbol64<'a, 'b, Endianness>> {
    let mut list = file.symbols().filter(|s| s.name() == Ok(name));
    let s = list.next().ok_or_else(|| err("missing fixed symbol"))?;
    require(
        list.next().is_none() && s.is_definition() && !s.is_weak(),
        "fixed symbol identity",
    )?;
    Ok(s)
}
fn section<'a, 'b>(
    file: &'b Elf<'a>,
    index: usize,
) -> R<object_reader::read::elf::ElfSection64<'a, 'b, Endianness>> {
    file.section_by_index(SectionIndex(index))
        .map_err(|why| why.to_string())
}
fn mapped_section<'a>(
    file: &Elf<'a>,
    image: &'a [u8],
    l: &[Load],
    name: &str,
    flags: u64,
    elf: u64,
) -> R<(u64, &'a [u8], SectionIndex)> {
    let s = file
        .section_by_name(name)
        .ok_or_else(|| err("missing fixed linked section"))?;
    // Check *file-range identity* before comparing bytes. An equal copy
    // elsewhere in the file is not the section the loader maps.
    let align = match name {
        ".text" => 16,
        ".rodata" | ".eh_frame" | ".data" => 8,
        _ => return Err(err("unsupported fixed linked section")),
    };
    let address = s.address();
    let size = s.size();
    let (offset, file_size) = s
        .file_range()
        .ok_or_else(|| err("linked fixed section lacks a file range"))?;
    let end = address
        .checked_add(size)
        .ok_or_else(|| err("linked fixed section address overflow"))?;
    let mut covering = l
        .iter()
        .filter(|load| address >= load.address && end <= load.end);
    let load = covering
        .next()
        .ok_or_else(|| err("linked fixed section lacks a covering load"))?;
    let delta = address
        .checked_sub(load.address)
        .ok_or_else(|| err("linked fixed section address delta"))?;
    let expected_offset = load
        .offset
        .checked_add(delta)
        .ok_or_else(|| err("linked fixed section file offset overflow"))?;
    require(
        covering.next().is_none()
            && load.flags == flags
            && size != 0
            && file_size == size
            && delta.checked_add(size).is_some_and(|n| n <= load.file_size)
            && offset == expected_offset
            && s.align() == align
            && offset.is_multiple_of(align)
            && address.is_multiple_of(align)
            && elf_flags(s.flags(), elf),
        "fixed linked section file range/permissions differ from unique covering PT_LOAD",
    )?;
    let data = s.data().map_err(|why| why.to_string())?;
    require(
        size == data.len() as u64 && mapped(image, l, address, size, flags)? == data,
        "fixed linked section bytes",
    )?;
    Ok((s.address(), data, s.index()))
}
fn original(bytes: &[u8]) -> R<Elf<'_>> {
    let file = parse(bytes, ObjectKind::Relocatable)?;
    let funcs = sites::BUFFER;
    let (size, secs, syms) = (21088, 41, 37);
    require(
        bytes.len() == size && file.sections().count() == secs && file.symbols().count() == syms,
        "distinct original object inventory",
    )?;
    let exports = funcs.iter().filter(|f| f.3).map(|f| f.0).collect();
    crate::buffer_link::validate_object(bytes, &BTreeSet::new(), &exports)?;
    let mut text = Vec::new();
    for &(name, index, size, global, rows) in funcs {
        let s = named(&file, name)?;
        let sec = section(&file, index)?;
        require(
            s.kind() == SymbolKind::Text
                && s.is_global() == global
                && s.address() == 0
                && s.size() == size as u64
                && s.section_index() == Some(sec.index())
                && sec.name() == Ok(format!(".text.{name}").as_str())
                && sec.kind() == SectionKind::Text
                && elf_flags(sec.flags(), 6)
                && sec.align() == 16
                && sec.address() == 0
                && sec.size() == size as u64,
            "original fixed function identity",
        )?;
        section_anchor(&file, sec.index())?;
        let body = sec.data().map_err(|why| why.to_string())?;
        let mut actual = Vec::new();
        let mut occupied = BTreeSet::new();
        for (off, r) in sec.relocations() {
            let RelocationTarget::Symbol(id) = r.target() else {
                return Err(err("non-symbol original field"));
            };
            let target = file.symbol_by_index(id).map_err(|why| why.to_string())?;
            let dst = target
                .section_index()
                .ok_or_else(|| err("original field target section"))?;
            let RelocationFlags::Elf { r_type } = r.flags() else {
                return Err(err("original field flags"));
            };
            require(
                section_anchor(&file, dst)? == id
                    && r.size() == 32
                    && !r.has_implicit_addend()
                    && bytes_at(body, off, 4)? == [0; 4]
                    && (off..off + 4).all(|n| occupied.insert(n)),
                "original field anchor/extent",
            )?;
            actual.push((off as usize, r_type, dst.0, r.addend()));
        }
        actual.sort_unstable();
        let mut want = rows.to_vec();
        want.sort_unstable();
        require(actual == want, "original exact mode101 relocation catalog")?;
        text.push(sec.index());
    }
    let data: Vec<_> = (31..=36).map(SectionIndex).collect();
    validate_unwind_and_inventory(&file, &text, &data)?;
    Ok(file)
}
fn source_data(file: &Elf<'_>, idx: usize, name: &str, shape: (u64, u64), bytes: &[u8]) -> R<()> {
    let sec = section(file, idx)?;
    require(
        sec.name() == Ok(name)
            && sec.address() == 0
            && sec.align() == shape.0
            && elf_flags(sec.flags(), shape.1)
            && sec.size() == bytes.len() as u64
            && sec.data().map_err(|why| why.to_string())? == bytes
            && sec.relocations().next().is_none(),
        "original mode101 data role/initializer",
    )?;
    section_anchor(file, sec.index())?;
    Ok(())
}
fn bind_data(
    file: &Elf<'_>,
    linked: &Elf<'_>,
    image: &[u8],
    l: &[Load],
) -> R<BTreeMap<usize, u64>> {
    let mut state = [0; 520];
    state[512] = 1;
    let mut files = [0; 392];
    files[384] = 1;
    let (base, data, idx) = mapped_section(linked, image, l, ".data", 6, 3)?;
    require(
        data.len() == 912 && data[..520] == state && data[520..] == files,
        "linked STATE/FILES initializer partition",
    )?;
    let mut bases = BTreeMap::new();
    for (name, sec, expected, address) in [
        (STATE, 31, state.as_slice(), base),
        (FILES, 33, files.as_slice(), base + 520),
    ] {
        source_data(file, sec, &format!(".data.{name}"), (8, 3), expected)?;
        let o = named(file, name)?;
        let s = named(linked, name)?;
        require(
            o.kind() == SymbolKind::Data
                && !o.is_global()
                && o.address() == 0
                && o.size() == expected.len() as u64
                && o.section_index() == Some(SectionIndex(sec))
                && s.kind() == SymbolKind::Data
                && !s.is_global()
                && s.address() == address
                && s.size() == o.size()
                && s.section_index() == Some(idx),
            "exact private state role",
        )?;
        bases.insert(sec, address);
    }
    source_data(file, 32, ".rodata.str1.1", (1, 50), STRINGS)?;
    let (ro, bytes, _) = mapped_section(linked, image, l, ".rodata", 4, 2)?;
    // The pinned linker merges the empty string with the final NUL of the
    // nonempty string, then aligns only the first table. No relocation value
    // or linked table scan is used to infer any of these bases.
    let mut projected = STRINGS[1..].to_vec();
    projected.resize(16, 0);
    for (i, (name, table)) in TABLE_NAMES.iter().zip(TABLES).enumerate() {
        let align = if i == 0 { 8 } else { 1 };
        source_data(file, 34 + i, name, (align, 2), &table)?;
        require(
            (ro + projected.len() as u64).is_multiple_of(align),
            "linked table alignment",
        )?;
        bases.insert(34 + i, ro + projected.len() as u64);
        projected.extend(table);
    }
    require(
        ro.is_multiple_of(8) && bytes == projected,
        "linked original string/table bytes and padding",
    )?;
    // Special merged string resolution is handled in relocation arithmetic.
    bases.insert(32, ro);
    Ok(bases)
}
fn linked_func<'a>(
    file: &Elf<'a>,
    image: &'a [u8],
    l: &[Load],
    name: &str,
    global: bool,
    size: usize,
) -> R<(u64, &'a [u8])> {
    let s = named(file, name)?;
    let sec = file
        .section_by_name(".text")
        .ok_or_else(|| err("linked text missing"))?;
    require(
        s.kind() == SymbolKind::Text
            && s.is_global() == global
            && s.size() == size as u64
            && s.section_index() == Some(sec.index()),
        "linked original function identity",
    )?;
    let body = sec
        .data_range(s.address(), s.size())
        .map_err(|why| why.to_string())?
        .ok_or_else(|| err("linked function extent"))?;
    require(
        mapped(image, l, s.address(), s.size(), 5)? == body,
        "linked function loader mapping",
    )?;
    Ok((s.address(), body))
}
fn word(kind: u32, anchor: u64, addend: i64, place: u64) -> R<[u8; 4]> {
    let value = i128::from(anchor) + i128::from(addend);
    match kind {
        2 | 4 => i32::try_from(value - i128::from(place))
            .map(i32::to_le_bytes)
            .map_err(|_| err("relative field overflow")),
        10 => u32::try_from(value)
            .map(u32::to_le_bytes)
            .map_err(|_| err("absolute field overflow")),
        11 => i32::try_from(value)
            .map(i32::to_le_bytes)
            .map_err(|_| err("signed field overflow")),
        _ => Err(err("unsupported mode101 field")),
    }
}
type Ranges<'a> = BTreeMap<&'a str, (u64, u64)>;
fn record<'a>(names: &mut Ranges<'a>, name: &'a str, addr: u64, size: usize) -> R<()> {
    let end = addr
        .checked_add(size as u64)
        .ok_or_else(|| err("linked function overflow"))?;
    require(
        size != 0
            && names.values().all(|&(a, b)| addr >= b || end <= a)
            && names.insert(name, (addr, end)).is_none(),
        "linked text definitions overlap",
    )?;
    Ok(())
}
/// Independent bounded decoder for the canonical x86 alignment NOP family.
/// Optional operand-size prefixes and a single CS segment override on the
/// multibyte /0 NOP are inert. Only the canonical zero-displacement forms are
/// admitted here, not general instructions, branch-over-padding, or arbitrary
/// memory addressing. The instruction stream is never executed.
fn nop_padding(mut bytes: &[u8]) -> R<()> {
    require(
        bytes.len() <= 15,
        "fixed alignment gap exceeds one 16-byte boundary",
    )?;
    const LONG: &[&[u8]] = &[
        &[0x0f, 0x1f, 0x00],
        &[0x0f, 0x1f, 0x40, 0x00],
        &[0x0f, 0x1f, 0x44, 0x00, 0x00],
        &[0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00],
        &[0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
    ];
    while !bytes.is_empty() {
        let mut prefixes = 0;
        let mut cs = false;
        while let Some(&next) = bytes.get(prefixes) {
            match next {
                0x66 => prefixes += 1,
                0x2e if !cs => {
                    cs = true;
                    prefixes += 1;
                }
                _ => break,
            }
        }
        let tail = &bytes[prefixes..];
        let width = if !cs && prefixes <= 1 && tail.starts_with(&[0x90]) {
            1
        } else {
            LONG.iter()
                .find(|code| tail.starts_with(code))
                .ok_or_else(|| err("non-canonical alignment NOP"))?
                .len()
        };
        let len = prefixes + width;
        require(
            len <= 15,
            "alignment instruction exceeds x86 instruction length",
        )?;
        bytes = &bytes[len..];
    }
    Ok(())
}

#[derive(Debug)]
struct TextLayout<'a> {
    base: u64,
    next: u64,
    bodies: Ranges<'a>,
    gaps: Vec<(u64, u64)>,
}
impl<'a> TextLayout<'a> {
    fn new(base: u64) -> Self {
        Self {
            base,
            next: base,
            bodies: BTreeMap::new(),
            gaps: Vec::new(),
        }
    }
    fn align(&mut self, alignment: u64) -> R<()> {
        require(
            alignment.is_power_of_two() && alignment <= 16,
            "original fixed text alignment",
        )?;
        let aligned = self
            .next
            .checked_next_multiple_of(alignment)
            .ok_or_else(|| err("text alignment overflow"))?;
        if aligned != self.next {
            self.gaps.push((self.next, aligned));
        }
        self.next = aligned;
        Ok(())
    }
    fn body(&mut self, name: &'a str, size: usize) -> R<()> {
        record(&mut self.bodies, name, self.next, size)?;
        self.next = self
            .next
            .checked_add(size as u64)
            .ok_or_else(|| err("text body layout overflow"))?;
        Ok(())
    }
    fn runtime(&mut self, file: &Elf<'_>, catalog: &[sites::Func]) -> R<()> {
        // Original nonempty input .text.* sections have the verified
        // compiler-owned order. No linked symbol address determines layout.
        let mut expected = catalog.iter();
        for sec in file
            .sections()
            .filter(|s| s.kind() == SectionKind::Text && s.size() != 0)
        {
            let &(name, index, size, _, _) = expected
                .next()
                .ok_or_else(|| err("extra original text section"))?;
            require(
                sec.index() == SectionIndex(index)
                    && sec.size() == size as u64
                    && sec.address() == 0,
                "original text section order/extent",
            )?;
            self.align(sec.align())?;
            self.body(name, size)?;
        }
        require(expected.next().is_none(), "original text section coverage")
    }
    fn check(&self, code: &[u8], actual: &Ranges<'_>) -> R<()> {
        require(
            self.base.checked_add(code.len() as u64) == Some(self.next) && &self.bodies == actual,
            "linked callable order, original section positions or text extent differs",
        )?;
        for &(lo, hi) in &self.gaps {
            let off = lo
                .checked_sub(self.base)
                .ok_or_else(|| err("padding starts before text"))?;
            let n = hi.checked_sub(lo).ok_or_else(|| err("padding extent"))?;
            nop_padding(bytes_at(code, off, n)?)?;
        }
        Ok(())
    }
}
fn bind_code(
    file: &Elf<'_>,
    linked: &Elf<'_>,
    image: &[u8],
    l: &[Load],
    funcs: &[sites::Func],
    mut bases: BTreeMap<usize, u64>,
    names: &mut Ranges<'_>,
) -> R<BTreeMap<usize, u64>> {
    for &(name, index, size, global, _) in funcs {
        let (addr, _) = linked_func(linked, image, l, name, global, size)?;
        record(names, name, addr, size)?;
        require(
            bases.insert(index, addr).is_none(),
            "original function base aliases data",
        )?;
    }
    for &(name, index, size, global, fields) in funcs {
        let (addr, body) = linked_func(linked, image, l, name, global, size)?;
        let mut expected = section(file, index)?
            .data()
            .map_err(|why| why.to_string())?
            .to_vec();
        for &(off, kind, target, addend) in fields {
            let base = *bases
                .get(&target)
                .ok_or_else(|| err("unknown original target role"))?;
            let (anchor, delta) = if target == 32 {
                match (kind, addend) {
                    (10, 0) => (base + 13, 0),
                    (10, 1) => (base, 0),
                    _ => return Err(err("merged string relocation role")),
                }
            } else {
                (base, addend)
            };
            expected[off..off + 4].copy_from_slice(&word(kind, anchor, delta, addr + off as u64)?);
        }
        require(
            body == expected,
            "linked runtime byte/relocation correspondence",
        )?;
    }
    Ok(bases)
}
fn append_unwind(
    file: &Elf<'_>,
    base: u64,
    output: &mut Vec<u8>,
    bases: &BTreeMap<usize, u64>,
) -> R<()> {
    let sec = file
        .section_by_name(".eh_frame")
        .ok_or_else(|| err("original unwind missing"))?;
    let old = sec.data().map_err(|why| why.to_string())?;
    let start = 0;
    require(old.len() == 456, "original unwind size")?;
    const CIE: [u8; 24] = [
        20, 0, 0, 0, 0, 0, 0, 0, 1, 122, 82, 0, 1, 120, 16, 1, 27, 12, 7, 8, 144, 1, 0, 0,
    ];
    require(old[..24] == CIE, "distinct pinned CIE differs")?;
    let shift = output
        .len()
        .checked_sub(start)
        .ok_or_else(|| err("unwind merge offset"))?;
    output.extend(&old[start..]);
    // Independently project the original CIE/FDE records: one shared CIE,
    // FDE CIE backward offset adjusts by the merged-object displacement.
    let mut off = 24usize;
    let mut fields = BTreeMap::new();
    let mut order = sites::BUFFER.iter();
    while off < old.len() {
        let len = u32::from_le_bytes(
            old.get(off..off + 4)
                .ok_or_else(|| err("FDE length"))?
                .try_into()
                .unwrap(),
        ) as usize;
        require(
            len >= 12 && off + 4 + len <= old.len(),
            "original FDE extent",
        )?;
        let ptr = u32::from_le_bytes(old[off + 4..off + 8].try_into().unwrap()) as usize;
        require(ptr == off + 4, "original FDE CIE reference")?;
        let i = off + 4 + shift;
        output[i..i + 4].copy_from_slice(&(i as u32).to_le_bytes());
        let (_, index, size, _, _) = order.next().ok_or_else(|| err("extra original FDE"))?;
        let range = u32::from_le_bytes(old[off + 12..off + 16].try_into().unwrap()) as usize;
        require(range == *size, "original FDE function extent differs")?;
        fields.insert(off + 8, *index);
        off += 4 + len;
    }
    require(
        off == old.len() && order.next().is_none(),
        "original FDE coverage",
    )?;
    for (off, r) in sec.relocations() {
        let RelocationTarget::Symbol(id) = r.target() else {
            return Err(err("unwind target"));
        };
        let sym = file.symbol_by_index(id).map_err(|why| why.to_string())?;
        let target = sym.section_index().ok_or_else(|| err("unwind section"))?;
        require(
            fields.remove(&(off as usize)) == Some(target.0),
            "original FDE location field",
        )?;
        let addr = *bases
            .get(&target.0)
            .ok_or_else(|| err("original FDE text role"))?;
        let place = off as usize + shift;
        output[place..place + 4].copy_from_slice(&word(2, addr, 0, base + place as u64)?);
    }
    require(fields.is_empty(), "original FDE relocation coverage")
}
/// Exact original one-caller mode101. Source-derived caller checked by its
/// existing exact ET_REL/E8 binder in addition to mapped callable layout.
pub(super) fn bind_mode101_file_runtime(
    candidate: &Candidate<'_>,
    runtime: &[u8],
    image: &[u8],
) -> R<()> {
    let config = candidate.config();
    require(
        config.utf8 && config.path_valid && !config.bulk,
        "not original mode101",
    )?;
    candidate.validate_fixed_runtime(runtime)?;
    candidate.bind_linked_image(image)?;
    let r = original(runtime)?;
    let l = loads(image)?;
    let f = parse(image, ObjectKind::Executable)?;
    bind_startup_for(image, sites::BUFFER.iter().filter(|f| f.3).map(|f| f.0))?;
    let (text, code, _) = mapped_section(&f, image, &l, ".text", 5, 6)?;
    let (ro, readonly, _) = mapped_section(&f, image, &l, ".rodata", 4, 2)?;
    let (unwind, actual_unwind, _) = mapped_section(&f, image, &l, ".eh_frame", 4, 2)?;
    let (data, writable, _) = mapped_section(&f, image, &l, ".data", 6, 3)?;
    require(
        l.len() == 4
            && l.iter().any(|a| {
                a.flags == 5
                    && a.address == text
                    && a.file_size == code.len() as u64
                    && a.end == text + a.file_size
            })
            && l.iter().any(|a| {
                a.flags == 6
                    && a.address == data
                    && a.file_size == writable.len() as u64
                    && a.end == data + a.file_size
            })
            && l.iter().any(|a| {
                a.flags == 4
                    && a.address == ro
                    && a.end == unwind + actual_unwind.len() as u64
                    && a.end == ro + a.file_size
            })
            && unwind == ro + 80
            && readonly.len() == 79
            && mapped(image, &l, ro + 79, 1, 4)? == [0],
        "exact linked mode101 load partition",
    )?;
    let headers = scalar(image, 32, 8)?
        .checked_add(scalar(image, 54, 2)? * scalar(image, 56, 2)?)
        .ok_or_else(|| err("header extent overflow"))?;
    require(
        l.iter().any(|a| {
            a.flags == 4
                && a.offset == 0
                && a.address == 0x400000
                && a.file_size == headers
                && a.end == a.address + headers
        }),
        "exact linked header load",
    )?;
    require(
        f.symbols()
            .filter(|s| s.is_definition() && s.kind() == SymbolKind::Data)
            .count()
            == 2,
        "linked data symbol inventory",
    )?;
    let allocated = f
        .sections()
        .filter(|s| matches!(s.flags(),object_reader::SectionFlags::Elf{sh_flags} if sh_flags&2!=0))
        .map(|s| s.name().map_err(|why| why.to_string()))
        .collect::<R<BTreeSet<_>>>()?;
    require(
        allocated == [".text", ".rodata", ".eh_frame", ".data"].into() && f.sections().filter(|s| matches!(s.flags(),object_reader::SectionFlags::Elf{sh_flags} if sh_flags&2!=0)).count()==4,
        "linked allocated inventory",
    )?;
    let mut all = Ranges::new();
    let (entry, _) = linked_func(&f, image, &l, "_start", true, 17)?;
    record(&mut all, "_start", entry, 17)?;
    let bases = bind_code(
        &r,
        &f,
        image,
        &l,
        sites::BUFFER,
        bind_data(&r, &f, image, &l)?,
        &mut all,
    )?;
    let body_bytes = candidate.emission().body.bytes.len();
    let (main, _) = linked_func(&f, image, &l, "rable_main", true, body_bytes)?;
    record(&mut all, "rable_main", main, body_bytes)?;
    let actual = f
        .symbols()
        .filter(|s| s.is_definition() && s.kind() == SymbolKind::Text)
        .map(|s| s.name().map_err(|why| why.to_string()))
        .collect::<R<Vec<_>>>()?;
    require(
        actual.len() == all.len() && actual.iter().all(|n| all.contains_key(n)),
        "linked exact original File text inventory",
    )?;
    let caller = parse(candidate.object(), ObjectKind::Relocatable)?;
    let contiguous = caller
        .section_by_name(".text")
        .ok_or_else(|| err("original File caller text missing"))?;
    require(
        contiguous.size() == body_bytes as u64
            && contiguous.address() == 0
            && contiguous.align() == 16,
        "original File caller text geometry",
    )?;
    let mut layout = TextLayout::new(text);
    layout.body("_start", 17)?;
    layout.align(contiguous.align())?;
    layout.body("rable_main", body_bytes)?;
    layout.runtime(&r, sites::BUFFER)?;
    layout.check(code, &all)?;
    let mut expected = Vec::new();
    append_unwind(&r, unwind, &mut expected, &bases)?;
    require(
        actual_unwind == expected,
        "linked original File unwind correspondence",
    )
}

#[test]
fn actual_current_original_file_mode101_compiler_object_exact_metadata_no_link() {
    let runtime =
        crate::buffer_link::compile_buffer_runtime_config(true, false, true, true).unwrap();
    let file = original(&runtime).unwrap();
    let mut state = [0; 520];
    state[512] = 1;
    let mut files = [0; 392];
    files[384] = 1;
    source_data(&file, 31, &format!(".data.{STATE}"), (8, 3), &state).unwrap();
    source_data(&file, 32, ".rodata.str1.1", (1, 50), STRINGS).unwrap();
    source_data(&file, 33, &format!(".data.{FILES}"), (8, 3), &files).unwrap();
    for (i, (name, table)) in TABLE_NAMES.iter().zip(TABLES).enumerate() {
        source_data(&file, 34 + i, name, (if i == 0 { 8 } else { 1 }, 2), &table).unwrap();
    }
    assert_eq!(sites::BUFFER.len(), 14);
    assert_eq!(sites::BUFFER.iter().map(|f| f.4.len()).sum::<usize>(), 346);
    assert_eq!(file.section_by_name(".eh_frame").unwrap().size(), 456);
    eprintln!(
        "original File mode101 compiler-owned ET_REL {}B/{} sections/{} symbols/14 text incl local helper/346 text fields",
        runtime.len(),
        file.sections().count(),
        file.symbols().count()
    );
    // Separate originally selected runtime modes cannot impersonate mode101.
    for (utf8, path_valid) in [(false, false), (false, true), (true, false)] {
        let other =
            crate::buffer_link::compile_buffer_runtime_config(utf8, false, true, path_valid)
                .unwrap();
        assert!(original(&other).is_err());
    }
}

#[cfg(test)]
pub(super) fn reject_mode101_mutations(candidate: &Candidate<'_>, runtime: &[u8], image: &[u8]) {
    let linked = parse(image, ObjectKind::Executable).unwrap();
    let l = loads(image).unwrap();
    let r = original(runtime).unwrap();
    let mut fields = 0;
    for &(name, _, size, global, rows) in sites::BUFFER {
        let (addr, _) = linked_func(&linked, image, &l, name, global, size).unwrap();
        let text = l
            .iter()
            .find(|p| p.flags == 5 && addr >= p.address && addr < p.end)
            .unwrap();
        let offset = usize::try_from(text.offset + addr - text.address).unwrap();
        for &(at, _, _, _) in rows {
            let mut wrong = image.to_vec();
            wrong[offset + at] ^= 1;
            assert!(bind_mode101_file_runtime(candidate, runtime, &wrong).is_err());
            fields += 1;
        }
    }
    assert_eq!(fields, 346);
    let ro = linked.section_by_name(".rodata").unwrap();
    let raw = ro.file_range().unwrap().0 as usize;
    for offset in 0..79 {
        let mut wrong = image.to_vec();
        wrong[raw + offset] ^= 1;
        assert!(bind_mode101_file_runtime(candidate, runtime, &wrong).is_err());
    }
    // Same exact section bytes detached to a different file range: PT_LOAD
    // remains unchanged, so byte-only section comparison would accept it.
    for name in [".text", ".rodata", ".eh_frame", ".data"] {
        let section = linked.section_by_name(name).unwrap();
        let mut wrong = image.to_vec();
        let off = wrong.len() as u64;
        wrong.extend_from_slice(section.data().unwrap());
        let header = scalar(image, 40, 8).unwrap() as usize + section.index().0 * 64;
        wrong[header + 24..header + 32].copy_from_slice(&off.to_le_bytes());
        assert!(bind_mode101_file_runtime(candidate, runtime, &wrong).is_err());
    }
    // Actual local helper location/metadata is part of the closed order.
    let helper = sites::BUFFER[0];
    assert!(!helper.3);
    let (addr, _) = linked_func(&linked, image, &l, helper.0, helper.3, helper.2).unwrap();
    let text = l.iter().find(|p| p.flags == 5).unwrap();
    let offset = usize::try_from(text.offset + addr - text.address).unwrap();
    let mut wrong = image.to_vec();
    wrong[offset] ^= 1;
    assert!(bind_mode101_file_runtime(candidate, runtime, &wrong).is_err());
    assert_eq!(r.symbols().count(), 37);
    eprintln!(
        "mode101 original File held mutation controls: {fields} linked relocation fields, 79 rodata bytes, four detached identical sections and local helper body"
    );
}
