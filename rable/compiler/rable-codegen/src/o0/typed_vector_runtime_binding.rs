//! Exact relocation correspondence for the single compiler-owned plain ByteVec
//! runtime supporting typed Vector and scalar StreamLoop. Scalar StreamLoop
//! additionally binds the distinct fixed byte-I/O object.
//! The explicit typed-tail mutation mode adds only the measured ninth export.
//! This is not a verifier of arbitrary objects or the Rust compiler. The
//! original ET_REL is retained from the existing fixed compile mode, and
//! no linked byte is authorized by its eventual result alone.
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationFlags,
    RelocationTarget, SectionFlags, SectionIndex, SectionKind, SymbolIndex, SymbolKind,
    read::elf::ElfFile64,
};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
type Elf<'a> = ElfFile64<'a, object_reader::Endianness>;
const STATE_LEN: u64 = 520;
const STATE_NEXT: usize = 512;
const PC32: u32 = 2;
const ABS32: u32 = 10;
const ABS32S: u32 = 11;

fn err(reason: &str) -> String {
    format!("own O0 plain buffer runtime correspondence: {reason}")
}

fn bytes_at(bytes: &[u8], at: u64, len: u64) -> R<&[u8]> {
    let end = at
        .checked_add(len)
        .ok_or_else(|| err("byte extent overflow"))?;
    bytes
        .get(
            usize::try_from(at).map_err(|_| err("byte offset"))?
                ..usize::try_from(end).map_err(|_| err("byte end"))?,
        )
        .ok_or_else(|| err("byte extent outside retained image"))
}
fn scalar(bytes: &[u8], at: u64, len: u64) -> R<u64> {
    let mut word = [0; 8];
    word.get_mut(..usize::try_from(len).map_err(|_| err("word width"))?)
        .ok_or_else(|| err("word width"))?
        .copy_from_slice(bytes_at(bytes, at, len)?);
    Ok(u64::from_le_bytes(word))
}

#[derive(Clone, Copy, Debug)]
struct Load {
    address: u64,
    end: u64,
    offset: u64,
    file_size: u64,
    flags: u64,
}

// Independent view of the loader's extent/permissions, rather than assuming
// a symbol's section bytes are the bytes the machine will actually see.
fn loads(image: &[u8]) -> R<Vec<Load>> {
    let phoff = scalar(image, 32, 8)?;
    let stride = scalar(image, 54, 2)?;
    let count = scalar(image, 56, 2)?;
    if stride != 56 || count == 0 || count > 16 {
        return Err(err("unsupported program header inventory"));
    }
    let mut result = Vec::<Load>::new();
    let mut stack = false;
    for i in 0..count {
        let start = phoff
            .checked_add(i * stride)
            .ok_or_else(|| err("program header overflow"))?;
        let p = bytes_at(image, start, stride)?;
        let kind = scalar(p, 0, 4)?;
        let flags = scalar(p, 4, 4)?;
        let offset = scalar(p, 8, 8)?;
        let address = scalar(p, 16, 8)?;
        let file_size = scalar(p, 32, 8)?;
        let mem_size = scalar(p, 40, 8)?;
        let align = scalar(p, 48, 8)?;
        match kind {
            1 => {
                let end = address
                    .checked_add(mem_size)
                    .ok_or_else(|| err("load address overflow"))?;
                if !matches!(flags, 4..=6)
                    || mem_size == 0
                    || file_size > mem_size
                    || align == 0
                    || !align.is_power_of_two()
                    || address % align != offset % align
                    || result.iter().any(|r| address < r.end && r.address < end)
                {
                    return Err(err("load extent/permissions differ"));
                }
                bytes_at(image, offset, file_size)?;
                result.push(Load {
                    address,
                    end,
                    offset,
                    file_size,
                    flags,
                });
            }
            // Only the normal ld nonexecuting stack declaration is supported.
            0x6474_e551 if !stack && flags == 6 && file_size == 0 && mem_size == 0 => {
                stack = true;
            }
            _ => return Err(err("unexpected non-load program header")),
        }
    }
    if !stack
        || result.iter().filter(|r| r.flags == 6).count() != 1
        || result.iter().filter(|r| r.flags == 5).count() != 1
    {
        return Err(err("fixed private writable state/stack inventory differs"));
    }
    Ok(result)
}
fn mapped<'a>(image: &'a [u8], loads: &[Load], address: u64, len: u64, flags: u64) -> R<&'a [u8]> {
    let end = address
        .checked_add(len)
        .ok_or_else(|| err("mapped extent overflow"))?;
    let load = loads
        .iter()
        .find(|r| address >= r.address && end <= r.end)
        .ok_or_else(|| err("symbol unmapped"))?;
    let within = address - load.address;
    if load.flags != flags || within.checked_add(len).is_none_or(|n| n > load.file_size) {
        return Err(err("mapped symbol permissions or file extent differ"));
    }
    bytes_at(
        image,
        load.offset
            .checked_add(within)
            .ok_or_else(|| err("mapped offset overflow"))?,
        len,
    )
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct RuntimeCorrespondence {
    pub(super) functions: usize,
    pub(super) relative: usize,
    pub(super) absolute: usize,
    pub(super) signed_absolute: usize,
    pub(super) state_bytes: u64,
    pub(super) unwind_relocations: usize,
}
#[derive(Clone, Copy, Debug)]
struct Reloc {
    offset: usize,
    kind: u32,
    addend: i64,
}
struct Text<'a> {
    original: &'a [u8],
    section: SectionIndex,
    relocs: Vec<Reloc>,
}
struct Runtime<'a> {
    state_name: &'a str,
    state: &'a [u8],
    text: BTreeMap<&'a str, Text<'a>>,
    unwind_relocations: usize,
}
fn elf_flags(flags: SectionFlags, expected: u64) -> bool {
    flags == SectionFlags::Elf { sh_flags: expected }
}

fn section_anchor(file: &Elf<'_>, section: SectionIndex) -> R<SymbolIndex> {
    let mut found = file
        .symbols()
        .filter(|s| s.kind() == SymbolKind::Section && s.section_index() == Some(section));
    let s = found.next().ok_or_else(|| err("section anchor missing"))?;
    if found.next().is_some()
        || s.address() != 0
        || s.size() != 0
        || s.is_global()
        || s.is_weak()
        || s.name() != Ok("")
    {
        return Err(err("section anchor differs"));
    }
    Ok(s.index())
}

fn function<'a>(image: &Elf<'a>, name: &str) -> R<(u64, &'a [u8])> {
    let mut symbols = image.symbols().filter(|s| s.name() == Ok(name));
    let s = symbols
        .next()
        .ok_or_else(|| err("linked function missing"))?;
    if symbols.next().is_some()
        || !s.is_definition()
        || !s.is_global()
        || s.is_weak()
        || s.kind() != SymbolKind::Text
        || s.size() == 0
    {
        return Err(err("linked function symbol identity differs"));
    }
    let section = image
        .section_by_index(
            s.section_index()
                .ok_or_else(|| err("text section absent"))?,
        )
        .map_err(|why| why.to_string())?;
    if section.kind() != SectionKind::Text {
        return Err(err("linked function outside text"));
    }
    let body = section
        .data_range(s.address(), s.size())
        .map_err(|why| why.to_string())?
        .ok_or_else(|| err("linked function bytes absent"))?;
    Ok((s.address(), body))
}

pub(super) fn bind_startup(image: &[u8]) -> R<()> {
    let file = Elf::parse(image).map_err(|why| why.to_string())?;
    if file.kind() != ObjectKind::Executable
        || file.architecture() != Architecture::X86_64
        || !file.is_64()
        || !file.is_little_endian()
        || file.dynamic_symbols().next().is_some()
        || [".interp", ".dynamic", ".dynsym", ".dynstr"]
            .iter()
            .any(|name| file.section_by_name(name).is_some())
        || file.sections().any(|s| s.relocations().next().is_some())
    {
        return Err(err("linked static ELF envelope differs"));
    }
    let (entry, startup) = function(&file, "_start")?;
    let (main, _) = function(&file, "rable_main")?;
    let delta = i32::try_from(i128::from(main) - i128::from(entry) - 5)
        .map_err(|_| err("startup call span"))?;
    let mut expected = [
        0xe8, 0, 0, 0, 0, 0x48, 0x89, 0xc7, 0xb8, 0x3c, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b,
    ];
    expected[1..5].copy_from_slice(&delta.to_le_bytes());
    if entry != file.entry() || startup != expected {
        return Err(err("actual fixed startup or exact main target differs"));
    }
    // Require the complete original runtime export inventory in the held
    // image; the separate runtime binder additionally checks all text bytes,
    // exact relocations and the loader-visible private STATE initializer.
    for (name, _) in crate::buffer_link::FUNCTIONS {
        function(&file, name)?;
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum BufferRuntimeMode {
    Plain,
    #[cfg(feature = "own-o0-typed-mutation-model")]
    TypedTail,
}

impl BufferRuntimeMode {
    fn tail_name(self) -> Option<&'static str> {
        match self {
            Self::Plain => None,
            #[cfg(feature = "own-o0-typed-mutation-model")]
            Self::TypedTail => Some(super::reloc_object::TYPED_TRUNCATE_TAIL_NAME),
        }
    }
}

// Measured ONLY in the compiler-owned typed-tail runtime object (39c1
// metadata diagnostic): same 16 STATE slot handle tests and four signed
// fields. The new 4c 8b 81 context is permitted only at its exact tail site;
// it cannot widen the already admitted plain Vector/scalar contexts.
fn typed_tail_field(
    offset: usize,
    kind: u32,
    addend: i64,
    preceding: Option<&[u8]>,
) -> Option<i64> {
    const RELATIVE_OFFSETS: [usize; 16] = [
        0x13, 0x28, 0x3a, 0x4c, 0x5e, 0x70, 0x82, 0x90, 0x9e, 0xac, 0xba, 0xc8, 0xd6, 0xe4, 0xf2,
        0x100,
    ];
    match (kind, offset, addend, preceding) {
        (PC32, _, _, Some([0x48, 0x39, 0x3d])) => {
            let slot = RELATIVE_OFFSETS.iter().position(|&at| at == offset)? as i64;
            let position = slot * 32;
            (addend == position - 4).then_some(position)
        }
        (ABS32S, 0x109, 16, Some([0x4c, 0x8b, 0x81]))
        | (ABS32S, 0x145, 24, Some([0x48, 0x8b, 0x91]))
        | (ABS32S, 0x156, 8, Some([0x48, 0x8b, 0x91]))
        | (ABS32S, 0x17f, 24, Some([0x48, 0x89, 0xb9])) => Some(addend),
        _ => None,
    }
}

fn runtime_object(bytes: &[u8]) -> R<Runtime<'_>> {
    runtime_object_mode(bytes, BufferRuntimeMode::Plain)
}

fn runtime_object_mode(bytes: &[u8], mode: BufferRuntimeMode) -> R<Runtime<'_>> {
    let file = Elf::parse(bytes).map_err(|why| why.to_string())?;
    if file.kind() != ObjectKind::Relocatable
        || file.architecture() != Architecture::X86_64
        || !file.is_little_endian()
        || !file.is_64()
    {
        return Err(err("original runtime object envelope differs"));
    }
    let defs = file
        .symbols()
        .filter(|s| s.is_definition() && matches!(s.kind(), SymbolKind::Text | SymbolKind::Data))
        .collect::<Vec<_>>();
    let mut state_defs = defs.iter().filter(|s| s.kind() == SymbolKind::Data);
    let s = state_defs
        .next()
        .ok_or_else(|| err("STATE definition missing"))?;
    let state_name = s.name().map_err(|why| why.to_string())?;
    if state_defs.next().is_some()
        || s.is_global()
        || s.is_weak()
        || !state_name.ends_with("STATE")
        || s.address() != 0
        || s.size() != STATE_LEN
    {
        return Err(err("unique private STATE definition differs"));
    }
    let state_index = s
        .section_index()
        .ok_or_else(|| err("STATE section missing"))?;
    let state_section = file
        .section_by_index(state_index)
        .map_err(|why| why.to_string())?;
    let state = state_section.data().map_err(|why| why.to_string())?;
    if state_section.kind() != SectionKind::Data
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
        return Err(err("STATE initializer/section differs"));
    }
    let anchor = section_anchor(&file, state_index)?;
    let mut text = BTreeMap::new();
    let tail_name = mode.tail_name();
    for name in crate::buffer_link::FUNCTIONS
        .map(|(name, _)| name)
        .into_iter()
        .chain(tail_name)
    {
        let typed_tail = tail_name == Some(name);
        let mut found = defs.iter().filter(|s| s.name() == Ok(name));
        let s = found.next().ok_or_else(|| err("runtime function absent"))?;
        if found.next().is_some()
            || s.kind() != SymbolKind::Text
            || !s.is_global()
            || s.is_weak()
            || s.address() != 0
            || s.size() == 0
            || s.size() > 4096
            || (typed_tail && s.size() != 390)
        {
            return Err(err("runtime function identity differs"));
        }
        let index = s
            .section_index()
            .ok_or_else(|| err("runtime text absent"))?;
        let section = file
            .section_by_index(index)
            .map_err(|why| why.to_string())?;
        let original = section.data().map_err(|why| why.to_string())?;
        if section.kind() != SectionKind::Text
            || !elf_flags(section.flags(), 6)
            || section.name() != Ok(format!(".text.{name}").as_str())
            || section.address() != 0
            || section.size() != s.size()
            || original.len() as u64 != s.size()
        {
            return Err(err("runtime function section differs"));
        }
        let mut relocs = Vec::new();
        let mut occupied = BTreeSet::new();
        for (off, r) in section.relocations() {
            let RelocationFlags::Elf { r_type } = r.flags() else {
                return Err(err("unknown relocation encoding"));
            };
            let offset = usize::try_from(off).map_err(|_| err("runtime field offset"))?;
            let a = r.addend();
            let end = offset
                .checked_add(4)
                .filter(|n| *n <= original.len())
                .ok_or_else(|| err("runtime field outside original text"))?;
            // The observed compiler-owned ABI uses a table of 16 four-word
            // slots plus next_handle. PC32 may precede an immediate; account
            // for that extra byte, not just a generic -4 assumption.
            let preceding = offset.checked_sub(3).and_then(|n| original.get(n..offset));
            let field = if typed_tail {
                typed_tail_field(offset, r_type, a, preceding)
            } else {
                match (r_type, preceding) {
                    (PC32, Some([0x48, 0x83, 0x3d])) if original.get(end) == Some(&0) => a
                        .checked_add(5)
                        .filter(|v| (0..=480).contains(v) && v.rem_euclid(32) == 0),
                    (PC32, Some([0x48, 0x39, 0x3d])) => a
                        .checked_add(4)
                        .filter(|v| (0..=480).contains(v) && v.rem_euclid(32) == 0),
                    (PC32, Some([0x48, 0x8b, 0x05 | 0x15] | [0x48, 0xff, 0x05])) => {
                        a.checked_add(4).filter(|v| *v == STATE_NEXT as i64)
                    }
                    (ABS32, _)
                        if offset.checked_sub(1).and_then(|n| original.get(n)) == Some(&0xbb) =>
                    {
                        Some(a).filter(|v| (0..=480).contains(v) && v.rem_euclid(32) == 0)
                    }
                    (ABS32S, Some([0x48 | 0x49, 0x8b | 0x89 | 0x3b | 0x8d, modrm]))
                        if modrm & 0xc0 == 0x80 && modrm & 7 != 4 =>
                    {
                        Some(a).filter(|v| matches!(*v, 0 | 8 | 16 | 24))
                    }
                    _ => None,
                }
            };
            if r.target() != RelocationTarget::Symbol(anchor)
                || r.has_implicit_addend()
                || r.size() != 32
                || field
                    .is_none_or(|x| !(0..=STATE_NEXT as i64).contains(&x) || x.rem_euclid(8) != 0)
                || bytes_at(original, off, 4)? != [0; 4]
                || !(offset..end).all(|n| occupied.insert(n))
            {
                return Err(err(
                    "unsupported, overlapping or non-STATE runtime relocation",
                ));
            }
            relocs.push(Reloc {
                offset,
                kind: r_type,
                addend: a,
            });
        }
        if typed_tail
            && (relocs.len() != 20
                || relocs.iter().filter(|r| r.kind == PC32).count() != 16
                || relocs.iter().filter(|r| r.kind == ABS32S).count() != 4)
        {
            return Err(err("actual typed-tail relocation inventory differs"));
        }
        if relocs.is_empty()
            || text
                .insert(
                    name,
                    Text {
                        original,
                        section: index,
                        relocs,
                    },
                )
                .is_some()
        {
            return Err(err("empty or duplicate runtime relocation inventory"));
        }
    }
    if defs.len() != text.len() + 1 {
        return Err(err("unexpected original code or data definition"));
    }
    if tail_name.is_some() {
        let counts = |kind| {
            text.values()
                .flat_map(|t| &t.relocs)
                .filter(|r| r.kind == kind)
                .count()
        };
        if text.len() != 9 || (counts(PC32), counts(ABS32), counts(ABS32S)) != (147, 16, 22) {
            return Err(err(
                "actual compiler-owned typed-tail whole text inventory differs",
            ));
        }
    }
    validate_unwind_and_inventory(&file, &text, Some(state_index))?;
    Ok(Runtime {
        state_name,
        state,
        unwind_relocations: text.len(),
        text,
    })
}

fn validate_unwind_and_inventory(
    file: &Elf<'_>,
    text: &BTreeMap<&str, Text<'_>>,
    state_index: Option<SectionIndex>,
) -> R<()> {
    // The pinned Rust panic-abort object has unwind metadata only. Validate
    // the original metadata reference inventory but do not claim independent
    // linker rewriting of CIE/FDE records.
    let unwind = file
        .section_by_name(".eh_frame")
        .ok_or_else(|| err("original unwind metadata absent"))?;
    if !elf_flags(unwind.flags(), 2) {
        return Err(err("original unwind permissions differ"));
    }
    let mut unwind_anchors = text
        .values()
        .map(|t| section_anchor(file, t.section).map(|id| id.0))
        .collect::<R<BTreeSet<_>>>()?;
    let mut occupied = BTreeSet::new();
    for (off, r) in unwind.relocations() {
        let RelocationTarget::Symbol(target) = r.target() else {
            return Err(err("unexpected unwind relocation target"));
        };
        if r.flags() != (RelocationFlags::Elf { r_type: PC32 })
            || r.size() != 32
            || r.has_implicit_addend()
            || r.addend() != 0
            || bytes_at(unwind.data().map_err(|why| why.to_string())?, off, 4)? != [0; 4]
            || !(off..off + 4).all(|n| occupied.insert(n))
            || !unwind_anchors.remove(&target.0)
        {
            return Err(err("original unwind reference inventory differs"));
        }
    }
    if !unwind_anchors.is_empty() {
        return Err(err("missing original unwind references"));
    }
    for sec in file.sections() {
        if let SectionFlags::Elf { sh_flags } = sec.flags()
            && sh_flags & 2 != 0
            && sec.size() != 0
            && Some(sec.index()) != state_index
            && sec.index() != unwind.index()
            && !text.values().any(|t| t.section == sec.index())
        {
            return Err(err("unexpected original allocated section"));
        }
        if sec.relocations().next().is_some()
            && sec.index() != unwind.index()
            && !text.values().any(|t| t.section == sec.index())
        {
            return Err(err("unexpected original relocation section"));
        }
    }
    Ok(())
}

#[cfg(feature = "own-o0-scalar-stream-model")]
fn io_text(bytes: &[u8]) -> R<BTreeMap<&str, Text<'_>>> {
    let names = crate::io_link::IO_FUNCTIONS.map(|(name, _)| name).into();
    crate::buffer_link::validate_object(bytes, &BTreeSet::new(), &names)?;
    let file = Elf::parse(bytes).map_err(|why| why.to_string())?;
    let defs = file
        .symbols()
        .filter(|s| s.is_definition() && matches!(s.kind(), SymbolKind::Text | SymbolKind::Data))
        .collect::<Vec<_>>();
    let mut text = BTreeMap::new();
    for (name, _) in crate::io_link::IO_FUNCTIONS {
        let mut found = defs.iter().filter(|s| s.name() == Ok(name));
        let s = found
            .next()
            .ok_or_else(|| err("fixed byte-IO body absent"))?;
        let index = s
            .section_index()
            .ok_or_else(|| err("fixed byte-IO section absent"))?;
        let section = file
            .section_by_index(index)
            .map_err(|why| why.to_string())?;
        let original = section.data().map_err(|why| why.to_string())?;
        if found.next().is_some()
            || s.kind() != SymbolKind::Text
            || !s.is_global()
            || s.is_weak()
            || s.address() != 0
            || s.size() == 0
            || s.size() > 4096
            || section.kind() != SectionKind::Text
            || !elf_flags(section.flags(), 6)
            || section.name() != Ok(format!(".text.{name}").as_str())
            || section.address() != 0
            || section.size() != s.size()
            || original.len() as u64 != s.size()
            || section.relocations().next().is_some()
        {
            return Err(err(
                "fixed byte-IO identity or relocation-free text differs",
            ));
        }
        if text
            .insert(
                name,
                Text {
                    original,
                    section: index,
                    relocs: vec![],
                },
            )
            .is_some()
        {
            return Err(err("duplicate byte-IO function"));
        }
    }
    if defs.len() != text.len() {
        return Err(err("unexpected original byte-IO code or data"));
    }
    // The actual two PC32 records are in nonexecuted unwind metadata only.
    // The exact same independent reference/every-section inventory checker
    // excludes additional allocated objects or other relocation sections.
    validate_unwind_and_inventory(&file, &text, None)?;
    Ok(text)
}

fn relocate(r: Reloc, state: u64, text: u64) -> R<[u8; 4]> {
    let value = i128::from(state) + i128::from(r.addend);
    match r.kind {
        PC32 => i32::try_from(value - i128::from(text) - r.offset as i128)
            .map(i32::to_le_bytes)
            .map_err(|_| err("PC32 field overflow")),
        ABS32 => u32::try_from(value)
            .map(u32::to_le_bytes)
            .map_err(|_| err("absolute32 field overflow")),
        ABS32S => i32::try_from(value)
            .map(i32::to_le_bytes)
            .map_err(|_| err("signed absolute32 field overflow")),
        _ => Err(err("unsupported retained relocation kind")),
    }
}

/// Compare the exact compiler-owned object with the exact retained image.
/// Private: the proof-bound model is the only normal-library caller.
#[cfg(feature = "own-o0-typed-vector-model")]
pub(super) fn bind_fixed_runtime(runtime: &[u8], image: &[u8]) -> R<RuntimeCorrespondence> {
    bind_runtime(runtime_object(runtime)?, false, image)
}

/// Exact compiler-owned typed-tail mode from compile_mutation_runtime(Mixed).
/// The separate mode is selected explicitly; no plain/byte-IO/File runtime
/// object can enter it. All linked code, original fields and loader-visible
/// STATE must correspond, with the original unwind references accounted for.
#[cfg(feature = "own-o0-typed-mutation-model")]
pub(super) fn bind_typed_tail_runtime(runtime: &[u8], image: &[u8]) -> R<RuntimeCorrespondence> {
    let facts = bind_runtime(
        runtime_object_mode(runtime, BufferRuntimeMode::TypedTail)?,
        false,
        image,
    )?;
    if facts
        != (RuntimeCorrespondence {
            functions: 9,
            relative: 147,
            absolute: 16,
            signed_absolute: 22,
            state_bytes: STATE_LEN,
            unwind_relocations: 9,
        })
    {
        return Err(err("linked typed-tail relocation/STATE inventory differs"));
    }
    Ok(facts)
}

/// Only called on exact plain support compiled by the same embedded
/// compile_buffer_runtime(false, false) route as Vector, together with the
/// original compiler-owned byte-IO object. No File or bulk mode is admitted.
#[cfg(feature = "own-o0-scalar-stream-model")]
pub(super) fn bind_scalar_stream_runtime(
    buffer: &[u8],
    io: &[u8],
    image: &[u8],
) -> R<RuntimeCorrespondence> {
    let mut buffer = runtime_object(buffer)?;
    let io = io_text(io)?;
    buffer.unwind_relocations += io.len();
    for (name, text) in io {
        if buffer.text.insert(name, text).is_some() {
            return Err(err("overlapping plain buffer and byte-IO symbol"));
        }
    }
    bind_runtime(buffer, true, image)
}

fn bind_runtime(
    runtime: Runtime<'_>,
    scalar_stream: bool,
    image: &[u8],
) -> R<RuntimeCorrespondence> {
    let file = Elf::parse(image).map_err(|why| why.to_string())?;
    if file.kind() != ObjectKind::Executable
        || file.architecture() != Architecture::X86_64
        || !file.is_little_endian()
        || !file.is_64()
        || file.dynamic_symbols().next().is_some()
        || file.sections().any(|s| s.relocations().next().is_some())
    {
        return Err(err("linked static envelope differs"));
    }
    let loads = loads(image)?;
    let mut states = file
        .symbols()
        .filter(|s| s.name() == Ok(runtime.state_name));
    let s = states.next().ok_or_else(|| err("linked STATE missing"))?;
    let state = s.address();
    if states.next().is_some()
        || !s.is_definition()
        || s.kind() != SymbolKind::Data
        || s.is_global()
        || s.is_weak()
        || s.size() != STATE_LEN
        || !state.is_multiple_of(8)
    {
        return Err(err("linked private STATE identity differs"));
    }
    let state_sec = file
        .section_by_index(
            s.section_index()
                .ok_or_else(|| err("linked STATE section absent"))?,
        )
        .map_err(|why| why.to_string())?;
    if state_sec.kind() != SectionKind::Data
        || !elf_flags(state_sec.flags(), 3)
        || state_sec.address() != state
        || state_sec.size() != STATE_LEN
        || state_sec.data().map_err(|why| why.to_string())? != runtime.state
        || mapped(image, &loads, state, STATE_LEN, 6)? != runtime.state
    {
        return Err(err("linked STATE initializer/loaded extent differs"));
    }
    let writable = loads
        .iter()
        .find(|r| r.flags == 6)
        .ok_or_else(|| err("writable load absent"))?;
    // The exact fixed runtime has no source BSS or other allocated data.
    // Refuse any additional writable mapped bytes (including a zero tail).
    if writable.address != state
        || writable.file_size != STATE_LEN
        || writable.end - writable.address != STATE_LEN
    {
        return Err(err("unexpected writable data or BSS"));
    }
    let text_section = file
        .section_by_name(".text")
        .ok_or_else(|| err("linked text section missing"))?;
    let executable = loads
        .iter()
        .find(|r| r.flags == 5)
        .ok_or_else(|| err("executable load absent"))?;
    if text_section.kind() != SectionKind::Text
        || !elf_flags(text_section.flags(), 6)
        || text_section.address() != executable.address
        || text_section.size() != executable.end - executable.address
        || text_section.size() != executable.file_size
        || mapped(
            image,
            &loads,
            text_section.address(),
            text_section.size(),
            5,
        )? != text_section.data().map_err(|why| why.to_string())?
    {
        return Err(err("linked executable section/load extent differs"));
    }
    let mut facts = RuntimeCorrespondence {
        functions: 0,
        relative: 0,
        absolute: 0,
        signed_absolute: 0,
        state_bytes: STATE_LEN,
        unwind_relocations: runtime.unwind_relocations,
    };
    let mut intervals = Vec::<(u64, u64)>::new();
    let mut seen = BTreeSet::new();
    for s in file
        .symbols()
        .filter(|s| s.is_definition() && s.kind() == SymbolKind::Text)
    {
        let name = s.name().map_err(|why| why.to_string())?;
        if !seen.insert(name) || s.size() == 0 || s.is_weak() {
            return Err(err("linked text definition identity differs"));
        }
        let address = s.address();
        let end = address
            .checked_add(s.size())
            .ok_or_else(|| err("text extent overflow"))?;
        if intervals.iter().any(|&(a, b)| address < b && a < end) {
            return Err(err("linked function overlap"));
        }
        intervals.push((address, end));
        let sec = file
            .section_by_index(
                s.section_index()
                    .ok_or_else(|| err("linked text section absent"))?,
            )
            .map_err(|why| why.to_string())?;
        let body = sec
            .data_range(address, s.size())
            .map_err(|why| why.to_string())?
            .ok_or_else(|| err("linked body absent"))?;
        if sec.index() != text_section.index()
            || sec.kind() != SectionKind::Text
            || !elf_flags(sec.flags(), 6)
            || mapped(image, &loads, address, s.size(), 5)? != body
        {
            return Err(err("linked text section-to-load correspondence differs"));
        }
        if let Some(t) = runtime.text.get(name) {
            if !s.is_global() || body.len() != t.original.len() {
                return Err(err("linked runtime function identity/extent differs"));
            }
            let mut expected = t.original.to_vec();
            for &r in &t.relocs {
                expected[r.offset..r.offset + 4].copy_from_slice(&relocate(r, state, address)?);
                match r.kind {
                    PC32 => facts.relative += 1,
                    ABS32 => facts.absolute += 1,
                    ABS32S => facts.signed_absolute += 1,
                    _ => return Err(err("unexpected retained relocation")),
                }
            }
            if body != expected {
                return Err(err(
                    "linked runtime bytes differ outside exact relocation correspondence",
                ));
            }
            facts.functions += 1;
        } else if name != "_start"
            && name != "rable_main"
            && (scalar_stream || !name.starts_with("rable_resource_fn_"))
        {
            return Err(err("unexpected linked executable function"));
        }
    }
    if facts.functions != runtime.text.len()
        || !seen.contains("_start")
        || !seen.contains("rable_main")
    {
        return Err(err("linked runtime/startup/caller inventory incomplete"));
    }
    let unwind = file
        .section_by_name(".eh_frame")
        .ok_or_else(|| err("linked unwind metadata absent"))?;
    if !elf_flags(unwind.flags(), 2)
        || unwind.size() == 0
        || mapped(image, &loads, unwind.address(), unwind.size(), 4)?
            != unwind.data().map_err(|why| why.to_string())?
    {
        return Err(err(
            "linked unwind metadata is not read-only nonexecuted data",
        ));
    }
    for sec in file.sections() {
        if let SectionFlags::Elf { sh_flags } = sec.flags()
            && sh_flags & 2 != 0
            && sec.size() != 0
            && sec.index() != state_sec.index()
            && sec.index() != unwind.index()
            && sec.index() != text_section.index()
        {
            return Err(err("unexpected linked allocated nontext section"));
        }
    }
    Ok(facts)
}

#[cfg(all(test, feature = "own-o0-typed-vector-model"))]
mod tests {
    use super::*;
    use crate::o0::{
        typed_resource_abi::{TypedProfile, TypedResourceAbi},
        typed_vector_reloc::TypedVectorObject,
        typed_vector_retained::Retained,
    };
    use rable_logic::{
        prepare_composed_byte_graph, prepare_composed_typed_machine_layout, verify_sequence_module,
    };
    use rable_mir::owned_sequence;

    // Data-only mutation cases. Link only the compiler-owned original object;
    // all substitutions below are isolated in-memory copies, never launched.
    #[test]
    fn exact_fixed_vector_runtime_binding_rejects_relocation_and_state_differences_no_launch() {
        let source =
            include_str!("../../../rable-logic/tests/fixtures/typed_sample_fresh_take_return.rb");
        let source = owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
        let original = verify_sequence_module(&source).unwrap();
        let graph = prepare_composed_byte_graph(&original).unwrap();
        let plan = prepare_composed_typed_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Vector(&plan)).unwrap();
        let candidate = TypedVectorObject::build(&abi).unwrap();
        let runtime = crate::buffer_link::compile_buffer_runtime(false, false).unwrap();
        candidate.validate_fixed_runtime(&runtime).unwrap();
        let retained = Retained::link(candidate.object(), &runtime).unwrap();
        candidate.bind_linked_image(&retained.bytes).unwrap();
        bind_startup(&retained.bytes).unwrap();
        let facts = bind_fixed_runtime(&runtime, &retained.bytes).unwrap();
        assert_eq!(
            facts,
            RuntimeCorrespondence {
                functions: 8,
                relative: 131,
                absolute: 16,
                signed_absolute: 18,
                state_bytes: 520,
                unwind_relocations: 8,
            }
        );
        let file = Elf::parse(&*retained.bytes).unwrap();
        let obj = runtime_object(&runtime).unwrap();
        let linked_offset = |name: &str| {
            let sym = file.symbols().find(|s| s.name() == Ok(name)).unwrap();
            let sec = file.section_by_index(sym.section_index().unwrap()).unwrap();
            usize::try_from(sec.file_range().unwrap().0 + sym.address() - sec.address()).unwrap()
        };
        // One exact field of each admitted relocation type. The original
        // text symbol and caller binding remain unchanged.
        for kind in [PC32, ABS32, ABS32S] {
            let (&name, original) = obj
                .text
                .iter()
                .find(|(_, t)| t.relocs.iter().any(|r| r.kind == kind))
                .unwrap();
            let r = original.relocs.iter().find(|r| r.kind == kind).unwrap();
            let mut changed = retained.bytes.clone();
            changed[linked_offset(name) + r.offset] ^= 1;
            assert!(bind_fixed_runtime(&runtime, &changed).is_err());
        }
        // Write() is a retained export but not a primitive of this Vector
        // report; modifying even unobserved code must fail.
        let mut changed = retained.bytes.clone();
        changed[linked_offset("rable_buffer_write")] ^= 1;
        assert!(bind_fixed_runtime(&runtime, &changed).is_err());
        let mut changed = retained.bytes.clone();
        changed[linked_offset(obj.state_name) + STATE_NEXT] = 2;
        assert!(bind_fixed_runtime(&runtime, &changed).is_err());

        let mut changed = retained.bytes.clone();
        changed[linked_offset("_start") + 1] ^= 1;
        assert!(bind_startup(&changed).is_err());
        let mut changed = retained.bytes.clone();
        changed[linked_offset("rable_main")] ^= 1;
        assert!(candidate.bind_linked_image(&changed).is_err());

        // Corrupt program-header permissions / mapping / BSS independently
        // from the linked ELF symbol and section data.
        let start = scalar(&retained.bytes, 32, 8).unwrap() as usize;
        let count = scalar(&retained.bytes, 56, 2).unwrap() as usize;
        let data_header = (0..count)
            .map(|i| start + i * 56)
            .find(|&at| {
                scalar(&retained.bytes, at as u64, 4).unwrap() == 1
                    && scalar(&retained.bytes, at as u64 + 4, 4).unwrap() == 6
            })
            .unwrap();
        let mut changed = retained.bytes.clone();
        changed[data_header + 4] = 7;
        assert!(bind_fixed_runtime(&runtime, &changed).is_err());
        let mut changed = retained.bytes.clone();
        let old_mem = scalar(&changed, data_header as u64 + 40, 8).unwrap();
        changed[data_header + 40..data_header + 48].copy_from_slice(&(old_mem + 8).to_le_bytes());
        assert!(bind_fixed_runtime(&runtime, &changed).is_err());
        let mut changed = retained.bytes.clone();
        let old_offset = scalar(&changed, data_header as u64 + 8, 8).unwrap();
        changed[data_header + 8..data_header + 16].copy_from_slice(&(old_offset + 8).to_le_bytes());
        assert!(bind_fixed_runtime(&runtime, &changed).is_err());

        // Independently mutate actual original RELA records (not the
        // synthetic expected list), preserving the compiler-owned image.
        let parsed = Elf::parse(&*runtime).unwrap();
        let rela = parsed
            .section_by_name(".rela.text.rable_buffer_cap")
            .unwrap();
        let at = rela.file_range().unwrap().0 as usize;
        let mut changed = runtime.clone();
        changed[at + 8..at + 12].copy_from_slice(&1u32.to_le_bytes());
        assert!(bind_fixed_runtime(&changed, &retained.bytes).is_err());
        let mut changed = runtime.clone();
        let first = changed[at..at + 8].to_vec();
        changed[at + 24..at + 32].copy_from_slice(&first);
        assert!(bind_fixed_runtime(&changed, &retained.bytes).is_err());
        let mut changed = runtime.clone();
        let addend = i64::from_le_bytes(changed[at + 16..at + 24].try_into().unwrap());
        changed[at + 16..at + 24].copy_from_slice(&(addend + 32).to_le_bytes());
        assert!(bind_fixed_runtime(&changed, &retained.bytes).is_err());
        retained.check().unwrap();
    }
    #[cfg(feature = "own-o0-typed-mutation-model")]
    #[test]
    fn exact_typed_tail_runtime_binding_rejects_tail_relocation_state_and_mode_changes_no_launch() {
        use crate::o0::typed_mutation_reloc::TypedMutationObject;
        use rable_logic::{
            TypedMutationProfile, prepare_composed_mutation_graph,
            prepare_composed_mutation_machine_layout,
        };
        let source = include_str!("../../../../examples/closed-typed-sequence/composed-mixed.rb");
        let source = owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
        let original = verify_sequence_module(&source).unwrap();
        let graph = prepare_composed_mutation_graph(&original).unwrap();
        let plan = prepare_composed_mutation_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Mutation(&plan)).unwrap();
        let candidate = TypedMutationObject::build(&abi).unwrap();
        let runtime =
            crate::typed_mutation_fixture::compile_mutation_runtime(TypedMutationProfile::Mixed)
                .unwrap();
        candidate.validate_fixed_runtime(&runtime).unwrap();
        let retained = Retained::link(candidate.object(), &runtime).unwrap();
        candidate.bind_linked_image(&retained.bytes).unwrap();
        bind_startup(&retained.bytes).unwrap();
        let facts = bind_typed_tail_runtime(&runtime, &retained.bytes).unwrap();
        assert_eq!(
            facts,
            RuntimeCorrespondence {
                functions: 9,
                relative: 147,
                absolute: 16,
                signed_absolute: 22,
                state_bytes: 520,
                unwind_relocations: 9,
            }
        );
        let plain = crate::buffer_link::compile_buffer_runtime(false, false).unwrap();
        assert!(bind_typed_tail_runtime(&plain, &retained.bytes).is_err());
        assert!(bind_fixed_runtime(&runtime, &retained.bytes).is_err());

        let obj = runtime_object_mode(&runtime, BufferRuntimeMode::TypedTail).unwrap();
        let tail = obj.text.get("rable_buffer_truncate_tail").unwrap();
        assert_eq!(tail.original.len(), 390);
        assert_eq!(tail.relocs.len(), 20);
        let file = Elf::parse(&*retained.bytes).unwrap();
        let original = Elf::parse(&*runtime).unwrap();
        let linked_offset = |name: &str| {
            let sym = file.symbols().find(|s| s.name() == Ok(name)).unwrap();
            let sec = file.section_by_index(sym.section_index().unwrap()).unwrap();
            usize::try_from(sec.file_range().unwrap().0 + sym.address() - sec.address()).unwrap()
        };
        let original_tail = original
            .section_by_name(".text.rable_buffer_truncate_tail")
            .unwrap()
            .file_range()
            .unwrap()
            .0 as usize;
        let original_state = original
            .symbols()
            .find(|s| s.name() == Ok(obj.state_name))
            .unwrap()
            .section_index()
            .unwrap();
        let original_state = original
            .section_by_index(original_state)
            .unwrap()
            .file_range()
            .unwrap()
            .0 as usize;
        let linked_tail = linked_offset("rable_buffer_truncate_tail");
        let linked_state = linked_offset(obj.state_name);

        for at in [0, 0x13, 0x109, 0x145, 0x156, 0x17f] {
            let mut changed = retained.bytes.clone();
            changed[linked_tail + at] ^= 1;
            assert!(bind_typed_tail_runtime(&runtime, &changed).is_err());
        }
        let mut changed = retained.bytes.clone();
        changed[linked_state + STATE_NEXT] = 2;
        assert!(bind_typed_tail_runtime(&runtime, &changed).is_err());
        let mut changed_runtime = runtime.clone();
        changed_runtime[original_state + STATE_NEXT] = 2;
        assert!(bind_typed_tail_runtime(&changed_runtime, &retained.bytes).is_err());
        assert!(bind_typed_tail_runtime(&changed_runtime, &changed).is_err());

        // The extra REX.W|R context is allowed only at the measured exact
        // typed-tail site, not a generic alternative when both objects agree.
        let mut changed_runtime = runtime.clone();
        let mut changed = retained.bytes.clone();
        assert_eq!(changed_runtime[original_tail + 0x106], 0x4c);
        changed_runtime[original_tail + 0x106] = 0x48;
        changed[linked_tail + 0x106] = 0x48;
        assert!(bind_typed_tail_runtime(&changed_runtime, &changed).is_err());

        let rela = original
            .section_by_name(".rela.text.rable_buffer_truncate_tail")
            .unwrap();
        let (base, size) = rela.file_range().unwrap();
        let mut records = (0..size / 24).map(|i| base + i * 24);
        let at = records
            .find(|&at| scalar(&runtime, at, 8).unwrap() == 0x109)
            .unwrap() as usize;
        for (off, value) in [(0usize, 0x13u64), (8, 1u64), (16, 8u64)] {
            let mut changed_runtime = runtime.clone();
            changed_runtime[at + off..at + off + 8].copy_from_slice(&value.to_le_bytes());
            assert!(bind_typed_tail_runtime(&changed_runtime, &retained.bytes).is_err());
        }
        let mut changed_runtime = runtime.clone();
        changed_runtime[at + 12..at + 16].copy_from_slice(&0u32.to_le_bytes());
        assert!(bind_typed_tail_runtime(&changed_runtime, &retained.bytes).is_err());

        // Exact loader data/permissions and source/startup remain independent
        // of otherwise identical runtime text/section metadata.
        let start = scalar(&retained.bytes, 32, 8).unwrap() as usize;
        let count = scalar(&retained.bytes, 56, 2).unwrap() as usize;
        let data_header = (0..count)
            .map(|i| start + i * 56)
            .find(|&at| {
                scalar(&retained.bytes, at as u64, 4).unwrap() == 1
                    && scalar(&retained.bytes, at as u64 + 4, 4).unwrap() == 6
            })
            .unwrap();
        let mut changed = retained.bytes.clone();
        changed[data_header + 4] = 7;
        assert!(bind_typed_tail_runtime(&runtime, &changed).is_err());
        let mut changed = retained.bytes.clone();
        let old_mem = scalar(&changed, data_header as u64 + 40, 8).unwrap();
        changed[data_header + 40..data_header + 48].copy_from_slice(&(old_mem + 8).to_le_bytes());
        assert!(bind_typed_tail_runtime(&runtime, &changed).is_err());
        let mut changed = retained.bytes.clone();
        changed[linked_offset("_start") + 1] ^= 1;
        assert!(bind_startup(&changed).is_err());
        let mut changed = retained.bytes.clone();
        changed[linked_offset("rable_main")] ^= 1;
        assert!(candidate.bind_linked_image(&changed).is_err());
        retained.check().unwrap();
    }
}
