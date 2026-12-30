//! Neutral loader, exact startup and original unwind/reference inventory
//! shared by the compiler-owned fixed buffer runtime correspondence routes.
//! No external object admission, arbitrary linking or generated execution.
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationFlags,
    RelocationTarget, SectionFlags, SectionIndex, SectionKind, SymbolIndex, SymbolKind,
    read::elf::ElfFile64,
};
use std::collections::BTreeSet;

type R<T> = Result<T, String>;
type Elf<'a> = ElfFile64<'a, object_reader::Endianness>;
const PC32: u32 = 2;

fn err(reason: &str) -> String {
    format!("own O0 fixed runtime image correspondence: {reason}")
}

pub(super) fn bytes_at(bytes: &[u8], at: u64, len: u64) -> R<&[u8]> {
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
pub(super) fn scalar(bytes: &[u8], at: u64, len: u64) -> R<u64> {
    let mut word = [0; 8];
    word.get_mut(..usize::try_from(len).map_err(|_| err("word width"))?)
        .ok_or_else(|| err("word width"))?
        .copy_from_slice(bytes_at(bytes, at, len)?);
    Ok(u64::from_le_bytes(word))
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Load {
    pub(super) address: u64,
    pub(super) end: u64,
    pub(super) offset: u64,
    pub(super) file_size: u64,
    pub(super) flags: u64,
}

// Independent view of the loader's extent/permissions, rather than assuming
// a symbol's section bytes are the bytes the machine will actually see.
pub(super) fn loads(image: &[u8]) -> R<Vec<Load>> {
    loads_with_state_count(image, 1)
}

// The original bufferless byte-IO mode has no writable PT_LOAD. Keep
// the previous production/stateful loader invariant unchanged.
#[cfg(any(
    feature = "own-o0-original-byte-model",
    all(
        test,
        feature = "own-o0-scalar-stream-model",
        feature = "own-o0-typed-append-model"
    )
))]
pub(super) fn loads_bufferless_io(image: &[u8]) -> R<Vec<Load>> {
    loads_with_state_count(image, 0)
}
fn loads_with_state_count(image: &[u8], writable_count: usize) -> R<Vec<Load>> {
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
        || result.iter().filter(|r| r.flags == 6).count() != writable_count
        || result.iter().filter(|r| r.flags == 5).count() != 1
    {
        return Err(err("fixed private writable state/stack inventory differs"));
    }
    Ok(result)
}
pub(super) fn mapped<'a>(
    image: &'a [u8],
    loads: &[Load],
    address: u64,
    len: u64,
    flags: u64,
) -> R<&'a [u8]> {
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

pub(super) fn elf_flags(flags: SectionFlags, expected: u64) -> bool {
    flags == SectionFlags::Elf { sh_flags: expected }
}

pub(super) fn section_anchor(file: &Elf<'_>, section: SectionIndex) -> R<SymbolIndex> {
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

pub(super) fn bind_startup_for(
    image: &[u8],
    names: impl IntoIterator<Item = &'static str>,
) -> R<()> {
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
    for name in names {
        function(&file, name)?;
    }
    Ok(())
}

#[cfg(any(
    feature = "own-o0-typed-vector-model",
    feature = "own-o0-scalar-stream-model",
    feature = "own-o0-file-buffer-model",
    feature = "own-o0-prefix-model"
))]
pub(super) fn bind_startup(image: &[u8]) -> R<()> {
    bind_startup_for(image, crate::buffer_link::FUNCTIONS.map(|(name, _)| name))
}

pub(super) fn validate_unwind_and_inventory(
    file: &Elf<'_>,
    text_sections: &[SectionIndex],
    data_sections: &[SectionIndex],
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
    let mut unwind_anchors = text_sections
        .iter()
        .map(|&index| section_anchor(file, index).map(|id| id.0))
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
            && !data_sections.contains(&sec.index())
            && sec.index() != unwind.index()
            && !text_sections.contains(&sec.index())
        {
            return Err(err("unexpected original allocated section"));
        }
        if sec.relocations().next().is_some()
            && sec.index() != unwind.index()
            && !text_sections.contains(&sec.index())
        {
            return Err(err("unexpected original relocation section"));
        }
    }
    Ok(())
}
