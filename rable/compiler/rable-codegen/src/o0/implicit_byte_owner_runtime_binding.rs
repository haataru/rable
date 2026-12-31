//! Original implicit ByteBuffer runtime correspondence for nine exact
//! pre-existing support configurations; source selects the mode before
//! the producer. No new normal/public/native or linker route.
//! The fixed support compiler/object bytes are trusted inputs, not an
//! arbitrary object admission. Callable bytes, original text relocations,
//! data, exact section-to-PT_LOAD identity and semantic NOP alignment gaps
//! are checked. Linker CIE/FDE rewriting and unique NOP fill are not proved.
//! All nine nonempty original support configurations are separately tested;
//! the old finite proof/trace envelope is preserved, not used as fallback.
use super::*;
use crate::o0::{
    fixed_runtime_image::{Load, bind_startup_for, bytes_at, elf_flags, loads, mapped, scalar},
    implicit_byte_owner::RuntimeNeeds,
    typed_text_runtime_binding::{
        bind_append_runtime, bind_original_bulk_io_runtime, bind_original_bulk_only_runtime,
        bind_original_utf8_append_io_runtime, bind_original_utf8_io_runtime, bind_text_runtime,
    },
    typed_vector_runtime_binding::{bind_fixed_runtime, bind_scalar_stream_runtime},
};
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionFlags, SectionIndex,
    SectionKind, SymbolKind, read::elf::ElfFile64,
};
use std::collections::{BTreeMap, BTreeSet};
type Elf<'a> = ElfFile64<'a, object_reader::Endianness>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Mode {
    Plain,
    PlainIo,
    Utf8,
    Utf8Append,
    BulkOnly,
    PureIo,
    Utf8Io,
    BulkIo,
    Utf8AppendIo,
}
impl Mode {
    fn select(n: &RuntimeNeeds) -> R<Self> {
        match (n.buffer, n.utf8, n.bulk, n.io) {
            (true, false, false, false) => Ok(Self::Plain),
            (true, false, false, true) => Ok(Self::PlainIo),
            (true, true, false, false) => Ok(Self::Utf8),
            (true, true, true, false) => Ok(Self::Utf8Append),
            (true, false, true, false) => Ok(Self::BulkOnly),
            (false, false, false, true) => Ok(Self::PureIo),
            (true, true, false, true) => Ok(Self::Utf8Io),
            (true, false, true, true) => Ok(Self::BulkIo),
            (true, true, true, true) => Ok(Self::Utf8AppendIo),
            _ => Err(err(
                "original byte runtime correspondence mode not admitted",
            )),
        }
    }
    fn io(self) -> bool {
        matches!(
            self,
            Self::PlainIo | Self::PureIo | Self::Utf8Io | Self::BulkIo | Self::Utf8AppendIo
        )
    }
    fn utf8(self) -> bool {
        matches!(
            self,
            Self::Utf8 | Self::Utf8Append | Self::Utf8Io | Self::Utf8AppendIo
        )
    }
    fn bulk(self) -> bool {
        matches!(
            self,
            Self::Utf8Append | Self::BulkOnly | Self::BulkIo | Self::Utf8AppendIo
        )
    }
    fn names(self) -> BTreeSet<&'static str> {
        let mut names: BTreeSet<_> = BTreeSet::new();
        if self != Self::PureIo {
            names.extend(crate::buffer_link::FUNCTIONS.map(|(n, _)| n));
        }
        if self.io() {
            names.extend(crate::io_link::IO_FUNCTIONS.map(|(n, _)| n));
        }
        if self.utf8() {
            names.insert(crate::buffer_link::UTF8_FUNCTION.0);
        }
        if self.bulk() {
            names.insert("rable_buffer_reserve_additional");
            names.insert(crate::buffer_link::APPEND_FUNCTION.0);
        }
        names
    }
    fn sections(self) -> BTreeSet<&'static str> {
        let mut set: BTreeSet<_> = [".text", ".eh_frame"].into();
        if self != Self::PureIo {
            set.insert(".data");
        }
        if self.utf8() {
            set.insert(".rodata");
        }
        set
    }
    fn expected(self) -> (usize, usize, usize, usize, u64, usize) {
        match self {
            Self::Plain => (8, 131, 16, 18, 520, 8),
            Self::PlainIo => (10, 131, 16, 18, 520, 10),
            Self::Utf8 => (9, 147, 16, 23, 520, 9),
            Self::Utf8Append => (11, 179, 16, 48, 520, 11),
            Self::BulkOnly => (10, 163, 16, 43, 520, 10),
            Self::PureIo => (2, 0, 0, 0, 0, 2),
            Self::Utf8Io => (11, 147, 16, 23, 520, 11),
            Self::BulkIo => (12, 163, 16, 43, 520, 12),
            Self::Utf8AppendIo => (13, 179, 16, 48, 520, 13),
        }
    }
}

fn section_flags(name: &str) -> R<(u64, u64)> {
    match name {
        ".text" => Ok((6, 5)),
        ".data" => Ok((3, 6)),
        ".rodata" | ".eh_frame" => Ok((2, 4)),
        _ => Err(err("unexpected original byte allocated section")),
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
struct Section {
    name: String,
    index: SectionIndex,
    address: u64,
    offset: u64,
    size: u64,
    align: u64,
    load: usize,
}
fn mapped_sections(file: &Elf<'_>, image: &[u8], l: &[Load], mode: Mode) -> R<Vec<Section>> {
    let mut result = vec![];
    let mut seen = BTreeSet::new();
    for s in file.sections() {
        let SectionFlags::Elf { sh_flags } = s.flags() else {
            continue;
        };
        if sh_flags & 2 == 0 || s.size() == 0 {
            continue;
        }
        let name = s.name().map_err(|why| why.to_string())?;
        let (elf_flags_expected, flags) = section_flags(name)?;
        let address = s.address();
        let size = s.size();
        let end = address
            .checked_add(size)
            .ok_or_else(|| err("original byte linked section address overflow"))?;
        let (offset, file_size) = s
            .file_range()
            .ok_or_else(|| err("original byte linked section without file bytes"))?;
        let mut covering = l
            .iter()
            .enumerate()
            .filter(|(_, r)| address >= r.address && end <= r.end);
        let (index, load) = covering
            .next()
            .ok_or_else(|| err("original byte section not loader-mapped"))?;
        let delta = address - load.address;
        if covering.next().is_some()
            || !mode.sections().contains(name)
            || !seen.insert(name)
            || !elf_flags(s.flags(), elf_flags_expected)
            || load.flags != flags
            || file_size != size
            || !s.align().is_power_of_two()
            || s.align() > 16
            || !address.is_multiple_of(s.align())
            || !offset.is_multiple_of(s.align())
            || delta.checked_add(size).is_none_or(|n| n > load.file_size)
            || load.offset.checked_add(delta) != Some(offset)
            || mapped(image, l, address, size, flags)? != s.data().map_err(|why| why.to_string())?
        {
            return Err(err(
                "original byte exact section file-range/loader identity differs",
            ));
        }
        result.push(Section {
            name: name.into(),
            index: s.index(),
            address,
            offset,
            size,
            align: s.align(),
            load: index,
        });
    }
    if seen != mode.sections() {
        return Err(err("original byte exact mapped section inventory differs"));
    }
    // Header-only read-only load, and exact segment extents accounted for
    // by their original mapped sections. Reject extra writable tails and
    // sections/loads that alias a detached identical file-byte copy.
    let ph_end = scalar(image, 32, 8)?
        .checked_add(
            scalar(image, 54, 2)?
                .checked_mul(scalar(image, 56, 2)?)
                .ok_or_else(|| err("header extent overflow"))?,
        )
        .ok_or_else(|| err("header extent overflow"))?;
    let mut header_count = 0;
    for (index, load) in l.iter().enumerate() {
        let file_end = load
            .offset
            .checked_add(load.file_size)
            .ok_or_else(|| err("load file extent overflow"))?;
        if load.file_size != load.end - load.address
            || load.file_size == 0
            || l[..index]
                .iter()
                .any(|r| r.offset < file_end && load.offset < r.offset + r.file_size)
        {
            return Err(err("original byte exact disjoint file load extent differs"));
        }
        let mut sections = result
            .iter()
            .filter(|s| s.load == index)
            .collect::<Vec<_>>();
        sections.sort_by_key(|s| s.address);
        if sections.is_empty() {
            if load.flags != 4 || load.offset != 0 || load.file_size != ph_end {
                return Err(err("original byte unexpected header-only load extent"));
            }
            header_count += 1;
            continue;
        }
        let mut cursor = load.address;
        for s in sections {
            let aligned = cursor
                .checked_next_multiple_of(s.align)
                .ok_or_else(|| err("mapped section alignment overflow"))?;
            if aligned != s.address
                || (cursor != aligned
                    && bytes_at(
                        image,
                        load.offset
                            .checked_add(cursor - load.address)
                            .ok_or_else(|| err("mapped gap file offset overflow"))?,
                        aligned - cursor,
                    )?
                    .iter()
                    .any(|b| *b != 0))
            {
                return Err(err(
                    "original byte exact mapped section order or nontext padding differs",
                ));
            }
            cursor = s
                .address
                .checked_add(s.size)
                .ok_or_else(|| err("mapped section extent overflow"))?;
        }
        if cursor != load.end {
            return Err(err(
                "original byte extra mapped bytes after allocated sections",
            ));
        }
    }
    if header_count != 1 {
        return Err(err("original byte nonunique fixed header load"));
    }
    Ok(result)
}

// Same explicitly inert, <=15 byte zero-displacement NOP grammar used by
// the independent original Fold text-layout gate. Not a unique ld fill
// pattern or proof that arbitrary instruction sequences are harmless.
fn nop_padding(mut bytes: &[u8]) -> R<()> {
    if bytes.len() > 15 {
        return Err(err("original byte oversized text alignment gap"));
    }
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
                .ok_or_else(|| err("original byte noncanonical text alignment NOP"))?
                .len()
        };
        let len = prefixes + width;
        if len > 15 {
            return Err(err("alignment NOP instruction length differs"));
        }
        bytes = &bytes[len..];
    }
    Ok(())
}
#[derive(Debug, Eq, PartialEq)]
struct Layout {
    base: u64,
    next: u64,
    bodies: BTreeMap<String, (u64, u64)>,
    gaps: Vec<(u64, u64)>,
}
impl Layout {
    fn body(&mut self, name: &str, size: u64, align: u64) -> R<()> {
        if size == 0 || !align.is_power_of_two() || align > 16 {
            return Err(err("original byte text body extent/alignment differs"));
        }
        let aligned = self
            .next
            .checked_next_multiple_of(align)
            .ok_or_else(|| err("text alignment overflow"))?;
        if aligned != self.next {
            self.gaps.push((self.next, aligned));
        }
        if self.bodies.insert(name.into(), (aligned, size)).is_some() {
            return Err(err("duplicate original byte body"));
        }
        self.next = aligned
            .checked_add(size)
            .ok_or_else(|| err("text body extent overflow"))?;
        Ok(())
    }
    // Linker input order is fixed by native_link (startup, main, buffer,
    // IO); within each exact trusted ET_REL, original nonempty text
    // section order/alignments, not linked placement or observed bytes.
    fn support(&mut self, bytes: &[u8]) -> R<()> {
        let file = Elf::parse(bytes).map_err(|why| why.to_string())?;
        if file.kind() != ObjectKind::Relocatable
            || file.architecture() != Architecture::X86_64
            || !file.is_little_endian()
        {
            return Err(err("original byte text support envelope differs"));
        }
        for sec in file
            .sections()
            .filter(|s| s.kind() == SectionKind::Text && s.size() != 0)
        {
            let mut symbols = file.symbols().filter(|s| {
                s.is_definition()
                    && s.kind() == SymbolKind::Text
                    && s.section_index() == Some(sec.index())
            });
            let s = symbols
                .next()
                .ok_or_else(|| err("original nonempty support text lacks exact function"))?;
            if symbols.next().is_some()
                || s.address() != 0
                || s.size() != sec.size()
                || sec.address() != 0
                || !s.is_global()
                || s.is_weak()
                || !elf_flags(sec.flags(), 6)
            {
                return Err(err(
                    "original byte support text symbol/section geometry differs",
                ));
            }
            self.body(
                s.name().map_err(|why| why.to_string())?,
                s.size(),
                sec.align(),
            )?;
        }
        Ok(())
    }
    fn check(&self, file: &Elf<'_>, text: &Section, image: &[u8]) -> R<()> {
        if self.next - self.base != text.size {
            return Err(err("original byte text extent not exhaustively laid out"));
        }
        let mut actual = BTreeMap::new();
        for s in file
            .symbols()
            .filter(|s| s.is_definition() && s.kind() == SymbolKind::Text)
        {
            let name = s.name().map_err(|why| why.to_string())?;
            if !s.is_global()
                || s.is_weak()
                || s.section_index() != Some(text.index)
                || actual
                    .insert(name.into(), (s.address(), s.size()))
                    .is_some()
            {
                return Err(err("original byte linked unique text definition differs"));
            }
        }
        if actual != self.bodies {
            return Err(err(
                "original byte linked callable original order/extent differs",
            ));
        }
        for &(lo, hi) in &self.gaps {
            nop_padding(bytes_at(
                image,
                text.offset
                    .checked_add(lo - self.base)
                    .ok_or_else(|| err("text gap file offset overflow"))?,
                hi - lo,
            )?)?;
        }
        Ok(())
    }
}
#[derive(Debug, Eq, PartialEq)]
struct Facts {
    mode: Mode,
    functions: usize,
    relative: usize,
    absolute: usize,
    signed: usize,
    state: u64,
    unwind_refs: usize,
    sections: Vec<Section>,
    layout: Layout,
}
fn bind_data(
    c: &Candidate<'_>,
    mode: Mode,
    buffer: &[u8],
    io: Option<&[u8]>,
    image: &[u8],
) -> R<Facts> {
    if Mode::select(c.needs())? != mode || mode.io() != io.is_some() {
        return Err(err("original byte detached runtime mode/support selection"));
    }
    c.validate_fixed_runtime(Some(buffer), io)?;
    c.bind_linked_image(image)?;
    bind_data_correspondence(c, mode, buffer, io, image)
}

fn bind_data_correspondence(
    c: &Candidate<'_>,
    mode: Mode,
    buffer: &[u8],
    io: Option<&[u8]>,
    image: &[u8],
) -> R<Facts> {
    if Mode::select(c.needs())? != mode || mode.io() != io.is_some() {
        return Err(err("original byte detached runtime mode/support selection"));
    }
    bind_startup_for(image, mode.names())?;
    let (functions, relative, absolute, signed, state, unwind_refs) = match mode {
        Mode::PureIo => return Err(err("bufferless original uses separate IO-only binder")),
        Mode::Plain => {
            let f = bind_fixed_runtime(buffer, image)?;
            (
                f.functions,
                f.relative,
                f.absolute,
                f.signed_absolute,
                f.state_bytes,
                f.unwind_relocations,
            )
        }
        Mode::PlainIo => {
            let f = bind_scalar_stream_runtime(
                buffer,
                io.ok_or_else(|| err("original byte IO support absent"))?,
                image,
            )?;
            (
                f.functions,
                f.relative,
                f.absolute,
                f.signed_absolute,
                f.state_bytes,
                f.unwind_relocations,
            )
        }
        Mode::BulkOnly => {
            let f = bind_original_bulk_only_runtime(buffer, image)?;
            if f.table_bytes != 0 || f.linked_rodata_bytes != 0 || f.alignment_padding_bytes != 0 {
                return Err(err("original bulk-only unexpected readonly tables"));
            }
            (
                f.functions,
                f.relative_text,
                f.absolute_text,
                f.signed_absolute_text,
                f.state_bytes,
                f.original_unwind_references,
            )
        }
        Mode::BulkIo => {
            let original_io = pure_io_binding::original_io(
                io.ok_or_else(|| err("original bulk+IO support absent"))?,
            )?;
            let f = bind_original_bulk_io_runtime(buffer, image, &original_io)?;
            if f.table_bytes != 0 || f.linked_rodata_bytes != 0 || f.alignment_padding_bytes != 0 {
                return Err(err("original bulk+IO unexpectedly has readonly tables"));
            }
            (
                f.functions,
                f.relative_text,
                f.absolute_text,
                f.signed_absolute_text,
                f.state_bytes,
                f.original_unwind_references,
            )
        }
        Mode::Utf8AppendIo => {
            let original_io = pure_io_binding::original_io(
                io.ok_or_else(|| err("original UTF8+Append+IO support absent"))?,
            )?;
            let f = bind_original_utf8_append_io_runtime(buffer, image, &original_io)?;
            if f.table_bytes != 63 || f.linked_rodata_bytes != 63 {
                return Err(err(
                    "original UTF8+Append+IO exact readonly table extent differs",
                ));
            }
            (
                f.functions,
                f.relative_text,
                f.absolute_text,
                f.signed_absolute_text,
                f.state_bytes,
                f.original_unwind_references,
            )
        }
        Mode::Utf8Io => {
            let original_io = pure_io_binding::original_io(
                io.ok_or_else(|| err("original UTF8+IO support absent"))?,
            )?;
            let f = bind_original_utf8_io_runtime(buffer, image, &original_io)?;
            if f.table_bytes != 63 || f.linked_rodata_bytes != 63 {
                return Err(err("original UTF8+IO exact table extent differs"));
            }
            (
                f.functions,
                f.relative_text,
                f.absolute_text,
                f.signed_absolute_text,
                f.state_bytes,
                f.original_unwind_references,
            )
        }
        Mode::Utf8 | Mode::Utf8Append => {
            let f = if mode.bulk() {
                bind_append_runtime(buffer, image)?
            } else {
                bind_text_runtime(buffer, image)?
            };
            if f.table_bytes != 63 || f.linked_rodata_bytes != 63 {
                return Err(err("original byte exact UTF8 table extent differs"));
            }
            (
                f.functions,
                f.relative_text,
                f.absolute_text,
                f.signed_absolute_text,
                f.state_bytes,
                f.original_unwind_references,
            )
        }
    };
    if (functions, relative, absolute, signed, state, unwind_refs) != mode.expected() {
        return Err(err(
            "original byte exact runtime independent field counts differ",
        ));
    }
    let file = Elf::parse(image).map_err(|why| why.to_string())?;
    let l = loads(image)?;
    let sections = mapped_sections(&file, image, &l, mode)?;
    let text = sections
        .iter()
        .find(|s| s.name == ".text")
        .ok_or_else(|| err("original byte text absent"))?;
    let mut layout = Layout {
        base: text.address,
        next: text.address,
        bodies: BTreeMap::new(),
        gaps: vec![],
    };
    layout.body("_start", 17, 1)?;
    let caller = Elf::parse(c.object()).map_err(|why| why.to_string())?;
    let original = caller
        .section_by_name(".text")
        .ok_or_else(|| err("original byte exact caller text absent"))?;
    if original.align() != 16
        || original.address() != 0
        || original.size() != c.emission().bytes.len() as u64
    {
        return Err(err("original byte exact caller text geometry differs"));
    }
    layout.body("rable_main", original.size(), original.align())?;
    layout.support(buffer)?;
    if let Some(io) = io {
        layout.support(io)?;
    }
    let names = mode
        .names()
        .into_iter()
        .chain(["_start", "rable_main"])
        .map(str::to_owned)
        .collect::<BTreeSet<_>>();
    if layout.bodies.keys().cloned().collect::<BTreeSet<_>>() != names {
        return Err(err(
            "original byte complete exact function inventory differs",
        ));
    }
    layout.check(&file, text, image)?;
    Ok(Facts {
        mode,
        functions,
        relative,
        absolute,
        signed,
        state,
        unwind_refs,
        sections,
        layout,
    })
}

/// Immutable while the actual original inode remains held. The original
/// compiler-created objects and bytes have private seals; neither accepts
/// external replacement nor emits an executable path or artifact.
struct HeldBinding<'p> {
    proof: &'p VerifiedByteBuffer,
    mode: Mode,
    candidate: Candidate<'p>,
    buffer: Vec<u8>,
    original_buffer: Vec<u8>,
    io: Option<Vec<u8>>,
    original_io: Option<Vec<u8>>,
    held: Retained,
    image_seal: Vec<u8>,
}
impl<'p> HeldBinding<'p> {
    fn stage(prepared: &Prepared<'p>) -> R<Self> {
        let proof = prepared.proof;
        prepared.check(proof)?;
        let mode = Mode::select(&prepared.plan.payload().needs)?;
        if mode == Mode::PureIo {
            return Err(err("bufferless original uses separate IO-only binder"));
        }
        let candidate = Candidate::build(proof)?;
        if candidate.needs() != &prepared.plan.payload().needs
            || Mode::select(candidate.needs())? != mode
        {
            return Err(err(
                "original byte source-selected mode differs before runtime production",
            ));
        }
        // These are the exact fixed compiler-owned support object modes.
        let buffer = crate::buffer_link::compile_buffer_runtime(mode.utf8(), mode.bulk())?;
        let io = mode
            .io()
            .then(crate::io_link::compile_runtime)
            .transpose()?;
        let held = Retained::link(&candidate, Some(&buffer), io.as_deref())?;
        let result = Self {
            proof,
            mode,
            candidate,
            original_buffer: buffer.clone(),
            buffer,
            original_io: io.clone(),
            io,
            image_seal: held.bytes.clone(),
            held,
        };
        result.check(prepared)?;
        Ok(result)
    }
    fn check(&self, prepared: &Prepared<'_>) -> R<Facts> {
        if !std::ptr::eq(self.proof, prepared.proof)
            || Mode::select(&prepared.plan.payload().needs)? != self.mode
            || self.buffer != self.original_buffer
            || self.io != self.original_io
            || self.held.bytes != self.image_seal
        {
            return Err(err(
                "original byte detached proof/runtime or held image seal differs",
            ));
        }
        prepared.check(self.proof)?;
        self.candidate.check(self.proof)?;
        self.held.check()?;
        let facts = bind_data(
            &self.candidate,
            self.mode,
            &self.buffer,
            self.io.as_deref(),
            &self.held.bytes,
        )?;
        self.held.check()?;
        Ok(facts)
    }
    fn run(
        self,
        prepared: Prepared<'p>,
        #[cfg(test)] negatives: &mut Negatives,
    ) -> R<(Report<'p>, Facts)> {
        let facts = self.check(&prepared)?;
        let actual = observe_held(
            &prepared,
            &self.candidate,
            &self.held,
            #[cfg(test)]
            negatives,
        )?;
        if self.check(&prepared)? != facts {
            return Err(err(
                "original byte same-held runtime correspondence changed",
            ));
        }
        let report = finish_report(prepared, self.held, actual)?;
        Ok((report, facts))
    }
}

#[cfg(feature = "own-o0-original-byte-model")]
pub(crate) fn summary(proof: &VerifiedByteBuffer) -> R<crate::OwnO0OriginalByteModelReport> {
    let prepared = Prepared::new(proof)?;
    // Select before either producer; no retry/fallback between modes.
    prepared.check(proof)?;
    let mode = Mode::select(&prepared.plan.payload().needs)?;
    let (report, facts) = if mode == Mode::PureIo {
        let held = pure_io_binding::HeldPureIo::stage(&prepared)?;
        held.run(
            prepared,
            #[cfg(test)]
            &mut Negatives::default(),
        )?
    } else {
        let held = HeldBinding::stage(&prepared)?;
        held.run(
            prepared,
            #[cfg(test)]
            &mut Negatives::default(),
        )?
    };
    // Both run implementations check the same original proof, support
    // object(s) and held image before/after model replay and close its
    // private directory before returning internal evidence.
    report.check_source(proof)?;
    checked_summary(mode, &report.actual, &facts)
}

#[cfg(feature = "own-o0-original-byte-model")]
fn checked_summary(
    mode: Mode,
    actual: &ActualSummary,
    facts: &Facts,
) -> R<crate::OwnO0OriginalByteModelReport> {
    use crate::{OwnO0OriginalByteModelMode as PublicMode, OwnO0OriginalByteModelReport};
    if facts.mode != mode {
        return Err(err("detached selected model summary mode"));
    }
    let mode = match mode {
        Mode::Plain => PublicMode::Plain,
        Mode::PlainIo => PublicMode::PlainIo,
        Mode::Utf8 => PublicMode::Utf8,
        Mode::Utf8Append => PublicMode::Utf8Append,
        Mode::BulkOnly => PublicMode::BulkOnly,
        Mode::PureIo => PublicMode::PureIo,
        Mode::Utf8Io => PublicMode::Utf8Io,
        Mode::BulkIo => PublicMode::BulkIo,
        Mode::Utf8AppendIo => PublicMode::Utf8AppendIo,
    };
    Ok(OwnO0OriginalByteModelReport {
        mode,
        complete_histories: actual.complete,
        missing_histories: actual.missing,
        deterministic_policy_rows: actual.policies,
        runtime_calls: actual.runtime_calls,
        storage_writes: actual.writes,
        storage_releases: actual.releases,
        utf8_true_calls: actual.utf8_true,
        utf8_false_calls: actual.utf8_false,
        completed_instructions: actual.completed_instructions,
        support_functions: facts.functions,
        relative_text_relocations: facts.relative,
        absolute_text_relocations: facts.absolute,
        signed_absolute_text_relocations: facts.signed,
        state_bytes: facts.state,
        original_unwind_references: facts.unwind_refs,
        semantic_alignment_gaps: facts.layout.gaps.len(),
    })
}

#[cfg(test)]
fn symbol_offset(file: &Elf<'_>, name: &str) -> usize {
    let s = file.symbols().find(|s| s.name() == Ok(name)).unwrap();
    let sec = file.section_by_index(s.section_index().unwrap()).unwrap();
    usize::try_from(sec.file_range().unwrap().0 + s.address() - sec.address()).unwrap()
}
#[cfg(test)]
fn detached_section(image: &[u8], name: &str) -> Vec<u8> {
    let file = Elf::parse(image).unwrap();
    let sec = file.section_by_name(name).unwrap();
    let mut changed = image.to_vec();
    let at = (changed.len() as u64)
        .checked_next_multiple_of(sec.align())
        .unwrap();
    changed.resize(at as usize, 0);
    changed.extend_from_slice(sec.data().unwrap());
    let sh = scalar(image, 40, 8).unwrap() as usize;
    let stride = scalar(image, 58, 2).unwrap() as usize;
    assert_eq!(stride, 64);
    let offset = sh + sec.index().0 * stride + 24;
    changed[offset..offset + 8].copy_from_slice(&at.to_le_bytes());
    assert_eq!(
        Elf::parse(&*changed)
            .unwrap()
            .section_by_name(name)
            .unwrap()
            .data()
            .unwrap(),
        sec.data().unwrap()
    );
    changed
}
#[cfg(test)]
fn mutate_retained(b: &HeldBinding<'_>, facts: &Facts) {
    let image = &b.held.bytes;
    let file = Elf::parse(image.as_slice()).unwrap();
    let original = Elf::parse(b.buffer.as_slice()).unwrap();
    let check = |bytes: &[u8]| bind_data(&b.candidate, b.mode, &b.buffer, b.io.as_deref(), bytes);
    // Exact every original text relocation site, not a few selected exit
    // values. No changed candidate is executed or written to disk.
    let mut fields = 0;
    for sec in original
        .sections()
        .filter(|s| s.kind() == SectionKind::Text && s.size() != 0)
    {
        let s = original
            .symbols()
            .find(|s| {
                s.kind() == SymbolKind::Text
                    && s.is_definition()
                    && s.section_index() == Some(sec.index())
            })
            .unwrap();
        let base = symbol_offset(&file, s.name().unwrap());
        for (off, _) in sec.relocations() {
            let mut changed = image.clone();
            changed[base + off as usize] ^= 1;
            assert!(check(&changed).is_err());
            fields += 1;
        }
    }
    assert_eq!(fields, facts.relative + facts.absolute + facts.signed);
    for name in ["_start", "rable_main", "rable_buffer_write"] {
        let mut changed = image.clone();
        changed[symbol_offset(&file, name)] ^= 1;
        assert!(check(&changed).is_err());
    }
    if b.mode.io() {
        for name in ["rable_io_read_byte", "rable_io_write_byte"] {
            let mut changed = image.clone();
            changed[symbol_offset(&file, name)] ^= 1;
            assert!(check(&changed).is_err());
        }
    }
    let state = original
        .symbols()
        .find(|s| s.kind() == SymbolKind::Data && s.name().is_ok_and(|n| n.ends_with("STATE")))
        .unwrap();
    let state_name = state.name().unwrap();
    let at = symbol_offset(&original, state_name) + 512;
    let linked = symbol_offset(&file, state_name) + 512;
    let mut changed_original = b.buffer.clone();
    let mut changed = image.clone();
    assert_eq!((changed_original[at], changed[linked]), (1, 1));
    changed_original[at] = 2;
    changed[linked] = 2;
    assert!(check(&changed).is_err());
    // Changing the original and linked initializer together cannot pass
    // the independent fixed table/next-handle specification.
    assert!(
        bind_data(
            &b.candidate,
            b.mode,
            &changed_original,
            b.io.as_deref(),
            &changed
        )
        .is_err()
    );
    if b.mode.utf8() {
        let mut changed = image.clone();
        let ro = file.section_by_name(".rodata").unwrap();
        changed[ro.file_range().unwrap().0 as usize] ^= 1;
        assert!(check(&changed).is_err());
    }
    let text = facts.sections.iter().find(|s| s.name == ".text").unwrap();
    assert!(!facts.layout.gaps.is_empty());
    let (lo, _) = facts.layout.gaps[0];
    let mut changed = image.clone();
    changed[(text.offset + lo - text.address) as usize] = 0xcc;
    assert!(check(&changed).unwrap_err().contains("alignment NOP"));
    for section in &facts.sections {
        let changed = detached_section(image, &section.name);
        let failure = check(&changed).unwrap_err();
        assert!(
            failure.contains("section file-range/loader identity"),
            "{}: {failure}",
            section.name
        );
    }
    // A symbol alias or extra writable zero tail cannot survive the
    // original exact extent/role checks even if old result is unchanged.
    let sym = file
        .symbols()
        .find(|s| s.name() == Ok("rable_buffer_write"))
        .unwrap();
    let start = file.symbols().find(|s| s.name() == Ok("_start")).unwrap();
    let symtab = file
        .section_by_name(".symtab")
        .unwrap()
        .file_range()
        .unwrap()
        .0 as usize;
    let mut changed = image.clone();
    let at = symtab + sym.index().0 * 24 + 8;
    changed[at..at + 8].copy_from_slice(&start.address().to_le_bytes());
    assert!(check(&changed).is_err());
    let ph = scalar(image, 32, 8).unwrap() as usize;
    let count = scalar(image, 56, 2).unwrap() as usize;
    let writable = (0..count)
        .map(|i| ph + 56 * i)
        .find(|&at| {
            scalar(image, at as u64, 4).unwrap() == 1
                && scalar(image, at as u64 + 4, 4).unwrap() == 6
        })
        .unwrap();
    let mut changed = image.clone();
    changed[writable + 4] = 7;
    assert!(check(&changed).is_err());
    let mut changed = image.clone();
    let size = scalar(image, writable as u64 + 40, 8).unwrap();
    changed[writable + 40..writable + 48].copy_from_slice(&(size + 8).to_le_bytes());
    assert!(check(&changed).is_err());
    assert_eq!(check(image).unwrap(), *facts);
}

#[cfg(test)]
fn utf8_append_source() -> String {
    let src = Case::Append.source();
    let result = src.replace(
        "let mut left: String",
        "let valid: bool = vec_utf8_valid(&a);
    let mut left: String",
    );
    assert_ne!(src, result);
    result
}
#[test]
fn original_byte_existing_runtime_modes_same_held_owner_utf8_and_io_model_no_launch() {
    let mut negatives = Negatives::default();
    for (mode, source) in [
        (Mode::Plain, Case::Closed.source()),
        (Mode::PlainIo, Case::IoWithEmptyOwner.source()),
        (Mode::Utf8, Case::OwningResult.source()),
        (Mode::Utf8Append, utf8_append_source()),
    ] {
        let proof = source_proof(&source);
        let prepared = Prepared::new(&proof).unwrap();
        assert_eq!(Mode::select(&prepared.plan.payload().needs).unwrap(), mode);
        let mut bound = HeldBinding::stage(&prepared).unwrap();
        let facts = bound.check(&prepared).unwrap();
        mutate_retained(&bound, &facts);
        let detached = source_proof(&source);
        assert!(bound.check(&Prepared::new(&detached).unwrap()).is_err());
        bound.buffer[0] ^= 1;
        assert!(bound.check(&prepared).unwrap_err().contains("seal differs"));
        bound.buffer[0] ^= 1;
        // A coordinated in-memory linked seal change still does not match
        // the independently held original read-only inode.
        bound.held.bytes[0] ^= 1;
        bound.image_seal[0] ^= 1;
        assert!(bound.check(&prepared).is_err());
        bound.held.bytes[0] ^= 1;
        bound.image_seal[0] ^= 1;
        let (report, actual) = bound.run(prepared, &mut negatives).unwrap();
        assert_eq!(facts, actual);
        assert!(report.actual.complete > 0);
        if matches!(mode, Mode::Utf8 | Mode::Utf8Append) {
            assert!(report.actual.utf8_false + report.actual.utf8_true > 0);
        }
        println!(
            "original byte mode {mode:?}: {} funcs, {} text relocs, {} complete + {} missing, {} original policies, {} semantic alignment gaps",
            facts.functions,
            facts.relative + facts.absolute + facts.signed,
            report.actual.complete,
            report.actual.missing,
            report.actual.policies,
            facts.layout.gaps.len()
        );
    }
    negatives.finish();
}
#[test]
fn original_byte_bulk_only_runtime_same_held_append_model_no_launch() {
    // The existing original Append fixture requires bulk operations, but no
    // UTF8 validator and no I/O. Select exactly this mode before linking.
    let source = Case::Append.source();
    let proof = source_proof(&source);
    let prepared = Prepared::new(&proof).unwrap();
    assert_eq!(
        Mode::select(&prepared.plan.payload().needs).unwrap(),
        Mode::BulkOnly
    );
    let mut bound = HeldBinding::stage(&prepared).unwrap();
    let facts = bound.check(&prepared).unwrap();
    assert_eq!(facts.functions, 10);
    assert_eq!(facts.relative + facts.absolute + facts.signed, 222);
    mutate_retained(&bound, &facts);

    // Check wrong original mode directly, without relying on the outer
    // private seal. Check a relocated original field moved by one byte.
    let wrong = crate::buffer_link::compile_buffer_runtime(true, true).unwrap();
    assert!(bind_original_bulk_only_runtime(&wrong, &bound.held.bytes).is_err());
    let original = Elf::parse(bound.buffer.as_slice()).unwrap();
    let relocation = original
        .section_by_name(".rela.text.rable_buffer_append_from")
        .unwrap();
    let (at, _) = relocation.file_range().unwrap();
    let at = at as usize;
    let mut changed = bound.buffer.clone();
    changed[at] ^= 1;
    assert!(bind_original_bulk_only_runtime(&changed, &bound.held.bytes).is_err());
    let linked = Elf::parse(bound.held.bytes.as_slice()).unwrap();
    for name in [
        "rable_buffer_append_from",
        "rable_buffer_reserve_additional",
    ] {
        let mut changed = bound.held.bytes.clone();
        changed[symbol_offset(&linked, name)] ^= 1;
        assert!(bind_original_bulk_only_runtime(&bound.buffer, &changed).is_err());
    }
    let detached = source_proof(&source);
    assert!(bound.check(&Prepared::new(&detached).unwrap()).is_err());
    bound.buffer[0] ^= 1;
    assert!(bound.check(&prepared).unwrap_err().contains("seal differs"));
    bound.buffer[0] ^= 1;
    bound.held.bytes[0] ^= 1;
    bound.image_seal[0] ^= 1;
    assert!(bound.check(&prepared).is_err());
    bound.held.bytes[0] ^= 1;
    bound.image_seal[0] ^= 1;

    let mut negatives = Negatives::default();
    let (report, actual) = bound.run(prepared, &mut negatives).unwrap();
    assert_eq!(facts, actual);
    assert_eq!(
        (
            report.actual.complete,
            report.actual.missing,
            report.actual.policies
        ),
        (6, 5, 2)
    );
    assert!(report.actual.writes > 0 && report.actual.releases > 0);
    assert_eq!(report.actual.utf8_false + report.actual.utf8_true, 0);
    println!(
        "original byte BulkOnly: {} funcs, 222 text relocs, {} complete + {} missing, {} original policies, {} semantic alignment gaps",
        facts.functions,
        report.actual.complete,
        report.actual.missing,
        report.actual.policies,
        facts.layout.gaps.len()
    );
}

#[test]
fn original_byte_utf8_io_support_pair_same_held_original_model_no_launch() {
    // Exact previously proved source from the original mode diagnostic:
    // empty owner UTF8 observation plus ordinary controlled read/write.
    let proof = source_proof(&utf8_io_metadata::source());
    let prepared = Prepared::new(&proof).unwrap();
    assert_eq!(
        Mode::select(&prepared.plan.payload().needs).unwrap(),
        Mode::Utf8Io
    );
    let mut bound = HeldBinding::stage(&prepared).unwrap();
    let facts = bound.check(&prepared).unwrap();
    assert_eq!(
        (
            facts.functions,
            facts.relative,
            facts.absolute,
            facts.signed,
            facts.state,
            facts.unwind_refs
        ),
        (11, 147, 16, 23, 520, 11)
    );
    mutate_retained(&bound, &facts);
    let file = Elf::parse(bound.held.bytes.as_slice()).unwrap();
    let mut changed_io_bytes = 0;
    for name in ["rable_io_read_byte", "rable_io_write_byte"] {
        let start = symbol_offset(&file, name);
        let (_, size) = facts.layout.bodies[name];
        for at in start..start + size as usize {
            let mut changed = bound.held.bytes.clone();
            changed[at] ^= 1;
            assert!(
                bind_data(
                    &bound.candidate,
                    bound.mode,
                    &bound.buffer,
                    bound.io.as_deref(),
                    &changed
                )
                .is_err()
            );
            changed_io_bytes += 1;
        }
    }
    assert_eq!(changed_io_bytes, 111);
    let ro = file.section_by_name(".rodata").unwrap();
    let (at, size) = ro.file_range().unwrap();
    assert_eq!(size, 63);
    for at in at..at + size {
        let mut changed = bound.held.bytes.clone();
        changed[at as usize] ^= 1;
        assert!(
            bind_data(
                &bound.candidate,
                bound.mode,
                &bound.buffer,
                bound.io.as_deref(),
                &changed
            )
            .is_err()
        );
    }
    let wrong = crate::buffer_link::compile_buffer_runtime(false, false).unwrap();
    assert!(
        bind_data(
            &bound.candidate,
            bound.mode,
            &wrong,
            bound.io.as_deref(),
            &bound.held.bytes
        )
        .is_err()
    );
    assert!(
        bind_data(
            &bound.candidate,
            bound.mode,
            &bound.buffer,
            Some(&wrong),
            &bound.held.bytes
        )
        .is_err()
    );
    assert!(
        bind_data(
            &bound.candidate,
            bound.mode,
            &bound.buffer,
            None,
            &bound.held.bytes
        )
        .is_err()
    );
    let io = bound.io.as_ref().unwrap();
    let raw = Elf::parse(io.as_slice()).unwrap();
    let raw_at = symbol_offset(&raw, "rable_io_read_byte");
    let link_at = symbol_offset(&file, "rable_io_read_byte");
    let mut changed_io = io.clone();
    changed_io[raw_at] ^= 1;
    assert!(
        bind_data(
            &bound.candidate,
            bound.mode,
            &bound.buffer,
            Some(&changed_io),
            &bound.held.bytes
        )
        .is_err()
    );
    let detached = source_proof(&utf8_io_metadata::source());
    assert!(bound.check(&Prepared::new(&detached).unwrap()).is_err());
    bound.io.as_mut().unwrap()[raw_at] ^= 1;
    bound.held.bytes[link_at] ^= 1;
    assert!(bound.check(&prepared).unwrap_err().contains("seal differs"));
    bound.io.as_mut().unwrap()[raw_at] ^= 1;
    bound.held.bytes[link_at] ^= 1;
    bound.held.bytes[0] ^= 1;
    bound.image_seal[0] ^= 1;
    assert!(bound.check(&prepared).is_err());
    bound.held.bytes[0] ^= 1;
    bound.image_seal[0] ^= 1;

    let mut negatives = Negatives::default();
    let (report, actual) = bound.run(prepared, &mut negatives).unwrap();
    assert_eq!(facts, actual);
    assert_eq!(
        (
            report.actual.complete,
            report.actual.missing,
            report.actual.policies
        ),
        (514, 257, 1032)
    );
    assert_eq!(report.actual.utf8_false, 0);
    // Empty owner has exact inline UTF8=true; no runtime validation
    // call occurs on the empty path. Exercise actual UTF8 calls below.
    assert_eq!(report.actual.utf8_true, 0);
    assert_eq!(report.actual.runtime_calls, 1282);
    report.check_source(&proof).unwrap();
    assert!(report.check_source(&detached).is_err());
    println!(
        "original UTF8+IO: {} funcs, 186 text relocation mutations +111 IO body bytes +63 table bytes, 514 complete +257 missing, 1032 policies, {} semantic alignment gaps",
        facts.functions,
        facts.layout.gaps.len()
    );

    // Actual allocated UTF8 validation, both invalid and valid byte, plus
    // one original write operation. No 258-read x allocator history
    // cross-product: retain the existing finite trace envelope.
    for (byte, valid) in [(255, false), (65, true)] {
        let src = Case::OwningResult
            .source()
            .replace("effects [Alloc]", "effects [Alloc, Io]")
            .replace(
                "vec_try_push(&mut v, 255)",
                &format!("vec_try_push(&mut v, {byte})"),
            )
            .replace(
                "let converted:Result",
                "let sent: bool = io_write_byte(7); let converted:Result",
            );
        let p = source_proof(&src);
        let prepared = Prepared::new(&p).unwrap();
        assert_eq!(
            Mode::select(&prepared.plan.payload().needs).unwrap(),
            Mode::Utf8Io
        );
        let bound = HeldBinding::stage(&prepared).unwrap();
        let mut negatives = Negatives::default();
        let (report, actual) = bound.run(prepared, &mut negatives).unwrap();
        assert_eq!(
            (
                actual.functions,
                actual.relative + actual.absolute + actual.signed
            ),
            (11, 186)
        );
        assert_eq!(
            (
                report.actual.complete,
                report.actual.missing,
                report.actual.policies
            ),
            (4, 3, 1032)
        );
        if valid {
            assert!(report.actual.utf8_true > 0 && report.actual.utf8_false == 0);
        } else {
            assert!(report.actual.utf8_false > 0 && report.actual.utf8_true == 0);
        }
        assert!(report.actual.runtime_calls > 4);
        report.check_source(&p).unwrap();
        println!(
            "original UTF8+IO allocated byte {byte}: {} complete +{} missing, {} policies, {} true/{} false runtime validations",
            report.actual.complete,
            report.actual.missing,
            report.actual.policies,
            report.actual.utf8_true,
            report.actual.utf8_false
        );
    }
}

#[test]
fn original_byte_bulk_io_support_pair_same_held_original_model_no_launch() {
    // Measured exact original source: allocated Append plus one write,
    // successful suffix 66 and failure paths, no UTF8 table/runtime.
    let proof = source_proof(&bulk_io_metadata::source());
    let prepared = Prepared::new(&proof).unwrap();
    assert_eq!(
        Mode::select(&prepared.plan.payload().needs).unwrap(),
        Mode::BulkIo
    );
    let mut bound = HeldBinding::stage(&prepared).unwrap();
    let facts = bound.check(&prepared).unwrap();
    assert_eq!(
        (
            facts.functions,
            facts.relative,
            facts.absolute,
            facts.signed,
            facts.state,
            facts.unwind_refs
        ),
        (12, 163, 16, 43, 520, 12)
    );
    mutate_retained(&bound, &facts);
    let file = Elf::parse(bound.held.bytes.as_slice()).unwrap();
    assert!(file.section_by_name(".rodata").is_none());
    let check = |bytes: &[u8]| {
        bind_data(
            &bound.candidate,
            bound.mode,
            &bound.buffer,
            bound.io.as_deref(),
            bytes,
        )
    };
    let mut mutations = 0;
    for name in ["rable_io_read_byte", "rable_io_write_byte"] {
        let start = symbol_offset(&file, name);
        let (_, size) = facts.layout.bodies[name];
        for at in start..start + size as usize {
            let mut changed = bound.held.bytes.clone();
            changed[at] ^= 1;
            assert!(check(&changed).is_err());
            mutations += 1;
        }
    }
    assert_eq!(mutations, 111);
    for name in [
        "rable_buffer_append_from",
        "rable_buffer_reserve_additional",
    ] {
        let mut changed = bound.held.bytes.clone();
        changed[symbol_offset(&file, name)] ^= 1;
        assert!(check(&changed).is_err());
    }
    let wrong = crate::buffer_link::compile_buffer_runtime(true, true).unwrap();
    assert!(
        bind_data(
            &bound.candidate,
            bound.mode,
            &wrong,
            bound.io.as_deref(),
            &bound.held.bytes
        )
        .is_err()
    );
    assert!(
        bind_data(
            &bound.candidate,
            bound.mode,
            &bound.buffer,
            Some(&wrong),
            &bound.held.bytes
        )
        .is_err()
    );
    assert!(
        bind_data(
            &bound.candidate,
            bound.mode,
            &bound.buffer,
            None,
            &bound.held.bytes
        )
        .is_err()
    );

    let orig = Elf::parse(bound.buffer.as_slice()).unwrap();
    let (offset, _) = orig
        .section_by_name(".rela.text.rable_buffer_append_from")
        .unwrap()
        .file_range()
        .unwrap();
    let mut changed = bound.buffer.clone();
    changed[offset as usize] ^= 1;
    assert!(
        bind_data(
            &bound.candidate,
            bound.mode,
            &changed,
            bound.io.as_deref(),
            &bound.held.bytes
        )
        .is_err()
    );

    let io = bound.io.as_ref().unwrap();
    let raw = Elf::parse(io.as_slice()).unwrap();
    let raw_at = symbol_offset(&raw, "rable_io_write_byte");
    let link_at = symbol_offset(&file, "rable_io_write_byte");
    let mut changed_io = io.clone();
    changed_io[raw_at] ^= 1;
    assert!(
        bind_data(
            &bound.candidate,
            bound.mode,
            &bound.buffer,
            Some(&changed_io),
            &bound.held.bytes
        )
        .is_err()
    );
    let detached = source_proof(&bulk_io_metadata::source());
    assert!(bound.check(&Prepared::new(&detached).unwrap()).is_err());
    bound.io.as_mut().unwrap()[raw_at] ^= 1;
    bound.held.bytes[link_at] ^= 1;
    assert!(bound.check(&prepared).unwrap_err().contains("seal differs"));
    bound.io.as_mut().unwrap()[raw_at] ^= 1;
    bound.held.bytes[link_at] ^= 1;
    bound.held.bytes[0] ^= 1;
    bound.image_seal[0] ^= 1;
    assert!(bound.check(&prepared).is_err());
    bound.held.bytes[0] ^= 1;
    bound.image_seal[0] ^= 1;

    let mut negatives = Negatives::default();
    let (report, actual) = bound.run(prepared, &mut negatives).unwrap();
    assert_eq!(facts, actual);
    assert_eq!(
        (
            report.actual.complete,
            report.actual.missing,
            report.actual.policies
        ),
        (12, 11, 1032)
    );
    assert_eq!(report.actual.utf8_false + report.actual.utf8_true, 0);
    assert!(report.actual.writes > 0 && report.actual.releases > 0);
    // Full event/byte/call comparator was run over each exact history.
    // The successful suffix comes from the actual checked Append path,
    // and both write replies must coexist with it.
    for success in [false, true] {
        assert!(report.histories.iter().any(|h| matches!(&h.completion, Completion::Returned(obs) if obs.return_value == Value::U8(66) && obs.write.is_some_and(|w| w.byte==7 && w.success==success))));
    }
    report.check_source(&proof).unwrap();
    assert!(report.check_source(&detached).is_err());
    println!(
        "original bulk+IO: {} funcs, 222 text relocation mutations +111 IO body bytes, 12 complete +11 missing,1032 policies, {} runtime calls, {} storage writes, {} releases, {} alignment gaps",
        facts.functions,
        report.actual.runtime_calls,
        report.actual.writes,
        report.actual.releases,
        facts.layout.gaps.len()
    );
}

#[test]
fn original_byte_utf8_append_io_support_pair_same_held_original_model_no_launch() {
    // Measured exact original source: allocated Append plus one write,
    // successful suffix 66 and failure paths, actual UTF8 validation.
    let proof = source_proof(&utf8_append_io_metadata::source());
    let prepared = Prepared::new(&proof).unwrap();
    assert_eq!(
        Mode::select(&prepared.plan.payload().needs).unwrap(),
        Mode::Utf8AppendIo
    );
    let mut bound = HeldBinding::stage(&prepared).unwrap();
    let facts = bound.check(&prepared).unwrap();
    assert_eq!(
        (
            facts.functions,
            facts.relative,
            facts.absolute,
            facts.signed,
            facts.state,
            facts.unwind_refs
        ),
        (13, 179, 16, 48, 520, 13)
    );
    mutate_retained(&bound, &facts);
    let file = Elf::parse(bound.held.bytes.as_slice()).unwrap();
    let ro = file.section_by_name(".rodata").unwrap();
    let (ro_at, ro_size) = ro.file_range().unwrap();
    assert_eq!(ro_size, 63);
    let check = |bytes: &[u8]| {
        bind_data(
            &bound.candidate,
            bound.mode,
            &bound.buffer,
            bound.io.as_deref(),
            bytes,
        )
    };
    let mut mutations = 0;
    for name in ["rable_io_read_byte", "rable_io_write_byte"] {
        let start = symbol_offset(&file, name);
        let (_, size) = facts.layout.bodies[name];
        for at in start..start + size as usize {
            let mut changed = bound.held.bytes.clone();
            changed[at] ^= 1;
            assert!(check(&changed).is_err());
            mutations += 1;
        }
    }
    assert_eq!(mutations, 111);
    for at in ro_at..ro_at + ro_size {
        let mut changed = bound.held.bytes.clone();
        changed[at as usize] ^= 1;
        assert!(check(&changed).is_err());
    }
    for name in [
        "rable_buffer_append_from",
        "rable_buffer_reserve_additional",
    ] {
        let mut changed = bound.held.bytes.clone();
        changed[symbol_offset(&file, name)] ^= 1;
        assert!(check(&changed).is_err());
    }
    let wrong = crate::buffer_link::compile_buffer_runtime(false, true).unwrap();
    assert!(
        bind_data(
            &bound.candidate,
            bound.mode,
            &wrong,
            bound.io.as_deref(),
            &bound.held.bytes
        )
        .is_err()
    );
    assert!(
        bind_data(
            &bound.candidate,
            bound.mode,
            &bound.buffer,
            Some(&wrong),
            &bound.held.bytes
        )
        .is_err()
    );
    assert!(
        bind_data(
            &bound.candidate,
            bound.mode,
            &bound.buffer,
            None,
            &bound.held.bytes
        )
        .is_err()
    );

    let orig = Elf::parse(bound.buffer.as_slice()).unwrap();
    let (offset, _) = orig
        .section_by_name(".rela.text.rable_buffer_append_from")
        .unwrap()
        .file_range()
        .unwrap();
    let mut changed = bound.buffer.clone();
    changed[offset as usize] ^= 1;
    assert!(
        bind_data(
            &bound.candidate,
            bound.mode,
            &changed,
            bound.io.as_deref(),
            &bound.held.bytes
        )
        .is_err()
    );

    let io = bound.io.as_ref().unwrap();
    let raw = Elf::parse(io.as_slice()).unwrap();
    let raw_at = symbol_offset(&raw, "rable_io_write_byte");
    let link_at = symbol_offset(&file, "rable_io_write_byte");
    let mut changed_io = io.clone();
    changed_io[raw_at] ^= 1;
    assert!(
        bind_data(
            &bound.candidate,
            bound.mode,
            &bound.buffer,
            Some(&changed_io),
            &bound.held.bytes
        )
        .is_err()
    );
    let detached = source_proof(&utf8_append_io_metadata::source());
    assert!(bound.check(&Prepared::new(&detached).unwrap()).is_err());
    bound.io.as_mut().unwrap()[raw_at] ^= 1;
    bound.held.bytes[link_at] ^= 1;
    assert!(bound.check(&prepared).unwrap_err().contains("seal differs"));
    bound.io.as_mut().unwrap()[raw_at] ^= 1;
    bound.held.bytes[link_at] ^= 1;
    bound.held.bytes[0] ^= 1;
    bound.image_seal[0] ^= 1;
    assert!(bound.check(&prepared).is_err());
    bound.held.bytes[0] ^= 1;
    bound.image_seal[0] ^= 1;

    let mut negatives = Negatives::default();
    let (report, actual) = bound.run(prepared, &mut negatives).unwrap();
    assert_eq!(facts, actual);
    assert_eq!(
        (
            report.actual.complete,
            report.actual.missing,
            report.actual.policies
        ),
        (12, 11, 1032)
    );
    assert_eq!(report.actual.utf8_false, 0);
    assert!(report.actual.utf8_true > 0);
    assert!(report.actual.writes > 0 && report.actual.releases > 0);
    // Full event/byte/call comparator was run over each exact history.
    // The successful suffix comes from the actual checked Append path,
    // and both write replies must coexist with it.
    for success in [false, true] {
        assert!(report.histories.iter().any(|h| matches!(&h.completion, Completion::Returned(obs) if obs.return_value == Value::U8(66) && obs.write.is_some_and(|w| w.byte==7 && w.success==success))));
    }
    report.check_source(&proof).unwrap();
    assert!(report.check_source(&detached).is_err());
    println!(
        "original UTF8+Append+IO actual UTF8: {} true, {} false",
        report.actual.utf8_true, report.actual.utf8_false
    );
    println!(
        "original UTF8+Append+IO: {} funcs, 243 text relocation mutations +111 IO body bytes +63 table bytes, 12 complete +11 missing,1032 policies, {} runtime calls, {} storage writes, {} releases, {} alignment gaps",
        facts.functions,
        report.actual.runtime_calls,
        report.actual.writes,
        report.actual.releases,
        facts.layout.gaps.len()
    );
}

#[test]
fn original_byte_runtime_unsupported_modes_refused_by_source_before_producer_no_launch() {
    // The remaining impossible/no-support mode shapes fail closed.
    // These are selector-only controls, not claimed accepted source.
    for (utf8, bulk, io) in [
        (false, false, false),
        (true, false, false),
        (false, true, false),
        (true, true, false),
        (true, false, true),
        (false, true, true),
        (true, true, true),
    ] {
        assert!(
            Mode::select(&RuntimeNeeds {
                buffer: false,
                utf8,
                bulk,
                io
            })
            .is_err()
        );
    }
    // A real original proof can still exceed the narrower trace envelope:
    // reject before any producer, even though its mode is now catalogued.
    let combined = utf8_append_io_metadata::source()
        .replace("vec_try_reserve(&mut a, 1)", "vec_try_reserve(&mut a, 65)");
    let proof = source_proof(&combined);
    let failure = Prepared::new(&proof).err().unwrap();
    assert!(
        failure.contains("fixed allocation extent exceeded"),
        "{failure}"
    );
}

#[cfg(test)]
#[path = "implicit_byte_owner_bulk_runtime_metadata.rs"]
mod bulk_metadata;

#[cfg(test)]
#[path = "implicit_byte_owner_pure_io_metadata.rs"]
mod pure_io_metadata;

#[path = "implicit_byte_owner_pure_io_binding.rs"]
mod pure_io_binding;

#[cfg(test)]
#[path = "implicit_byte_owner_utf8_io_metadata.rs"]
mod utf8_io_metadata;

#[cfg(test)]
#[path = "implicit_byte_owner_bulk_io_metadata.rs"]
mod bulk_io_metadata;

#[cfg(test)]
#[path = "implicit_byte_owner_utf8_append_io_metadata.rs"]
mod utf8_append_io_metadata;

#[cfg(any(test, feature = "own-o0-original-byte-replay"))]
#[path = "implicit_byte_owner_sealed_replay.rs"]
mod sealed_replay;

#[cfg(feature = "own-o0-original-byte-replay")]
pub use sealed_replay::{OwnO0OriginalByteModelArtifact, capture_own_original_byte_model};

#[cfg(feature = "own-o0-original-byte-nonexec-publication")]
pub use sealed_replay::OwnO0ByteOutputDirectory;

#[cfg(feature = "own-o0-original-byte-build")]
pub use sealed_replay::{OwnO0OriginalByteBuildArtifact, prepare_own_original_byte_build};

#[cfg(feature = "own-o0-original-file-nonexec-publication")]
pub(crate) use sealed_replay::publish_selected_file_data;

#[cfg(any(
    feature = "own-o0-original-file-build",
    feature = "own-o0-original-file-combined-build"
))]
pub(crate) use sealed_replay::publish_restricted_file_build;
