//! Deterministic private ET_REL envelope for the exact combined Stream13
//! source. Own text/reloc serialization; independent object-reader readback.
//! No Cranelift lowering, linker execution, retained ELF or model admission.
use super::stream_combined_manifest::{self as manifest, Binding, Identity, Manifest};
use object_reader::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationFlags,
    RelocationTarget, SectionFlags, SectionKind, SymbolFlags, SymbolKind, read::elf::ElfFile64,
};
use rable_logic::VerifiedStreamTransition;
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
fn err(reason: &str) -> String {
    format!("private Stream13 object: {reason}")
}
const HEADER: usize = 64;
const SHDR: usize = 64;
const SYM: usize = 24;
const RELA: usize = 24;
const SECTIONS: usize = 7;
const IDENT: [u8; 16] = [0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
const SH_NAMES: &[u8] = b"\0.text\0.rela.text\0.symtab\0.strtab\0.shstrtab\0.note.GNU-stack\0";
const TEXT_MAX: usize = 1024 * 1024;
const RELOC_MAX: usize = 4096;
const SYMBOL_MAX: usize = 67;
const CALL_ADDEND: i64 = -4;
const PC32: u64 = 2;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct LinkRecipe {
    pub(super) startup: &'static str,
    pub(super) imports: [(&'static str, usize); 2],
    pub(super) global_entry: &'static str,
    pub(super) private_output: &'static str,
}
fn recipe() -> R<LinkRecipe> {
    // Exact original fixed I/O support object and startup, not arbitrary
    // runtime paths or caller-provided linker options.
    let imports = crate::io_link::IO_FUNCTIONS;
    if imports
        != [
            (super::stream_link_plan::READ, 0),
            (super::stream_link_plan::WRITE, 1),
        ]
    {
        return Err(err("original fixed byte runtime signature differs"));
    }
    Ok(LinkRecipe {
        startup: crate::START,
        imports,
        global_entry: super::stream_link_plan::CALLER,
        private_output: "model-only-own-stream13",
    })
}
#[derive(Debug)]
pub(super) struct Candidate<'p> {
    manifest: Manifest<'p>,
    object: Vec<u8>,
    recipe: LinkRecipe,
}
impl<'p> Candidate<'p> {
    pub(super) fn build(proof: &'p VerifiedStreamTransition) -> R<Self> {
        let manifest = manifest::prepare(proof)?;
        let object = encode(&manifest)?;
        audit_object(&object, &manifest)?;
        Ok(Self {
            manifest,
            object,
            recipe: recipe()?,
        })
    }
    pub(super) fn proof(&self) -> &'p VerifiedStreamTransition {
        self.manifest.original.proof
    }
    pub(super) fn object(&self) -> &[u8] {
        &self.object
    }
    pub(super) fn manifest(&self) -> &Manifest<'p> {
        &self.manifest
    }
    pub(super) fn recipe(&self) -> LinkRecipe {
        self.recipe
    }
    pub(super) fn recheck(&self) -> R<()> {
        self.rechecked_manifest().map(|_| ())
    }
    // Fresh original manifest with a fresh original finite validation
    // deadline. Every old source row and encoded object field is still
    // checked exactly; the timestamp itself is not evidence.
    pub(super) fn rechecked_manifest(&self) -> R<Manifest<'p>> {
        let fresh = manifest::prepare(self.proof())?;
        let original = &self.manifest;
        if !std::ptr::eq(fresh.original.proof, original.original.proof)
            || fresh.text != original.text
            || fresh.symbols != original.symbols
            || fresh.relocations != original.relocations
            || fresh.original.observer != original.original.observer
            || fresh.original.bounds != original.original.bounds
            || fresh.original.corpus.cases.len() != original.original.corpus.cases.len()
            || fresh
                .original
                .corpus
                .cases
                .iter()
                .zip(&original.original.corpus.cases)
                .any(|(l, r)| {
                    l.name != r.name
                        || l.schedule.reads != r.schedule.reads
                        || l.schedule.writes != r.schedule.writes
                        || l.stop != r.stop
                        || l.reads != r.reads
                        || l.writes != r.writes
                })
            || recipe()? != self.recipe
        {
            return Err(err(
                "retained source/object manifest differs from fresh original",
            ));
        }
        audit_object(&self.object, &fresh)?;
        Ok(fresh)
    }
    #[cfg(all(test, feature = "own-o0-stream-report-model"))]
    pub(super) fn test_replace_source_stop(
        &mut self,
        index: usize,
        stop: rable_semantics::bounded_multi_line_reference::Stop,
    ) -> rable_semantics::bounded_multi_line_reference::Stop {
        std::mem::replace(&mut self.manifest.original.corpus.cases[index].stop, stop)
    }
    #[cfg(test)]
    pub(super) fn require_linked_model(&self) -> R<()> {
        self.manifest.require_linked_model()
    }
}
fn bounded(m: &Manifest<'_>) -> R<()> {
    if m.text.is_empty()
        || m.text.len() > TEXT_MAX
        || m.relocations.len() > RELOC_MAX
        || m.symbols.len() > SYMBOL_MAX
        || m.symbols.len() != m.original.definitions.len() + 3
        || m.relocations.len() < 35
    {
        return Err(err("exact combined object extent differs"));
    }
    let mut ids = BTreeSet::new();
    let mut names = BTreeSet::new();
    for s in &m.symbols {
        if !ids.insert(s.identity)
            || !names.insert(s.name.as_str())
            || s.name.is_empty()
            || s.name.as_bytes().contains(&0)
        {
            return Err(err("duplicate or invalid exact symbol"));
        }
        let expected = match s.identity {
            Identity::Caller => (
                Binding::GlobalCaller,
                super::stream_link_plan::CALLER.to_owned(),
            ),
            Identity::Local(id) => (Binding::LocalFunction, id.symbol()),
            Identity::Read => (
                Binding::RuntimeImport,
                super::stream_link_plan::READ.to_owned(),
            ),
            Identity::Write => (
                Binding::RuntimeImport,
                super::stream_link_plan::WRITE.to_owned(),
            ),
        };
        if (s.binding, &s.name) != (expected.0, &expected.1) {
            return Err(err("exact source symbol/binding differs"));
        }
        match s.binding {
            Binding::LocalFunction | Binding::GlobalCaller => {
                let base = s
                    .offset
                    .ok_or_else(|| err("defined symbol offset absent"))?;
                if !base.is_multiple_of(16)
                    || s.bytes == 0
                    || base.checked_add(s.bytes).is_none_or(|n| n > m.text.len())
                {
                    return Err(err("defined symbol outside exact text"));
                }
            }
            Binding::RuntimeImport if s.offset.is_none() && s.bytes == 0 => {}
            _ => return Err(err("invalid runtime symbol shape")),
        }
    }
    if ![Identity::Caller, Identity::Read, Identity::Write]
        .iter()
        .all(|id| ids.contains(id))
    {
        return Err(err("missing exact caller/runtime symbol"));
    }
    let mut previous = 0;
    for r in &m.relocations {
        let p = r
            .displacement
            .checked_sub(1)
            .ok_or_else(|| err("call displacement lacks opcode"))?;
        let owner = m
            .symbols
            .iter()
            .find(|s| s.identity == r.owner)
            .ok_or_else(|| err("call owner symbol absent"))?;
        if !ids.contains(&r.target)
            || r.target == Identity::Caller
            || r.addend != CALL_ADDEND
            || owner
                .offset
                .and_then(|base| base.checked_add(r.opcode_in_body))
                != Some(p)
            || r.opcode_in_body
                .checked_add(5)
                .is_none_or(|n| n > owner.bytes)
            || p < previous
            || m.text.get(p..p + 5) != Some(&[0xe8, 0, 0, 0, 0])
        {
            return Err(err(
                "exact call relocation/owner/target/placeholder differs",
            ));
        }
        previous = p + 5;
    }
    Ok(())
}
fn align8(n: usize) -> R<usize> {
    n.checked_add(7)
        .map(|n| n & !7)
        .ok_or_else(|| err("object offset alignment overflow"))
}
fn put(b: &mut [u8], at: usize, bytes: &[u8]) {
    b[at..at + bytes.len()].copy_from_slice(bytes);
}
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct Section {
    name: u32,
    kind: u32,
    flags: u64,
    offset: u64,
    size: u64,
    link: u32,
    info: u32,
    align: u64,
    entry: u64,
}
impl Section {
    fn write(self, b: &mut [u8]) {
        put(b, 0, &self.name.to_le_bytes());
        put(b, 4, &self.kind.to_le_bytes());
        put(b, 8, &self.flags.to_le_bytes());
        put(b, 24, &self.offset.to_le_bytes());
        put(b, 32, &self.size.to_le_bytes());
        put(b, 40, &self.link.to_le_bytes());
        put(b, 44, &self.info.to_le_bytes());
        put(b, 48, &self.align.to_le_bytes());
        put(b, 56, &self.entry.to_le_bytes());
    }
}
fn encode(m: &Manifest<'_>) -> R<Vec<u8>> {
    bounded(m)?;
    let ordered = m
        .symbols
        .iter()
        .filter(|s| s.binding == Binding::LocalFunction)
        .chain(
            m.symbols
                .iter()
                .filter(|s| s.binding != Binding::LocalFunction),
        )
        .collect::<Vec<_>>();
    let local_count = 1 + m
        .symbols
        .iter()
        .filter(|s| s.binding == Binding::LocalFunction)
        .count();
    let mut strings = vec![0];
    let mut symbols = vec![0; SYM];
    let mut by_id = BTreeMap::new();
    for (i, s) in ordered.iter().enumerate() {
        let name = strings.len() as u32;
        strings.extend_from_slice(s.name.as_bytes());
        strings.push(0);
        by_id.insert(s.identity, (i + 1) as u64);
        let mut row = [0; SYM];
        put(&mut row, 0, &name.to_le_bytes());
        row[4] = if s.binding == Binding::LocalFunction {
            2
        } else {
            0x12
        };
        if let Some(base) = s.offset {
            put(&mut row, 6, &1u16.to_le_bytes());
            put(&mut row, 8, &(base as u64).to_le_bytes());
            put(&mut row, 16, &(s.bytes as u64).to_le_bytes());
        }
        symbols.extend_from_slice(&row);
    }
    let mut relocs = vec![];
    for r in &m.relocations {
        let index = *by_id
            .get(&r.target)
            .ok_or_else(|| err("relocation symbol absent"))?;
        relocs.extend_from_slice(&(r.displacement as u64).to_le_bytes());
        relocs.extend_from_slice(&((index << 32) | PC32).to_le_bytes());
        relocs.extend_from_slice(&CALL_ADDEND.to_le_bytes());
    }
    let mut image = vec![0; HEADER];
    image.extend_from_slice(&m.text);
    let rela_at = align8(image.len())?;
    image.resize(rela_at, 0);
    image.extend(&relocs);
    let sym_at = image.len();
    image.extend(&symbols);
    let str_at = image.len();
    image.extend(&strings);
    let shstr_at = image.len();
    image.extend_from_slice(SH_NAMES);
    let note_at = image.len();
    let shoff = align8(note_at)?;
    image.resize(
        shoff
            .checked_add(SHDR * SECTIONS)
            .ok_or_else(|| err("section extent overflow"))?,
        0,
    );
    put(&mut image, 0, &IDENT);
    put(&mut image, 16, &1u16.to_le_bytes());
    put(&mut image, 18, &62u16.to_le_bytes());
    put(&mut image, 20, &1u32.to_le_bytes());
    put(&mut image, 40, &(shoff as u64).to_le_bytes());
    put(&mut image, 52, &64u16.to_le_bytes());
    put(&mut image, 58, &64u16.to_le_bytes());
    put(&mut image, 60, &7u16.to_le_bytes());
    put(&mut image, 62, &5u16.to_le_bytes());
    let sections = [
        Section::default(),
        Section {
            name: 1,
            kind: 1,
            flags: 6,
            offset: HEADER as u64,
            size: m.text.len() as u64,
            align: 16,
            ..Section::default()
        },
        Section {
            name: 7,
            kind: 4,
            flags: 0x40,
            offset: rela_at as u64,
            size: relocs.len() as u64,
            link: 3,
            info: 1,
            align: 8,
            entry: RELA as u64,
        },
        Section {
            name: 18,
            kind: 2,
            offset: sym_at as u64,
            size: symbols.len() as u64,
            link: 4,
            info: local_count as u32,
            align: 8,
            entry: SYM as u64,
            ..Section::default()
        },
        Section {
            name: 26,
            kind: 3,
            offset: str_at as u64,
            size: strings.len() as u64,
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
    for (row, section) in image[shoff..]
        .as_chunks_mut::<SHDR>()
        .0
        .iter_mut()
        .zip(sections)
    {
        section.write(row);
    }
    Ok(image)
}

fn get<const N: usize>(b: &[u8], at: usize) -> R<[u8; N]> {
    b.get(
        at..at
            .checked_add(N)
            .ok_or_else(|| err("readback offset overflow"))?,
    )
    .ok_or_else(|| err("readback field absent"))?
    .try_into()
    .map_err(|_| err("readback field extent"))
}
fn u16_at(b: &[u8], at: usize) -> R<u16> {
    Ok(u16::from_le_bytes(get(b, at)?))
}
fn u32_at(b: &[u8], at: usize) -> R<u32> {
    Ok(u32::from_le_bytes(get(b, at)?))
}
fn u64_at(b: &[u8], at: usize) -> R<u64> {
    Ok(u64::from_le_bytes(get(b, at)?))
}
fn usize_at(b: &[u8], at: usize) -> R<usize> {
    usize::try_from(u64_at(b, at)?).map_err(|_| err("readback address outside usize"))
}
fn section(row: &[u8; SHDR]) -> R<Section> {
    if u64_at(row, 16)? != 0 {
        return Err(err("nonzero ET_REL section address"));
    }
    Ok(Section {
        name: u32_at(row, 0)?,
        kind: u32_at(row, 4)?,
        flags: u64_at(row, 8)?,
        offset: u64_at(row, 24)?,
        size: u64_at(row, 32)?,
        link: u32_at(row, 40)?,
        info: u32_at(row, 44)?,
        align: u64_at(row, 48)?,
        entry: u64_at(row, 56)?,
    })
}
fn checked_range(bytes: &[u8], start: usize, size: usize) -> R<&[u8]> {
    bytes
        .get(
            start
                ..start
                    .checked_add(size)
                    .ok_or_else(|| err("readback range overflow"))?,
        )
        .ok_or_else(|| err("readback range outside image"))
}
/// Read actual ELF header, sections, symbols and relocs against exact
/// manifest; independently parse the result using the existing object reader
/// and unchanged original runtime import/export validation. No writer
/// roundtrip or externally supplied body is an admission path.
fn audit_object(image: &[u8], m: &Manifest<'_>) -> R<()> {
    bounded(m)?;
    if image.get(..16) != Some(&IDENT)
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
        return Err(err("exact ELF64 ET_REL header differs"));
    }
    let shoff = usize_at(image, 40)?;
    if !shoff.is_multiple_of(8)
        || shoff < HEADER
        || shoff.checked_add(SHDR * SECTIONS) != Some(image.len())
    {
        return Err(err("actual section table extent differs"));
    }
    let sections = image[shoff..]
        .as_chunks::<SHDR>()
        .0
        .iter()
        .map(section)
        .collect::<R<Vec<_>>>()?;
    let text_end = HEADER + m.text.len();
    let rela_at = align8(text_end)?;
    let rela_size = m.relocations.len() * RELA;
    let sym_at = rela_at + rela_size;
    let sym_size = (m.symbols.len() + 1) * SYM;
    let str_at = sym_at + sym_size;
    let locals = m
        .symbols
        .iter()
        .filter(|s| s.binding == Binding::LocalFunction)
        .collect::<Vec<_>>();
    let globals = m
        .symbols
        .iter()
        .filter(|s| s.binding != Binding::LocalFunction)
        .collect::<Vec<_>>();
    let ordered = locals.iter().chain(&globals).copied().collect::<Vec<_>>();
    let local_count = 1 + locals.len();
    let mut strings = vec![0];
    let mut offsets = vec![];
    for s in &ordered {
        offsets.push(strings.len());
        strings.extend_from_slice(s.name.as_bytes());
        strings.push(0);
    }
    let shstr_at = str_at + strings.len();
    let note_at = shstr_at + SH_NAMES.len();
    if align8(note_at)? != shoff {
        return Err(err("actual object ordered section extent differs"));
    }
    let expected = [
        Section::default(),
        Section {
            name: 1,
            kind: 1,
            flags: 6,
            offset: HEADER as u64,
            size: m.text.len() as u64,
            align: 16,
            ..Section::default()
        },
        Section {
            name: 7,
            kind: 4,
            flags: 0x40,
            offset: rela_at as u64,
            size: rela_size as u64,
            link: 3,
            info: 1,
            align: 8,
            entry: RELA as u64,
        },
        Section {
            name: 18,
            kind: 2,
            offset: sym_at as u64,
            size: sym_size as u64,
            link: 4,
            info: local_count as u32,
            align: 8,
            entry: SYM as u64,
            ..Section::default()
        },
        Section {
            name: 26,
            kind: 3,
            offset: str_at as u64,
            size: strings.len() as u64,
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
    if sections != expected
        || checked_range(image, HEADER, m.text.len())? != m.text
        || checked_range(image, str_at, strings.len())? != strings
        || checked_range(image, shstr_at, SH_NAMES.len())? != SH_NAMES
        || checked_range(image, text_end, rela_at - text_end)?
            .iter()
            .any(|&v| v != 0)
        || checked_range(image, note_at, shoff - note_at)?
            .iter()
            .any(|&v| v != 0)
    {
        return Err(err("actual section table, text, names or padding differs"));
    }
    if checked_range(image, sym_at, SYM)? != [0u8; SYM] {
        return Err(err("null symbol differs"));
    }
    let mut by_index = BTreeMap::new();
    for (i, s) in ordered.iter().enumerate() {
        let row = checked_range(image, sym_at + (i + 1) * SYM, SYM)?;
        let info = if s.binding == Binding::LocalFunction {
            2
        } else {
            0x12
        };
        if u32_at(row, 0)? as usize != offsets[i]
            || row[4] != info
            || row[5] != 0
            || u16_at(row, 6)? != u16::from(s.offset.is_some())
            || usize_at(row, 8)? != s.offset.unwrap_or(0)
            || usize_at(row, 16)? != s.bytes
        {
            return Err(err(
                "actual local/global symbol bytes, binding or range differs",
            ));
        }
        by_index.insert(i + 1, s.identity);
    }
    for (i, r) in m.relocations.iter().enumerate() {
        let row = checked_range(image, rela_at + i * RELA, RELA)?;
        let info = u64_at(row, 8)?;
        if usize_at(row, 0)? != r.displacement
            || info & 0xffff_ffff != PC32
            || by_index.get(&((info >> 32) as usize)) != Some(&r.target)
            || i64::from_le_bytes(get(row, 16)?) != CALL_ADDEND
        {
            return Err(err("actual ordered PC32/-4 relocation bytes differ"));
        }
    }
    let file =
        ElfFile64::<object_reader::Endianness>::parse(image).map_err(|why| why.to_string())?;
    if file.kind() != ObjectKind::Relocatable
        || file.architecture() != Architecture::X86_64
        || !file.is_64()
        || !file.is_little_endian()
        || file.dynamic_symbols().next().is_some()
    {
        return Err(err(
            "independent object reader rejects static object envelope",
        ));
    }
    let text = file
        .section_by_name(".text")
        .ok_or_else(|| err("independent reader text absent"))?;
    if text.kind() != SectionKind::Text
        || text.align() != 16
        || text.data().map_err(|why| why.to_string())? != m.text
        || text.flags() != (SectionFlags::Elf { sh_flags: 6 })
    {
        return Err(err("independent reader text bytes/flags differ"));
    }
    let by_name = m
        .symbols
        .iter()
        .map(|s| (s.name.as_str(), s))
        .collect::<BTreeMap<_, _>>();
    let mut observed = BTreeSet::new();
    for sym in file.symbols() {
        let name = sym.name().map_err(|why| why.to_string())?;
        if sym.index().0 == 0 && name.is_empty() {
            continue;
        }
        let expected = by_name
            .get(name)
            .ok_or_else(|| err("independent reader unexpected symbol"))?;
        let info = if expected.binding == Binding::LocalFunction {
            2
        } else {
            0x12
        };
        if !observed.insert(name)
            || sym.is_weak()
            || sym.kind() != SymbolKind::Text
            || sym.flags()
                != (SymbolFlags::Elf {
                    st_info: info,
                    st_other: 0,
                })
            || sym.address() != expected.offset.unwrap_or(0) as u64
            || sym.size() != expected.bytes as u64
            || sym.is_global() != (expected.binding != Binding::LocalFunction)
            || sym.is_undefined() != (expected.binding == Binding::RuntimeImport)
            || (expected.offset.is_some()
                && (!sym.is_definition() || sym.section_index() != Some(text.index())))
        {
            return Err(err(
                "independent reader exact symbol identity/range differs",
            ));
        }
    }
    if observed.len() != m.symbols.len() {
        return Err(err("independent reader symbol count differs"));
    }
    let actual = text.relocations().collect::<Vec<_>>();
    if actual.len() != m.relocations.len() {
        return Err(err("independent reader relocation count differs"));
    }
    for ((offset, reloc), expected) in actual.into_iter().zip(&m.relocations) {
        let RelocationTarget::Symbol(id) = reloc.target() else {
            return Err(err("independent reader relocation not symbol"));
        };
        let sym = file.symbol_by_index(id).map_err(|why| why.to_string())?;
        let name = sym.name().map_err(|why| why.to_string())?;
        if offset != expected.displacement as u64
            || reloc.flags() != (RelocationFlags::Elf { r_type: 2 })
            || reloc.addend() != CALL_ADDEND
            || name
                != m.symbols
                    .iter()
                    .find(|s| s.identity == expected.target)
                    .ok_or_else(|| err("expected relocation symbol absent"))?
                    .name
        {
            return Err(err(
                "independent reader relocation target/type/addend differs",
            ));
        }
    }
    crate::buffer_link::validate_object(
        image,
        &m.original.imports,
        &[super::stream_link_plan::CALLER].into(),
    )?;
    Ok(())
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use rable_logic::verify_pure_stream_transition;
    use rable_mir::{RawModuleUnit, pure_stream_transition};
    const SOURCE: &str = r#"
struct State{count:u8,tag:i8,small:i16,medium:i32,wide:i64,mark:u16,top:u64,flag:bool}
struct Report{lo:u64,hi:u64,used:u64}
struct Step{next:State,report:Report,status:u8,stop:bool}
#[verified] #[total] fn ordinary_peer(a:u8)->u8 ensures{result==a}{return a;}
#[verified] #[total] fn rank()->u8 ensures{result==0}{let mut i:u8=2;while i>0 invariant{i<=2} decreases{i}{i=i-1;}return i;}
#[verified] #[total] fn stream_init()->State ensures{result.count==0}{return new State{count:0,tag:-128,small:-32768,medium:-2147483648,wide:-9223372036854775808,mark:65535,top:18446744073709551615,flag:true};}
#[verified] #[total] fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step requires{s.count<=32} requires{used<=16&&kind<=4} ensures{result.next.count<=32}{
    let mut count:u8=s.count;if count<32{count=count+1;}
    let a:[u8;2]=[rank(),0];
    return new Step{next:new State{count,tag:s.tag,small:s.small,medium:s.medium,wide:s.wide,mark:s.mark,top:s.top,flag:!s.flag},report:new Report{lo,hi,used},status:a[0],stop:kind==0&&used==1&&lo==88};
}
"#;
    pub(in super::super) fn proof() -> VerifiedStreamTransition {
        let units = vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(SOURCE).unwrap(),
        }];
        verify_pure_stream_transition(&pure_stream_transition::lower_project(units).unwrap())
            .unwrap()
    }
    #[test]
    fn exact_original_stream13_et_rel_local_symbols_and_independent_readback() {
        let proof = proof();
        let a = Candidate::build(&proof).unwrap();
        let b = Candidate::build(&proof).unwrap();
        assert_eq!(a.object(), b.object());
        assert!(std::ptr::eq(a.proof(), &proof));
        assert_eq!(a.recipe().startup, crate::START);
        assert_eq!(a.recipe().imports, crate::io_link::IO_FUNCTIONS);
        assert_eq!(a.recipe().global_entry, "rable_main");
        assert_eq!(a.recipe().private_output, "model-only-own-stream13");
        a.recheck().unwrap();
        assert!(a.require_linked_model().is_err());
        let file = ElfFile64::<object_reader::Endianness>::parse(a.object()).unwrap();
        assert_eq!(file.kind(), ObjectKind::Relocatable);
        for name in ["rable_fn_0", "rable_fn_1"] {
            let s = file.symbols().find(|s| s.name() == Ok(name)).unwrap();
            assert!(s.is_definition() && !s.is_global());
            assert_eq!(
                s.flags(),
                SymbolFlags::Elf {
                    st_info: 2,
                    st_other: 0
                }
            );
        }
        let imports = file
            .symbols()
            .filter(|s| s.is_undefined())
            .filter_map(|s| s.name().ok())
            .filter(|n| !n.is_empty())
            .collect::<BTreeSet<_>>();
        assert_eq!(
            imports,
            BTreeSet::from(["rable_io_read_byte", "rable_io_write_byte"])
        );
        assert_eq!(
            file.section_by_name(".text").unwrap().data().unwrap(),
            a.manifest().text
        );
    }
    #[test]
    fn actual_et_rel_mutations_fail_before_any_link_or_model() {
        let proof = proof();
        let candidate = Candidate::build(&proof).unwrap();
        let bytes = candidate.object();
        let m = candidate.manifest();
        let shoff = usize_at(bytes, 40).unwrap();
        let rela_at = usize_at(bytes, shoff + 2 * SHDR + 24).unwrap();
        let sym_at = usize_at(bytes, shoff + 3 * SHDR + 24).unwrap();
        let str_at = usize_at(bytes, shoff + 4 * SHDR + 24).unwrap();
        let mutations = [
            (16, 2),                                         // ET_EXEC instead of ET_REL
            (HEADER, bytes[HEADER] ^ 1),                     // actual caller instruction
            (rela_at + 8, 1),                                // non-PC32 type
            (rela_at + 12, 0),                               // change target symbol index
            (rela_at + 16, 0),                               // non--4 addend
            (sym_at + SYM + 4, 0x12),                        // helper promoted to global
            (sym_at + SYM + 8, bytes[sym_at + SYM + 8] ^ 1), // local symbol range
            (str_at + 1, b'Z'),                              // actual local symbol name
            (shoff + 3 * SHDR + 44, 0),                      // first global index
            (shoff + 6 * SHDR + 8, 4),                       // executable stack section flags
        ];
        for (at, value) in mutations {
            let mut changed = bytes.to_vec();
            assert_ne!(changed[at], value, "mutation must change actual bytes {at}");
            changed[at] = value;
            assert!(
                audit_object(&changed, m).is_err(),
                "mutation accepted at {at}"
            );
        }
        assert!(audit_object(&bytes[..bytes.len() - 1], m).is_err());
    }
}
