use super::*;
use crate::o0::fixed_runtime_image::{loads_bufferless_io, validate_unwind_and_inventory};

// Measured exact compiler-owned object at 8f7c6147. Independent original
// text inventory and correspondence, no buffer or writable load. Unwind
// references are checked, not a theorem about linker CIE/FDE rewriting.
pub(super) fn original_io(bytes: &[u8]) -> R<BTreeMap<&'static str, &[u8]>> {
    let names = Mode::PureIo.names();
    crate::buffer_link::validate_object(bytes, &BTreeSet::new(), &names)?;
    let file = Elf::parse(bytes).map_err(|why| why.to_string())?;
    if file.kind() != ObjectKind::Relocatable
        || file.architecture() != Architecture::X86_64
        || !file.is_64()
        || !file.is_little_endian()
        || file.dynamic_symbols().next().is_some()
        || file.sections().count() != 9
        || file.symbols().count() != 5
        || file
            .symbols()
            .any(|s| s.is_definition() && s.kind() == SymbolKind::Data)
    {
        return Err(err("original bufferless IO object inventory differs"));
    }
    let mut sections = vec![];
    let mut result = BTreeMap::new();
    for (name, size) in [("rable_io_read_byte", 52), ("rable_io_write_byte", 59)] {
        let mut defs = file.symbols().filter(|s| s.name() == Ok(name));
        let s = defs
            .next()
            .ok_or_else(|| err("original IO symbol absent"))?;
        let index = s
            .section_index()
            .ok_or_else(|| err("original IO section absent"))?;
        let sec = file
            .section_by_index(index)
            .map_err(|why| why.to_string())?;
        let raw = sec.data().map_err(|why| why.to_string())?;
        if defs.next().is_some()
            || !s.is_definition()
            || !s.is_global()
            || s.is_weak()
            || s.kind() != SymbolKind::Text
            || s.address() != 0
            || s.size() != size
            || sec.kind() != SectionKind::Text
            || !elf_flags(sec.flags(), 6)
            || sec.name() != Ok(format!(".text.{name}").as_str())
            || sec.address() != 0
            || sec.size() != size
            || sec.align() != 16
            || raw.len() as u64 != size
            || sec.relocations().next().is_some()
            || result.insert(name, raw).is_some()
        {
            return Err(err(
                "original IO exact callable and field inventory differs",
            ));
        }
        sections.push(index);
    }
    if result.keys().copied().collect::<BTreeSet<_>>() != names
        || file
            .section_by_name(".eh_frame")
            .is_none_or(|s| s.size() != 64 || s.align() != 8)
    {
        return Err(err("original IO exact unwind inventory differs"));
    }
    validate_unwind_and_inventory(&file, &sections, &[])?;
    Ok(result)
}

fn bind(c: &Candidate<'_>, io: &[u8], image: &[u8]) -> R<Facts> {
    let mode = Mode::PureIo;
    if Mode::select(c.needs())? != mode {
        return Err(err("bufferless source-selected proof differs"));
    }
    c.validate_fixed_runtime(None, Some(io))?;
    c.bind_linked_image(image)?;
    bind_correspondence(c, io, image)
}

pub(super) fn bind_correspondence(c: &Candidate<'_>, io: &[u8], image: &[u8]) -> R<Facts> {
    let mode = Mode::PureIo;
    if Mode::select(c.needs())? != mode {
        return Err(err("bufferless source-selected proof differs"));
    }
    let original = original_io(io)?;
    bind_startup_for(image, mode.names())?;
    let file = Elf::parse(image).map_err(|why| why.to_string())?;
    let loads = loads_bufferless_io(image)?;
    let sections = mapped_sections(&file, image, &loads, mode)?;
    if file
        .symbols()
        .any(|s| s.is_definition() && s.kind() == SymbolKind::Data)
    {
        return Err(err("unexpected bufferless linked data definition"));
    }
    let text = sections
        .iter()
        .find(|s| s.name == ".text")
        .ok_or_else(|| err("original bufferless text absent"))?;
    let mut layout = Layout {
        base: text.address,
        next: text.address,
        bodies: BTreeMap::new(),
        gaps: vec![],
    };
    layout.body("_start", 17, 1)?;
    let caller = Elf::parse(c.object()).map_err(|why| why.to_string())?;
    let code = caller
        .section_by_name(".text")
        .ok_or_else(|| err("original bufferless caller absent"))?;
    if code.align() != 16 || code.address() != 0 || code.size() != c.emission().bytes.len() as u64 {
        return Err(err("original bufferless caller geometry differs"));
    }
    layout.body("rable_main", code.size(), code.align())?;
    layout.support(io)?;
    let names = mode
        .names()
        .into_iter()
        .chain(["_start", "rable_main"])
        .map(str::to_owned)
        .collect::<BTreeSet<_>>();
    if layout.bodies.keys().cloned().collect::<BTreeSet<_>>() != names {
        return Err(err(
            "original bufferless complete callable inventory differs",
        ));
    }
    layout.check(&file, text, image)?;
    for (name, expected) in &original {
        let (address, size) = layout.bodies[*name];
        if mapped(image, &loads, address, size, 5)? != *expected {
            return Err(err("original IO relocation-free callable bytes differ"));
        }
    }
    let (functions, relative, absolute, signed, state, unwind_refs) = mode.expected();
    if original.len() != functions {
        return Err(err("bufferless exact callable count differs"));
    }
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

// Separate private type: no buffer field, producer cannot compile one;
// no old stateful consumer, returned artifact, native-ready or relink.
pub(super) struct HeldPureIo<'p> {
    proof: &'p VerifiedByteBuffer,
    candidate: Candidate<'p>,
    io: Vec<u8>,
    io_seal: Vec<u8>,
    held: Retained,
    image_seal: Vec<u8>,
}
impl<'p> HeldPureIo<'p> {
    pub(super) fn stage(prepared: &Prepared<'p>) -> R<Self> {
        let proof = prepared.proof;
        prepared.check(proof)?;
        if Mode::select(&prepared.plan.payload().needs)? != Mode::PureIo {
            return Err(err("bufferless mode not selected before producer"));
        }
        let candidate = Candidate::build(proof)?;
        if candidate.needs() != &prepared.plan.payload().needs
            || Mode::select(candidate.needs())? != Mode::PureIo
        {
            return Err(err("bufferless candidate mode differs"));
        }
        let io = crate::io_link::compile_runtime()?;
        // Reject original object inventory before linker.
        original_io(&io)?;
        let held = Retained::link(&candidate, None, Some(&io))?;
        let result = Self {
            proof,
            candidate,
            io_seal: io.clone(),
            io,
            image_seal: held.bytes.clone(),
            held,
        };
        result.check(prepared)?;
        Ok(result)
    }
    fn check(&self, prepared: &Prepared<'_>) -> R<Facts> {
        if !std::ptr::eq(self.proof, prepared.proof)
            || self.io != self.io_seal
            || self.held.bytes != self.image_seal
            || Mode::select(&prepared.plan.payload().needs)? != Mode::PureIo
        {
            return Err(err(
                "bufferless detached proof/runtime or held image seal differs",
            ));
        }
        prepared.check(self.proof)?;
        self.candidate.check(self.proof)?;
        self.held.check()?;
        let facts = bind(&self.candidate, &self.io, &self.held.bytes)?;
        self.held.check()?;
        Ok(facts)
    }
    #[cfg(any(test, feature = "own-o0-original-byte-replay"))]
    pub(super) fn capture(self, prepared: Prepared<'p>) -> R<super::sealed_replay::Artifact<'p>> {
        let facts = self.check(&prepared)?;
        let actual = observe_held(
            &prepared,
            &self.candidate,
            &self.held,
            #[cfg(test)]
            &mut Negatives::default(),
        )?;
        if self.check(&prepared)? != facts {
            return Err(err("bufferless same held runtime changed"));
        }
        super::sealed_replay::capture(
            prepared,
            super::sealed_replay::Parts {
                candidate: self.candidate,
                mode: Mode::PureIo,
                buffer: None,
                buffer_seal: None,
                io: Some(self.io),
                io_seal: Some(self.io_seal),
                image_seal: self.image_seal,
                held: self.held,
            },
            facts,
            actual,
        )
    }

    pub(super) fn run(
        self,
        prepared: Prepared<'p>,
        #[cfg(test)] negatives: &mut Negatives,
    ) -> R<(Report<'p>, Facts)> {
        let facts = self.check(&prepared)?;
        let summary = observe_held(
            &prepared,
            &self.candidate,
            &self.held,
            #[cfg(test)]
            negatives,
        )?;
        if self.check(&prepared)? != facts {
            return Err(err("bufferless same held runtime changed"));
        }
        Ok((finish_report(prepared, self.held, summary)?, facts))
    }
}

#[test]
fn original_byte_bufferless_io_same_held_original_policy_model_no_launch() {
    let source = include_str!("../../../rable-mir/tests/fixtures/stdio/echo-byte.rb");
    let proof = source_proof(source);
    let prepared = Prepared::new(&proof).unwrap();
    let mut bound = HeldPureIo::stage(&prepared).unwrap();
    assert!(
        HeldBinding::stage(&prepared)
            .err()
            .unwrap()
            .contains("separate IO-only")
    );
    let facts = bound.check(&prepared).unwrap();
    let file = Elf::parse(bound.held.bytes.as_slice()).unwrap();
    let check = |bytes: &[u8]| bind(&bound.candidate, &bound.io, bytes);
    let mut mutations = 0;
    for name in ["rable_io_read_byte", "rable_io_write_byte"] {
        let base = symbol_offset(&file, name);
        let (_, size) = facts.layout.bodies[name];
        for at in base..base + size as usize {
            let mut changed = bound.held.bytes.clone();
            changed[at] ^= 1;
            assert!(check(&changed).is_err());
            mutations += 1;
        }
    }
    assert_eq!(mutations, 111);
    for name in ["rable_main", "_start"] {
        let mut changed = bound.held.bytes.clone();
        changed[symbol_offset(&file, name)] ^= 1;
        assert!(check(&changed).is_err());
    }
    for section in &facts.sections {
        assert!(
            check(&detached_section(&bound.held.bytes, &section.name))
                .unwrap_err()
                .contains("section file-range/loader identity")
        );
    }
    let text = facts.sections.iter().find(|s| s.name == ".text").unwrap();
    let (lo, _) = facts.layout.gaps[0];
    let mut changed = bound.held.bytes.clone();
    changed[(text.offset + lo - text.address) as usize] = 0xcc;
    assert!(check(&changed).unwrap_err().contains("alignment NOP"));
    let mut changed = bound.held.bytes.clone();
    let ph = scalar(&changed, 32, 8).unwrap() as usize;
    let count = scalar(&changed, 56, 2).unwrap() as usize;
    let load = (0..count)
        .map(|i| ph + 56 * i)
        .find(|&at| {
            scalar(&changed, at as u64, 4).unwrap() == 1
                && scalar(&changed, at as u64 + 4, 4).unwrap() == 4
        })
        .unwrap();
    changed[load + 4] = 6;
    assert!(check(&changed).is_err());
    let sym = file
        .symbols()
        .find(|s| s.name() == Ok("rable_io_write_byte"))
        .unwrap();
    let other = file
        .symbols()
        .find(|s| s.name() == Ok("rable_io_read_byte"))
        .unwrap();
    let symtab = file
        .section_by_name(".symtab")
        .unwrap()
        .file_range()
        .unwrap()
        .0 as usize;
    let mut changed = bound.held.bytes.clone();
    let at = symtab + sym.index().0 * 24 + 8;
    changed[at..at + 8].copy_from_slice(&other.address().to_le_bytes());
    assert!(check(&changed).is_err());
    let wrong = crate::buffer_link::compile_buffer_runtime(false, false).unwrap();
    assert!(bind(&bound.candidate, &wrong, &bound.held.bytes).is_err());
    let raw = Elf::parse(bound.io.as_slice()).unwrap();
    let at = symbol_offset(&raw, "rable_io_read_byte");
    let mut changed = bound.io.clone();
    changed[at] ^= 1;
    assert!(bind(&bound.candidate, &changed, &bound.held.bytes).is_err());
    let detached = source_proof(source);
    assert!(bound.check(&Prepared::new(&detached).unwrap()).is_err());
    let old = bound.io[at];
    // Even matching original/linked body substitutions cannot bypass the
    // held compiler object provenance and actual read-only inode.
    let link_at = symbol_offset(&file, "rable_io_read_byte");
    bound.io[at] ^= 1;
    bound.held.bytes[link_at] ^= 1;
    assert!(bound.check(&prepared).unwrap_err().contains("seal differs"));
    bound.io[at] = old;
    bound.held.bytes[link_at] ^= 1;
    bound.held.bytes[0] ^= 1;
    bound.image_seal[0] ^= 1;
    assert!(bound.check(&prepared).is_err());
    bound.held.bytes[0] ^= 1;
    bound.image_seal[0] ^= 1;
    let owner = source_proof(&Case::IoWithEmptyOwner.source());
    assert!(HeldPureIo::stage(&Prepared::new(&owner).unwrap()).is_err());

    let mut negatives = Negatives::default();
    let (report, actual) = bound.run(prepared, &mut negatives).unwrap();
    assert_eq!(facts, actual);
    assert_eq!(
        (
            report.actual.complete,
            report.actual.missing,
            report.actual.policies
        ),
        (514, 257, 516)
    );
    assert_eq!(report.actual.runtime_calls, 1282);
    assert_eq!(report.actual.releases, 0);
    report.check_source(&proof).unwrap();
    assert!(report.check_source(&detached).is_err());
    println!(
        "original bufferless IO: 2 functions, 111 body-byte mutations rejected, 0 state/text relocations, 514 complete +257 missing, 516 policies, 1282 original IO calls, {} semantic alignment gaps",
        facts.layout.gaps.len()
    );
}
