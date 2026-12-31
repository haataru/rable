//! Original one-frame Vector, own caller and original compiler-owned ByteVec
//! runtime, linked once and observed only on the same held read-only image.
//! No public object/image/path, host child execution or publication authority.
use super::{SingleVectorCaller, emit, err};
use crate::o0::{
    fixed_runtime_image::{Load, elf_flags, loads, mapped},
    reloc_object::{
        CallSite, Definition, Flavor, Import, RelocObject, RelocText, RuntimeImport, Signature,
        Word,
    },
    typed_vector_retained::Retained,
    typed_vector_runtime_binding::{RuntimeCorrespondence, bind_fixed_runtime, bind_startup},
};
use object_reader::{
    Object, ObjectSection, ObjectSymbol, SectionKind, SymbolKind, read::elf::ElfFile64,
};
use rable_logic::{PreparedTypedMachineLayout, VerifiedSequenceModule};
use rable_semantics::{
    ResourceFixtureAllocation as A, ResourceFixturePrimitive as P, TypedGraphFixtureFrame,
    TypedGraphFixtureObservation,
};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;
type Elf<'a> = ElfFile64<'a, object_reader::Endianness>;

#[cfg(feature = "own-o0-typed-sequence-profile-model")]
mod artifact;
#[cfg(feature = "own-o0-single-ordinary-held-preflight")]
pub mod held_preflight;

fn primitive(p: P) -> RuntimeImport {
    match p {
        P::New => RuntimeImport::New,
        P::Cap => RuntimeImport::Cap,
        P::Grow => RuntimeImport::Grow,
        P::Push => RuntimeImport::Push,
        P::Len => RuntimeImport::Len,
        P::Read => RuntimeImport::Read,
        P::Release => RuntimeImport::Release,
    }
}

struct Catalog {
    definitions: Vec<Definition>,
    imports: Vec<Import>,
    calls: Vec<CallSite>,
}
impl Catalog {
    fn new(caller: &SingleVectorCaller<'_, '_>) -> Result<Self> {
        caller.check_capture(caller.text(), caller.descriptor())?;
        let mut imports = BTreeMap::new();
        let mut calls = Vec::new();
        for c in &caller.descriptor().calls {
            let runtime = primitive(c.operation);
            let id = runtime.graph_id();
            imports.insert(id, runtime.signature());
            let start = c.offset as usize;
            calls.push(CallSite {
                caller: 0,
                block: c.block as usize,
                statement: c.instruction as usize,
                callee: id,
                opcode_offset: start,
                next_offset: start + 5,
                signature: runtime.signature(),
            });
        }
        let required = crate::typed_graph_common::required_primitives(caller.plan)?;
        if required.into_iter().map(primitive).collect::<BTreeSet<_>>()
            != caller
                .descriptor()
                .calls
                .iter()
                .map(|c| primitive(c.operation))
                .collect::<BTreeSet<_>>()
        {
            return Err(err("source primitive catalog changed"));
        }
        Ok(Self {
            definitions: vec![Definition {
                id: 0,
                start: 0,
                end: caller.text().len(),
                signature: Signature {
                    params: vec![],
                    result: Word::U8,
                },
                export: true,
            }],
            imports: imports
                .into_iter()
                .map(|(id, signature)| Import { id, signature })
                .collect(),
            calls,
        })
    }

    fn view<'a>(&'a self, text: &'a [u8]) -> RelocText<'a> {
        RelocText {
            text,
            definitions: &self.definitions,
            imports: &self.imports,
            calls: &self.calls,
            flavor: Flavor::TypedVectorGraph { entry_id: 0 },
        }
    }
}

// Independently bind the section parser to the identical physical bytes the
// loader maps (even a detached byte-identical duplicate is insufficient).
pub(super) fn physical_sections(file: &Elf<'_>, image: &[u8], segments: &[Load]) -> Result<()> {
    for (name, flags, sh_flags) in [(".text", 5, 6), (".data", 6, 3), (".eh_frame", 4, 2)] {
        let section = file
            .section_by_name(name)
            .ok_or_else(|| err("missing allocated section"))?;
        let address = section.address();
        let size = section.size();
        let end = address
            .checked_add(size)
            .ok_or_else(|| err("section extent overflow"))?;
        let mut candidates = segments
            .iter()
            .filter(|l| address >= l.address && end <= l.end);
        let load = candidates.next().ok_or_else(|| err("section unmapped"))?;
        let offset = load
            .offset
            .checked_add(address - load.address)
            .ok_or_else(|| err("section offset overflow"))?;
        if candidates.next().is_some()
            || !elf_flags(section.flags(), sh_flags)
            || section.file_range() != Some((offset, size))
            || mapped(image, segments, address, size, flags)?
                != section.data().map_err(|why| why.to_string())?
        {
            return Err(err("physical section/load correspondence differs"));
        }
    }
    Ok(())
}

pub(super) fn text<'a>(file: &Elf<'a>, name: &str) -> Result<(u64, &'a [u8])> {
    let mut found = file.symbols().filter(|s| s.name() == Ok(name));
    let s = found.next().ok_or_else(|| err("linked function missing"))?;
    if found.next().is_some()
        || !s.is_definition()
        || !s.is_global()
        || s.is_weak()
        || s.size() == 0
        || s.kind() != SymbolKind::Text
    {
        return Err(err("linked function symbol identity differs"));
    }
    let section = file
        .section_by_index(
            s.section_index()
                .ok_or_else(|| err("linked text section missing"))?,
        )
        .map_err(|why| why.to_string())?;
    if section.name() != Ok(".text") || section.kind() != SectionKind::Text {
        return Err(err("linked function outside exact text section"));
    }
    let body = section
        .data_range(s.address(), s.size())
        .map_err(|why| why.to_string())?
        .ok_or_else(|| err("linked body absent"))?;
    Ok((s.address(), body))
}

fn bind(
    caller: &SingleVectorCaller<'_, '_>,
    runtime: &[u8],
    image: &[u8],
) -> Result<RuntimeCorrespondence> {
    caller.check_capture(caller.text(), caller.descriptor())?;
    let file = Elf::parse(image).map_err(|why| why.to_string())?;
    let segments = loads(image)?;
    physical_sections(&file, image, &segments)?;
    let names = crate::buffer_link::FUNCTIONS.map(|(name, _)| name);
    let expected_names = names
        .into_iter()
        .chain(["rable_main", "_start"])
        .collect::<BTreeSet<_>>();
    let actual_names = file
        .symbols()
        .filter(|s| s.is_definition() && s.kind() == SymbolKind::Text)
        .map(|s| s.name().map_err(|why| why.to_string()))
        .collect::<Result<Vec<_>>>()?;
    if actual_names.len() != expected_names.len()
        || actual_names.into_iter().collect::<BTreeSet<_>>() != expected_names
    {
        return Err(err("one-frame linked function inventory differs"));
    }
    bind_startup(image)?;
    let runtime_facts = bind_fixed_runtime(runtime, image)?;
    let (main, body) = text(&file, "rable_main")?;
    let mut expected = caller.text().to_vec();
    if body.len() != expected.len() {
        return Err(err("linked caller extent differs"));
    }
    for c in &caller.descriptor().calls {
        let runtime = primitive(c.operation);
        let (target, _) = text(&file, runtime.name())?;
        let a = c.offset as usize;
        let next = main
            .checked_add((a + 5) as u64)
            .ok_or_else(|| err("call address overflow"))?;
        let disp = i32::try_from(i128::from(target) - i128::from(next))
            .map_err(|_| err("linked source call displacement overflow"))?;
        expected[a + 1..a + 5].copy_from_slice(&disp.to_le_bytes());
    }
    if expected != body || mapped(image, &segments, main, body.len() as u64, 5)? != body {
        return Err(err(
            "exact linked source caller bytes or call destinations differ",
        ));
    }
    Ok(runtime_facts)
}

/// No external image, bytes, descriptors, schedules or output paths enter the
/// construction; the borrow identity of the original proof is checked by emit.
pub(crate) struct Linked<'a, 'g> {
    caller: SingleVectorCaller<'a, 'g>,
    object: RelocObject,
    catalog: Catalog,
    runtime: Vec<u8>,
    held: Retained,
    facts: RuntimeCorrespondence,
}
impl<'a, 'g> Linked<'a, 'g> {
    pub(crate) fn new(
        proof: &'a VerifiedSequenceModule,
        plan: &'a PreparedTypedMachineLayout<'g>,
    ) -> Result<Self> {
        let caller = emit(proof, plan)?;
        let catalog = Catalog::new(&caller)?;
        let object = RelocObject::new(catalog.view(caller.text()))?;
        let runtime = crate::buffer_link::compile_buffer_runtime(false, false)?;
        let exports = crate::buffer_link::FUNCTIONS.map(|(name, _)| name).into();
        crate::buffer_link::validate_object(&runtime, &BTreeSet::new(), &exports)?;
        let held = Retained::link(object.bytes(), &runtime)?;
        let facts = bind(&caller, &runtime, &held.bytes)?;
        let this = Self {
            caller,
            object,
            catalog,
            runtime,
            held,
            facts,
        };
        this.check()?;
        Ok(this)
    }

    pub(crate) fn descriptor(&self) -> &TypedGraphFixtureFrame {
        self.caller.descriptor()
    }
    pub(crate) fn check(&self) -> Result<()> {
        self.held.check()?;
        self.object
            .check_binding(self.catalog.view(self.caller.text()))?;
        if bind(&self.caller, &self.runtime, &self.held.bytes)? != self.facts {
            return Err(err("retained runtime facts changed"));
        }
        Ok(())
    }
    #[cfg(test)]
    pub(crate) fn runtime_counts(&self) -> (usize, usize, usize, usize, u64, usize) {
        let f = self.facts;
        (
            f.functions,
            f.relative,
            f.absolute,
            f.signed_absolute,
            f.state_bytes,
            f.unwind_relocations,
        )
    }
    pub(crate) fn observe(&self, schedule: &[A]) -> Result<TypedGraphFixtureObservation> {
        if self.caller.plan.capacity_limit() != crate::typed_graph_common::CAP
            || schedule.len() > self.caller.plan.max_growth_responses()
        {
            return Err("typed graph observation outside sealed bound".into());
        }
        crate::typed_graph_common::observe_held(
            &self.held.bytes,
            self.descriptor(),
            schedule,
            || self.check(),
            || self.check(),
        )
    }

    /// Final exact held identity/readback and checked private cleanup.
    /// No bytes, output path or publication capability escapes the report.
    #[cfg(all(test, feature = "own-o0-typed-sequence-profile-model"))]
    pub(crate) fn finish(self) -> Result<()> {
        self.check()?;
        let closed = self.held.readback_and_close()?;
        if closed.bytes != closed.readback {
            return Err(err("closed same-image readback differs"));
        }
        Ok(())
    }

    // Test only: mutations are never written to the held image or linked/run.
    #[cfg(test)]
    pub(crate) fn rejection_controls(&self) {
        let image = &self.held.bytes;
        let file = Elf::parse(image).unwrap();
        let (base, _) = text(&file, "rable_main").unwrap();
        let sec = file.section_by_name(".text").unwrap();
        let (offset, _) = sec.file_range().unwrap();
        let pos = (offset + base - sec.address()) as usize;
        let mut body = image.clone();
        body[pos] ^= 1;
        assert!(
            bind(&self.caller, &self.runtime, &body)
                .unwrap_err()
                .contains("exact linked source caller")
        );
        // Replace the exact stack deallocation immediate in every original
        // return block. The independent resource observer must also reject it
        // even if the caller's separate byte binding is deliberately omitted.
        let mut close = vec![0x48, 0x81, 0xc4];
        close.extend(self.descriptor().frame_size.to_le_bytes());
        close.extend([0x48, 0x89, 0xec, 0x5d, 0xc3]);
        let sites = self
            .caller
            .text()
            .windows(close.len())
            .enumerate()
            .filter_map(|(i, b)| (b == close).then_some(i))
            .collect::<Vec<_>>();
        let source_returns = self
            .caller
            .plan
            .schedule()
            .iter()
            .filter(|&&id| {
                matches!(
                    self.caller.plan.graph().blocks()[id].exit,
                    rable_logic::ByteSequenceExit::Return(_)
                )
            })
            .count();
        assert_eq!(sites.len(), source_returns);
        assert!(source_returns > 0);
        let mut wrong_close = image.clone();
        for site in sites {
            wrong_close[pos + site + 3] ^= 8;
        }
        assert!(
            bind(&self.caller, &self.runtime, &wrong_close)
                .unwrap_err()
                .contains("exact linked source caller")
        );
        let schedule = vec![A::Available; self.caller.plan.max_growth_responses()];
        assert!(
            rable_semantics::model_closed_typed_graph_elf(
                &wrong_close,
                super::super::typed_vector_retained::FUEL,
                self.descriptor(),
                &schedule,
            )
            .unwrap_err()
            .contains("resource frame deallocation mismatch")
        );
        let mut wrong_call = image.clone();
        wrong_call[pos + self.descriptor().calls[0].offset as usize + 1] ^= 1;
        assert!(
            bind(&self.caller, &self.runtime, &wrong_call)
                .unwrap_err()
                .contains("exact linked source caller")
        );
        let (rt, _) = text(&file, "rable_buffer_new").unwrap();
        let mut wrong_runtime = image.clone();
        wrong_runtime[(offset + rt - sec.address()) as usize] ^= 1;
        assert!(
            bind(&self.caller, &self.runtime, &wrong_runtime)
                .unwrap_err()
                .contains("runtime bytes differ")
        );
        let data = file.section_by_name(".data").unwrap();
        let (at, size) = data.file_range().unwrap();
        let mut wrong_state = image.clone();
        wrong_state[at as usize] ^= 1;
        assert!(
            bind(&self.caller, &self.runtime, &wrong_state)
                .unwrap_err()
                .contains("STATE initializer")
        );
        // Keep parser-visible data and mapped data identical, but detach its
        // physical section metadata onto a duplicate outside the original load.
        let mut detached = image.clone();
        let dup = detached.len() as u64;
        detached.extend_from_slice(&image[at as usize..(at + size) as usize]);
        let shoff = u64::from_le_bytes(image[40..48].try_into().unwrap()) as usize;
        let shsize = u16::from_le_bytes(image[58..60].try_into().unwrap()) as usize;
        let field = shoff + data.index().0 * shsize + 24;
        detached[field..field + 8].copy_from_slice(&dup.to_le_bytes());
        assert_eq!(
            Elf::parse(&*detached)
                .unwrap()
                .section_by_name(".data")
                .unwrap()
                .data()
                .unwrap(),
            data.data().unwrap()
        );
        assert!(
            bind(&self.caller, &self.runtime, &detached)
                .unwrap_err()
                .contains("physical section/load")
        );
        self.check().unwrap();
    }
}
