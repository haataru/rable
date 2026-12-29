//! Own O0 resource ET_REL adapter. The actual immutable source-bound frame
//! emission, not a supplied text blob or guessed import list, owns every
//! local function and fixed runtime E8 relocation. No linker/process/public
//! route. The existing independent resource graph observer still must replay
//! all histories on the separately retained linked image before admission.
use super::reloc_object::{
    CallSite, Definition, Flavor, Import, RelocObject, RelocText, RuntimeImport, Signature, Word,
};
use super::resource_abi::{Phase, ResourceAbi, ResourceFrame, SiteKind};
use super::resource_emit::{ResourceEmission, Target, emit_resource};
use rable_logic::{ClosedResourcePrimitive as P, PreparedBoundedResourceGraph};
use rable_mir::{resource_execution as ex, resource_program as rp};
use rable_semantics::{ResourceGraphFrame, ResourceGraphSite};
use std::collections::{BTreeMap, BTreeSet};

fn small(n: usize) -> Result<u16, String> {
    u16::try_from(n).map_err(|_| "own resource role ID bound".into())
}
fn scalar(ty: rp::ScalarType) -> Word {
    match ty {
        rp::ScalarType::U8 => Word::U8,
        rp::ScalarType::U64 => Word::U64,
        rp::ScalarType::Bool => Word::Bool,
    }
}
fn signature(frame: &ResourceFrame<'_>) -> Signature {
    Signature {
        params: frame
            .formals()
            .iter()
            .map(|f| match f.source {
                ex::Parameter::Scalar { ty, .. } => scalar(ty),
                ex::Parameter::Take(_) => Word::TakeOwner,
                ex::Parameter::Share(_) => Word::SharedLoan,
                ex::Parameter::Mut(_) => Word::ExclusiveLoan,
            })
            .collect(),
        result: match frame.source().result {
            rp::ResultMode::Unit => Word::UnitResult,
            rp::ResultMode::Owner => Word::OwnedResult,
            rp::ResultMode::Scalar(ty) => scalar(ty),
        },
    }
}
fn runtime(p: P) -> RuntimeImport {
    match p {
        P::NewEmpty => RuntimeImport::New,
        P::Capacity => RuntimeImport::Cap,
        P::Grow => RuntimeImport::Grow,
        P::Push => RuntimeImport::Push,
        P::Read => RuntimeImport::Read,
        P::Len => RuntimeImport::Len,
        P::Release => RuntimeImport::Release,
    }
}
fn param_id(p: ex::Parameter) -> usize {
    match p {
        ex::Parameter::Scalar { slot, .. } => slot.index(),
        ex::Parameter::Take(slot) => slot.index(),
        ex::Parameter::Share(slot) => slot.index(),
        ex::Parameter::Mut(slot) => slot.index(),
    }
}
fn symbol(entry: usize, id: usize) -> String {
    if id == entry {
        "rable_main".into()
    } else {
        format!("rable_resource_fn_{id}")
    }
}
#[derive(Debug, Eq, PartialEq)]
struct View {
    entry: usize,
    text: Vec<u8>,
    definitions: Vec<Definition>,
    imports: Vec<Import>,
    calls: Vec<CallSite>,
    frames: Vec<ResourceGraphFrame>,
    names: BTreeMap<usize, String>,
    runtime_names: BTreeSet<&'static str>,
}
impl View {
    fn reloc(&self) -> RelocText<'_> {
        RelocText {
            text: &self.text,
            definitions: &self.definitions,
            imports: &self.imports,
            calls: &self.calls,
            flavor: Flavor::ResourceGraph {
                entry_id: self.entry,
            },
        }
    }
}
fn project(emission: &ResourceEmission<'_, '_, '_>) -> Result<View, String> {
    let graph = emission.graph();
    let abi = ResourceAbi::new(graph)?;
    let entry = graph.entry();
    let expected = std::iter::once(entry)
        .chain(
            graph
                .reachable_functions()
                .iter()
                .copied()
                .filter(|&id| id != entry),
        )
        .collect::<Vec<_>>();
    if !std::ptr::eq(abi.graph(), graph)
        || emission.entry() != entry
        || emission
            .functions()
            .iter()
            .map(|f| f.id)
            .collect::<Vec<_>>()
            != expected
    {
        return Err("own resource emission graph/definition identities differ".into());
    }
    let mut view = View {
        entry,
        text: vec![],
        definitions: vec![],
        imports: vec![],
        calls: vec![],
        frames: vec![],
        names: BTreeMap::new(),
        runtime_names: BTreeSet::new(),
    };
    let mut accounted = BTreeSet::new();
    let mut imports = BTreeMap::new();
    for f in emission.functions() {
        let source = abi
            .frame(f.id)
            .ok_or("own resource original frame absent")?;
        if f.layout != source.layout()
            || f.role_offset != source.role_offset()
            || f.entry_block != source.source().entry
            || f.blocks.iter().map(|b| b.id).collect::<Vec<_>>() != source.schedule()
            || f.blocks.first().is_none_or(|b| b.start != f.prologue_end)
        {
            return Err("own resource actual frame/block catalog differs".into());
        }
        let mut cursor = f.prologue_end;
        for b in &f.blocks {
            let original = source
                .source()
                .blocks
                .get(b.id)
                .ok_or("own resource source block absent")?;
            if b.start != cursor || b.instructions.len() != original.instructions.len() {
                return Err("own resource block/source extent differs".into());
            }
            for (i, range) in b.instructions.iter().enumerate() {
                if range.ordinal != i
                    || range.start != cursor
                    || range.end <= range.start
                    || range.end > b.exit_start
                {
                    return Err("own resource instruction extent differs".into());
                }
                cursor = range.end;
            }
            if cursor != b.exit_start || b.end <= b.exit_start || b.end > f.bytes().len() {
                return Err("own resource exit extent differs".into());
            }
            cursor = b.end;
        }
        if cursor != f.bytes().len() {
            return Err("own resource extra unowned function bytes".into());
        }
        let start = view.text.len();
        view.text.extend_from_slice(f.bytes());
        let end = view.text.len();
        view.definitions.push(Definition {
            id: f.id,
            start,
            end,
            signature: signature(source),
            export: f.id == entry,
        });
        view.names.insert(f.id, symbol(entry, f.id));
        let mut calls = Vec::new();
        let mut last = 0;
        for reloc in f.relocations() {
            let known = abi
                .sites()
                .get(reloc.site)
                .ok_or("own resource unknown actual relocation site")?;
            let range = f
                .blocks
                .iter()
                .find(|b| b.id == reloc.block)
                .and_then(|b| b.instructions.get(reloc.instruction))
                .ok_or("own resource relocation not in original instruction")?;
            if !accounted.insert(reloc.site)
                || reloc.caller != f.id
                || known.function != f.id
                || known.block != reloc.block
                || known.instruction != reloc.instruction
                || !range.sites.contains(&reloc.site)
                || reloc.opcode_offset < last
                || reloc.opcode_offset < range.start
                || reloc.opcode_offset.checked_add(5) != Some(reloc.return_offset)
                || reloc.return_offset > range.end
                || f.bytes().get(reloc.opcode_offset..reloc.return_offset)
                    != Some(&[0xe8, 0, 0, 0, 0])
            {
                return Err("own resource actual call site/placeholder differs".into());
            }
            last = reloc.return_offset;
            let (callee, signature, owner, arguments, owner_result) = match &known.kind {
                SiteKind::Primitive(p) => {
                    if reloc.phase != p.phase
                        || reloc.target != Target::Primitive(p.abi)
                        || !abi.primitives().contains(&p.abi.semantic())
                    {
                        return Err("own resource primitive/phase binding differs".into());
                    }
                    let r = runtime(p.abi.semantic());
                    let sig = r.signature();
                    if p.abi.signature() != (r.name(), sig.params.len()) {
                        return Err("own resource exact primitive ABI differs".into());
                    }
                    imports.insert(
                        r.graph_id(),
                        Import {
                            id: r.graph_id(),
                            signature: sig.clone(),
                        },
                    );
                    view.runtime_names.insert(r.name());
                    (r.graph_id(), sig, Some(small(p.owner)?), vec![], None)
                }
                SiteKind::User(u) => {
                    if reloc.phase != Phase::Always
                        || reloc.target != Target::Function(u.source.callee)
                    {
                        return Err("own resource direct call target/phase differs".into());
                    }
                    let callee = abi
                        .frame(u.source.callee)
                        .ok_or("own resource missing source callee frame")?;
                    let owner_result = match u.source.result {
                        ex::CallResult::Owner { dest, .. } => Some(small(dest.index())?),
                        _ => None,
                    };
                    (
                        u.source.callee,
                        signature(callee),
                        None,
                        u.bindings.iter().map(|b| b.argument).collect(),
                        owner_result,
                    )
                }
            };
            view.calls.push(CallSite {
                caller: f.id,
                block: reloc.block,
                statement: reloc.instruction,
                callee,
                opcode_offset: start + reloc.opcode_offset,
                next_offset: start + reloc.return_offset,
                signature,
            });
            calls.push(ResourceGraphSite {
                offset: u32::try_from(reloc.opcode_offset)
                    .map_err(|_| "own resource call offset bound")?,
                target: known.observer_target(),
                owner,
                block: small(reloc.block)?,
                instruction: small(reloc.instruction)?,
                arguments,
                owner_result,
            });
        }
        let actual_sites = f
            .blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .flat_map(|i| i.sites.iter().copied())
            .collect::<Vec<_>>();
        if actual_sites.len() != f.relocations().len()
            || actual_sites.iter().copied().collect::<BTreeSet<_>>()
                != f.relocations().iter().map(|r| r.site).collect()
        {
            return Err("own resource instruction site catalog differs".into());
        }
        view.frames.push(ResourceGraphFrame {
            function: small(f.id)?,
            frame_size: source.layout().frame_bytes(),
            slot_offset: source.role_offset(),
            slot_words: small(source.roles().len())?,
            roles: source.roles().iter().map(|r| r.observer_role()).collect(),
            calls,
            parameter_slots: source
                .formals()
                .iter()
                .map(|p| small(param_id(p.source)))
                .collect::<Result<Vec<_>, _>>()?,
            result: source.result(),
            return_owner: source.return_owner(),
            return_origin: source.return_origin(),
        });
    }
    if accounted != (0..abi.sites().len()).collect() {
        return Err("own resource relocation catalog missing source sites".into());
    }
    view.imports = imports.into_values().collect();
    view.frames.sort_by_key(|frame| frame.function);
    Ok(view)
}

/// Retain the actual immutable emission, relocation and observer sidecar
/// from the original borrowed proof. An object alone is not model admission.
#[derive(Debug)]
pub(crate) struct Candidate<'g, 'p, 'proof> {
    emission: ResourceEmission<'g, 'p, 'proof>,
    view: View,
    object: RelocObject,
}
impl<'g, 'p, 'proof> Candidate<'g, 'p, 'proof> {
    pub(crate) fn build(
        graph: &'g PreparedBoundedResourceGraph<'p, 'proof>,
    ) -> Result<Self, String> {
        let emission = emit_resource(graph)?;
        let view = project(&emission)?;
        let object = RelocObject::new(view.reloc())?;
        let c = Self {
            emission,
            view,
            object,
        };
        c.check(graph)?;
        Ok(c)
    }
    pub(crate) fn check(&self, graph: &PreparedBoundedResourceGraph<'_, '_>) -> Result<(), String> {
        if !std::ptr::eq(self.emission.graph(), graph) {
            return Err("own resource original borrowed graph differs".into());
        }
        let fresh = emit_resource(self.emission.graph())?;
        if fresh.functions() != self.emission.functions()
            || project(&fresh)? != self.view
            || project(&self.emission)? != self.view
        {
            return Err("own resource exact retained emission or observer roles differ".into());
        }
        self.object.check_binding(self.view.reloc())?;
        crate::buffer_link::validate_object(
            self.object.bytes(),
            &self.view.runtime_names,
            &["rable_main"].into(),
        )
    }
    #[cfg(feature = "own-o0-resource-model")]
    pub(crate) fn bind_fixed_runtime_image(
        &self,
        runtime: &[u8],
        image: &[u8],
    ) -> Result<(usize, usize, usize, usize, u64, usize), String> {
        use super::fixed_runtime_image::{bind_startup, loads, mapped};
        use object_reader::{Object, ObjectSection, ObjectSymbol, read::elf::ElfFile64};
        self.validate_fixed_runtime(runtime)?;
        self.bind_linked_image(image)?;
        bind_startup(image)?;
        let file =
            ElfFile64::<object_reader::Endianness>::parse(image).map_err(|why| why.to_string())?;
        let mappings = loads(image)?;
        // Every source caller body must also be exactly the loader-visible RX
        // range, not just a section-header view of the same symbol.
        for name in self.view.names.values() {
            let symbol = file
                .symbols()
                .find(|s| s.name() == Ok(name.as_str()))
                .ok_or("own resource caller symbol absent")?;
            let section = file
                .section_by_index(symbol.section_index().ok_or("source section absent")?)
                .map_err(|why| why.to_string())?;
            let data = section
                .data_range(symbol.address(), symbol.size())
                .map_err(|why| why.to_string())?
                .ok_or("own resource caller bytes absent")?;
            if data != mapped(image, &mappings, symbol.address(), symbol.size(), 5)? {
                return Err("own resource caller loader bytes differ".into());
            }
        }
        let r = super::typed_vector_runtime_binding::bind_fixed_runtime(runtime, image)?;
        Ok((
            r.functions,
            r.relative,
            r.absolute,
            r.signed_absolute,
            r.state_bytes,
            r.unwind_relocations,
        ))
    }
    pub(crate) fn object(&self) -> &[u8] {
        self.object.bytes()
    }
    pub(crate) fn frames(&self) -> &[ResourceGraphFrame] {
        &self.view.frames
    }
    /// Existing compiler-owned storage runtime must provide exactly its full
    /// old export inventory. This parser check does not authenticate arbitrary
    /// provider code; actual link gate must retain the original output of
    /// compile_buffer_runtime(false,false), not obtain it from a caller.
    pub(crate) fn validate_fixed_runtime(&self, runtime: &[u8]) -> Result<(), String> {
        self.check(self.emission.graph())?;
        let exports = crate::buffer_link::FUNCTIONS.map(|(name, _)| name).into();
        crate::buffer_link::validate_object(runtime, &BTreeSet::new(), &exports)
    }
    /// Read-only binding of the exact later linked image. Only the original
    /// four-byte relocation fields may differ, each actual E8 must reach its
    /// exact local source helper or fixed trusted runtime function. Still not
    /// authorization to execute; all resource histories must be observed.
    pub(crate) fn bind_linked_image(&self, image: &[u8]) -> Result<(), String> {
        self.check(self.emission.graph())?;
        use object_reader::{
            Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionKind, SymbolKind,
            read::elf::ElfFile64,
        };
        let file =
            ElfFile64::<object_reader::Endianness>::parse(image).map_err(|why| why.to_string())?;
        if file.kind() != ObjectKind::Executable
            || file.architecture() != Architecture::X86_64
            || !file.is_little_endian()
            || file.dynamic_symbols().next().is_some()
        {
            return Err("own resource linked static ELF identity differs".into());
        }
        let mut targets = BTreeMap::new();
        let mut sizes = BTreeMap::new();
        let mut bodies = BTreeMap::new();
        for (id, name) in &self.view.names {
            let mut found = file.symbols().filter(|s| s.name() == Ok(name.as_str()));
            let s = found
                .next()
                .ok_or("own resource linked source symbol absent")?;
            if found.next().is_some()
                || !s.is_definition()
                || s.kind() != SymbolKind::Text
                || s.is_global() != (*id == self.view.entry)
            {
                return Err("own resource linked source symbol binding differs".into());
            }
            let section = file
                .section_by_index(
                    s.section_index()
                        .ok_or("own resource linked source section absent")?,
                )
                .map_err(|why| why.to_string())?;
            if section.kind() != SectionKind::Text {
                return Err("own resource linked source symbol outside text".into());
            }
            let body = section
                .data_range(s.address(), s.size())
                .map_err(|why| why.to_string())?
                .ok_or("own resource linked symbol bytes absent")?;
            targets.insert(*id, s.address());
            sizes.insert(*id, s.size());
            bodies.insert(*id, body);
        }
        for s in file.symbols() {
            if let Ok(name) = s.name()
                && name.starts_with("rable_resource_fn_")
                && !self.view.names.values().any(|known| known == name)
            {
                return Err("own resource unexpected linked helper symbol".into());
            }
        }
        for r in RuntimeImport::ALL {
            if self.view.runtime_names.contains(r.name()) {
                let mut found = file.symbols().filter(|s| s.name() == Ok(r.name()));
                let s = found
                    .next()
                    .ok_or("own resource linked runtime symbol absent")?;
                if found.next().is_some()
                    || !s.is_definition()
                    || !s.is_global()
                    || s.kind() != SymbolKind::Text
                    || s.size() == 0
                    || file
                        .section_by_index(
                            s.section_index()
                                .ok_or("own runtime linked section absent")?,
                        )
                        .map_err(|why| why.to_string())?
                        .kind()
                        != SectionKind::Text
                {
                    return Err("own resource linked runtime symbol binding differs".into());
                }
                targets.insert(r.graph_id(), s.address());
            }
        }
        for definition in &self.view.definitions {
            let actual = bodies
                .get(&definition.id)
                .ok_or("own resource linked body absent")?;
            if sizes.get(&definition.id) != Some(&((definition.end - definition.start) as u64)) {
                return Err("own resource linked function size differs".into());
            }
            let mut expected = self.view.text[definition.start..definition.end].to_vec();
            for call in self.view.calls.iter().filter(|c| c.caller == definition.id) {
                let a = call.opcode_offset - definition.start;
                let b = call.next_offset - definition.start;
                if actual.get(a) != Some(&0xe8) {
                    return Err("own resource linked call opcode differs".into());
                }
                let disp = i32::from_le_bytes(
                    actual
                        .get(a + 1..b)
                        .ok_or("own resource linked call field absent")?
                        .try_into()
                        .map_err(|_| "own resource linked call field size")?,
                );
                let next = targets[&definition.id]
                    .checked_add(b as u64)
                    .ok_or("own resource linked return PC overflow")?;
                if next.checked_add_signed(i64::from(disp)) != targets.get(&call.callee).copied() {
                    return Err("own resource linked call target differs".into());
                }
                expected[a + 1..b].copy_from_slice(&disp.to_le_bytes());
            }
            if expected != *actual {
                return Err("own resource linked function bytes outside relocations differ".into());
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::{
        VerifiedResourceProgram, prepare_bounded_resource_graph, prepare_closed_resource_plan,
        verify_resource_program,
    };
    fn proof(src: &str) -> VerifiedResourceProgram {
        verify_resource_program(&rp::lower_source(&rable_syntax::parse(src).unwrap()).unwrap())
            .unwrap()
    }
    #[test]
    fn actual_resource_emission_retains_all_original_functions_and_exact_roles() {
        let p = proof(include_str!(
            "../../../../tests/spec/resource-record-builder/future-main.rb.txt"
        ));
        let prepared = prepare_closed_resource_plan(p.execution_plan().unwrap()).unwrap();
        let graph = prepare_bounded_resource_graph(&prepared).unwrap();
        let c = Candidate::build(&graph).unwrap();
        let same = Candidate::build(&graph).unwrap();
        assert_eq!(c.object(), same.object());
        assert_eq!(c.frames(), same.frames());
        assert_eq!(c.frames().len(), graph.reachable_functions().len());
        assert!(c.view.calls.iter().any(|r| r.callee < 64));
        assert!(c.view.calls.iter().any(|r| r.callee >= 64));
        assert!(c.view.runtime_names.contains("rable_buffer_grow"));
        assert!(c.view.runtime_names.contains("rable_buffer_cap"));
        assert!(c.validate_fixed_runtime(c.object()).is_err());
        assert!(c.bind_linked_image(c.object()).is_err());
        let duplicate = prepare_bounded_resource_graph(&prepared).unwrap();
        assert!(c.check(&duplicate).is_err());
        let mut wrong = c.view.calls.clone();
        wrong[0].callee = 99;
        assert!(
            c.object
                .check_binding(RelocText {
                    calls: &wrong,
                    ..c.view.reloc()
                })
                .is_err()
        );
        let mut wrong = c.view.calls.clone();
        wrong[0].opcode_offset += 1;
        assert!(
            c.object
                .check_binding(RelocText {
                    calls: &wrong,
                    ..c.view.reloc()
                })
                .is_err()
        );
    }
    #[test]
    fn actual_resource_literal_zero_reserve_uses_no_grow_import() {
        let p = proof(
            "#[verified] fn main()->u8 effects [Alloc] ensures{result==42}{let mut v:Vec<u8>=vec_empty::<u8>();let ok:bool=vec_try_reserve(&mut v,0);if ok {} else {vec_drop(v);return 42;} vec_drop(v);return 42;}",
        );
        let prepared = prepare_closed_resource_plan(p.execution_plan().unwrap()).unwrap();
        let graph = prepare_bounded_resource_graph(&prepared).unwrap();
        let c = Candidate::build(&graph).unwrap();
        assert!(c.view.runtime_names.contains("rable_buffer_cap"));
        assert!(!c.view.runtime_names.contains("rable_buffer_grow"));
    }
}
