//! Exact own-O0 typed Vec ET_REL packaging. The original verified composed
//! Vector profile supplies packed frame roles, nominal shapes, source sites
//! and typed call lane/ordinal metadata. The unchanged observer descriptor
//! is derived from actual emitted offsets. No link, subprocess, execution,
//! public route, arbitrary import, or new runtime implementation here.
use super::asm::typed_resource::Target;
use super::reloc_object::{
    CallSite, Definition, Flavor, Import, RelocObject, RelocText, RuntimeImport, Signature, Word,
};
use super::typed_resource_abi::{
    Phase, TypedAbi, TypedPrimitive as P, TypedProfile, TypedResourceAbi,
};
use super::typed_vector_emit::{Operand, TypedVectorEmission, When, emit_typed_vector};
use rable_mir::owned_sequence::{self as ir, LocalKind};
use rable_semantics::{
    ComposedTypedAbi, ComposedTypedCallSite, ComposedTypedFixtureFrame, ComposedTypedFixturePlan,
    ComposedTypedMarkerSite, ComposedTypedPhase, ResourceFixturePrimitive, TypedSampleCallSite,
    TypedSampleCopy, TypedSampleOwner,
};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
fn err(reason: &str) -> String {
    format!("private own O0 typed Vector object: {reason}")
}
pub(super) fn small(n: usize) -> R<u16> {
    u16::try_from(n).map_err(|_| err("source ID/extent bound"))
}
pub(super) fn offset(n: usize) -> R<u32> {
    u32::try_from(n).map_err(|_| err("machine offset bound"))
}
pub(super) fn name(entry: usize, id: usize) -> String {
    if entry == id {
        "rable_main".into()
    } else {
        format!("rable_resource_fn_{id}")
    }
}
pub(super) fn runtime(p: P) -> R<(RuntimeImport, ResourceFixturePrimitive)> {
    use ResourceFixturePrimitive as F;
    Ok(match p {
        P::New => (RuntimeImport::New, F::New),
        P::Grow => (RuntimeImport::Grow, F::Grow),
        P::Push => (RuntimeImport::Push, F::Push),
        P::Read => (RuntimeImport::Read, F::Read),
        P::Len => (RuntimeImport::Len, F::Len),
        P::Cap => (RuntimeImport::Cap, F::Cap),
        P::Release => (RuntimeImport::Release, F::Release),
        _ => return Err(err("non-Vector primitive forbidden")),
    })
}
pub(super) fn phase(p: Phase) -> R<ComposedTypedPhase> {
    use ComposedTypedPhase as C;
    Ok(match p {
        Phase::Enter => C::Enter,
        Phase::Local => C::Local,
        Phase::Call => C::Call,
        Phase::Return => C::Return,
        Phase::Resume => C::Resume,
        _ => return Err(err("non-Vector marker phase forbidden")),
    })
}
pub(super) fn signature(abi: &TypedAbi) -> R<Signature> {
    Ok(match abi {
        TypedAbi::EntryU8 => Signature {
            params: vec![],
            result: Word::U8,
        },
        TypedAbi::Owner { owner, take, .. } if owner.flavor == ir::OwnerFlavor::Vector => {
            Signature {
                params: take.iter().map(|_| Word::TakeOwner).collect(),
                result: Word::OwnedResult,
            }
        }
        _ => return Err(err("non-Vector helper signature forbidden")),
    })
}
pub(super) fn observer_abi(abi: &TypedAbi) -> R<ComposedTypedAbi> {
    Ok(match abi {
        TypedAbi::EntryU8 => ComposedTypedAbi::EntryU8,
        TypedAbi::Owner {
            owner,
            take: None,
            returned,
        } if owner.flavor == ir::OwnerFlavor::Vector => ComposedTypedAbi::FreshOwner {
            shape: small(owner.shape)?,
            return_local: small(*returned)?,
        },
        TypedAbi::Owner {
            owner,
            take: Some(param),
            returned,
        } if owner.flavor == ir::OwnerFlavor::Vector => ComposedTypedAbi::TakeReturnOwner {
            shape: small(owner.shape)?,
            param: small(*param)?,
            return_local: small(*returned)?,
        },
        _ => return Err(err("non-Vector observer ABI forbidden")),
    })
}

#[derive(Debug, Eq, PartialEq)]
pub(super) struct View {
    pub(super) entry: usize,
    pub(super) text: Vec<u8>,
    pub(super) definitions: Vec<Definition>,
    pub(super) imports: Vec<Import>,
    pub(super) calls: Vec<CallSite>,
    pub(super) descriptor: ComposedTypedFixturePlan,
    pub(super) names: BTreeMap<usize, String>,
    pub(super) runtime_names: BTreeSet<&'static str>,
}
impl View {
    pub(super) fn reloc(&self) -> RelocText<'_> {
        RelocText {
            text: &self.text,
            definitions: &self.definitions,
            imports: &self.imports,
            calls: &self.calls,
            flavor: Flavor::TypedVectorGraph {
                entry_id: self.entry,
            },
        }
    }
}

fn project(emission: &TypedVectorEmission<'_, '_>) -> R<View> {
    let abi = emission.abi();
    let TypedProfile::Vector(machine) = abi.profile() else {
        return Err(err("selected profile is not Vector"));
    };
    let entry = abi.entry();
    if emission.entry() != entry
        || emission.frames().len() != abi.frames().len()
        || !emission
            .frames()
            .iter()
            .map(|f| f.id())
            .eq(std::iter::once(entry).chain((0..abi.frames().len()).filter(|&id| id != entry)))
    {
        return Err(err("whole original function inventory differs"));
    }
    let shapes = (0..abi.verified_module().module().shapes.len())
        .map(|id| {
            abi.shape(id)
                .map(|s| s.observer().clone())
                .ok_or_else(|| err("original shape absent"))
        })
        .collect::<R<Vec<_>>>()?;
    let mut view = View {
        entry,
        text: vec![],
        definitions: vec![],
        imports: vec![],
        calls: vec![],
        descriptor: ComposedTypedFixturePlan {
            entry: small(entry)?,
            frames: vec![],
            shapes,
            max_growth_responses: small(machine.max_growth_responses())?,
            event_bound: machine.event_bound(),
            max_depth: machine.max_depth(),
            max_activations: machine.max_activations(),
        },
        names: BTreeMap::new(),
        runtime_names: BTreeSet::new(),
    };
    let mut imports = BTreeMap::new();
    for emitted in emission.frames() {
        let id = emitted.id();
        let frame = abi
            .frame(id)
            .ok_or_else(|| err("original typed frame absent"))?;
        if !std::ptr::eq(emitted.frame(), frame) || emitted.layout() != frame.layout() {
            return Err(err("emitted proof-bound frame geometry differs"));
        }
        let start = view.text.len();
        view.text.extend_from_slice(emitted.bytes());
        view.definitions.push(Definition {
            id,
            start,
            end: view.text.len(),
            signature: signature(frame.abi())?,
            export: id == entry,
        });
        view.names.insert(id, name(entry, id));
        let mut owners = Vec::new();
        let mut copies = Vec::new();
        for role in frame.roles() {
            match role.source.kind {
                LocalKind::Owner(owner) if owner.flavor == ir::OwnerFlavor::Vector => {
                    let shape = abi
                        .shape(owner.shape)
                        .ok_or_else(|| err("original owner shape absent"))?;
                    owners.push(TypedSampleOwner {
                        local: small(role.local)?,
                        slot: role.observer_word(),
                        shape: small(owner.shape)?,
                        stride: small(shape.layout().stride() as usize)?,
                    });
                }
                LocalKind::Value(shape) => {
                    copies.push(TypedSampleCopy {
                        local: small(role.local)?,
                        slot: role.observer_word(),
                        shape: small(shape)?,
                        width: small(role.width as usize)?,
                    });
                }
                _ => return Err(err("unexpected non-Vector role")),
            }
        }
        let mut markers = Vec::new();
        for m in emitted.markers() {
            if m.site.function as usize != id || !frame.markers().contains(&m.site) {
                return Err(err("actual marker is not original source phase"));
            }
            markers.push(ComposedTypedMarkerSite {
                start: offset(m.start)?,
                end: offset(m.end)?,
                block: m.site.block,
                op: m.site.op,
                phase: phase(m.site.phase)?,
                value: m.site.value,
            });
        }
        let mut primitives = Vec::new();
        let mut calls = Vec::new();
        let mut accounted = BTreeSet::new();
        let mut previous_end = 0;
        for r in emitted.relocations() {
            let c = r.call;
            let source_op =
                c.op.ok_or_else(|| err("typed runtime/helper call missing original operation ID"))?;
            if c.function != id
                || c.offset < previous_end
                || c.next != c.offset + 5
                || emitted.bytes().get(c.offset..c.next) != Some(&[0xe8, 0, 0, 0, 0])
                || !accounted.insert((c.block, source_op, c.offset))
                || !frame.emission_order().contains(&c.block)
            {
                return Err(err("actual typed source call offset/identity differs"));
            }
            previous_end = c.next;
            let (callee, sig) = match c.target {
                Target::Runtime {
                    primitive,
                    owner,
                    lane,
                    ordinal,
                } => {
                    let (runtime, operation) = runtime(primitive)?;
                    let spec = abi.profile().primitive(primitive)?;
                    let sig = runtime.signature();
                    if spec.signature() != (runtime.name(), sig.params.len())
                        || !matches!(frame.role(owner)?.source.kind, LocalKind::Owner(_))
                        || !matches!(
                            (primitive, r.when, r.operand, lane),
                            (P::New, When::Always, Operand::Zero, None)
                                | (
                                    P::Grow,
                                    When::GrowIfNeeded,
                                    Operand::ReserveBytes(1..=64),
                                    None
                                )
                                | (
                                    P::Cap | P::Len | P::Release,
                                    When::Always,
                                    Operand::None,
                                    None
                                )
                                | (
                                    P::Push,
                                    When::WholeElementFits,
                                    Operand::PayloadLane { .. },
                                    Some(_)
                                )
                                | (P::Read, When::Always, Operand::ReadOffset(0..=63), Some(_))
                        )
                    {
                        return Err(err("exact typed primitive transport/site binding differs"));
                    }
                    if let Operand::PayloadLane {
                        shape,
                        lane: payload,
                    } = r.operand
                        && (lane != Some(payload)
                            || frame.role(owner)?.source.kind.shape() != shape)
                    {
                        return Err(err("original typed payload lane identity differs"));
                    }
                    primitives.push(TypedSampleCallSite {
                        offset: offset(c.offset)?,
                        operation,
                        owner: small(owner)?,
                        block: small(c.block)?,
                        instruction: small(source_op)?,
                        ordinal: small(ordinal)?,
                        lane: lane.map(small).transpose()?,
                    });
                    let target = runtime.graph_id();
                    imports.insert(
                        target,
                        Import {
                            id: target,
                            signature: sig.clone(),
                        },
                    );
                    view.runtime_names.insert(runtime.name());
                    (target, sig)
                }
                Target::OwnerCall { callee, take, dest } => {
                    let target = abi
                        .frame(callee)
                        .ok_or_else(|| err("local original helper absent"))?;
                    if r.when != When::Always || r.operand != Operand::None || callee == entry {
                        return Err(err("owner call condition or source target differs"));
                    }
                    calls.push(ComposedTypedCallSite {
                        offset: offset(c.offset)?,
                        block: small(c.block)?,
                        op: small(source_op)?,
                        callee: small(callee)?,
                        take: take.map(small).transpose()?,
                        dest: small(dest)?,
                    });
                    (callee, signature(target.abi())?)
                }
                Target::Append { .. } | Target::LoanCall { .. } => {
                    return Err(err("Text/loan capture outside this separate profile"));
                }
            };
            view.calls.push(CallSite {
                caller: id,
                block: c.block,
                statement: source_op,
                callee,
                opcode_offset: start
                    .checked_add(c.offset)
                    .ok_or_else(|| err("rebase overflow"))?,
                next_offset: start
                    .checked_add(c.next)
                    .ok_or_else(|| err("rebase overflow"))?,
                signature: sig,
            });
        }
        view.descriptor.frames.push(ComposedTypedFixtureFrame {
            function: small(id)?,
            frame_size: frame.layout().frame_bytes(),
            slot_offset: frame.slot_offset(),
            slot_words: frame.slot_words(),
            owners,
            copies,
            marker_slot: frame.marker_observer_word(),
            markers,
            primitives,
            calls,
            abi: observer_abi(frame.abi())?,
        });
    }
    view.imports = imports.into_values().collect();
    // Independently reconstruct original nominal layouts, roles, stored
    // calls, phase markers, reachable graph and all admission limits.
    crate::typed_descriptor_common::check_vector_descriptor(machine, &view.descriptor).map_err(
        |why| {
            err(&format!(
                "existing independent descriptor check: Descriptor({why:?})"
            ))
        },
    )?;
    Ok(view)
}

#[derive(Debug)]
pub(super) struct TypedVectorObject<'a, 'g> {
    emission: TypedVectorEmission<'a, 'g>,
    view: View,
    object: RelocObject,
}
impl<'a, 'g> TypedVectorObject<'a, 'g> {
    pub(super) fn build(abi: &'a TypedResourceAbi<'g>) -> R<Self> {
        let emission = emit_typed_vector(abi)?;
        let view = project(&emission)?;
        let object = RelocObject::new(view.reloc())?;
        let candidate = Self {
            emission,
            view,
            object,
        };
        candidate.check(abi)?;
        Ok(candidate)
    }
    #[cfg(feature = "own-o0-effects-experimental")]
    pub(super) fn into_unlinked(self) -> (View, Vec<u8>) {
        (self.view, self.object.bytes().to_vec())
    }

    pub(super) fn abi(&self) -> &'a TypedResourceAbi<'g> {
        self.emission.abi()
    }
    #[cfg(any(test, feature = "own-o0-typed-vector-model"))]
    pub(super) fn descriptor(&self) -> &ComposedTypedFixturePlan {
        &self.view.descriptor
    }
    pub(super) fn object(&self) -> &[u8] {
        self.object.bytes()
    }
    pub(super) fn check(&self, abi: &TypedResourceAbi<'_>) -> R<()> {
        if !std::ptr::eq(self.abi(), abi) {
            return Err(err("original borrowed typed ABI differs"));
        }
        let fresh = emit_typed_vector(self.abi())?;
        if project(&fresh)? != self.view || project(&self.emission)? != self.view {
            return Err(err(
                "exact retained emitted bytes/observer metadata differs",
            ));
        }
        self.object.check_binding(self.view.reloc())?;
        crate::buffer_link::validate_object(
            self.object(),
            &self.view.runtime_names,
            &["rable_main"].into(),
        )
    }
    /// Full old runtime export catalog, no replacement implementation.
    /// The caller of a future fixed link must retain the actual output of
    /// compile_buffer_runtime(false,false), not authenticate arbitrary bytes
    /// by this symbol parser check.
    #[cfg(any(test, feature = "own-o0-typed-vector-model"))]
    pub(super) fn validate_fixed_runtime(&self, runtime: &[u8]) -> R<()> {
        self.check(self.abi())?;
        let exports = crate::buffer_link::FUNCTIONS.map(|(name, _)| name).into();
        crate::buffer_link::validate_object(runtime, &BTreeSet::new(), &exports)
    }
    /// Read-only, exact later linked image binding. Every original function
    /// byte except the known 4-byte E8 relocation fields must match; each
    /// actual relative CALL must reach its exact local helper/fixed runtime
    /// symbol. This is not a machine-model or executable admission.
    #[cfg(any(test, feature = "own-o0-typed-vector-model"))]
    pub(super) fn bind_linked_image(&self, image: &[u8]) -> R<()> {
        self.check(self.abi())?;
        bind_linked_view(&self.view, image, false)
    }
}

/// Shared data-only linker binding; the original flavor-specific gate must
/// already have authenticated its own exact stored source/relocation view.
#[cfg(any(test, feature = "own-o0-typed-vector-model"))]
pub(super) fn bind_linked_view(view: &View, image: &[u8], typed_mutation: bool) -> R<()> {
    use object_reader::{
        Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionKind, SymbolKind,
        read::elf::ElfFile64,
    };
    let file = ElfFile64::<object_reader::Endianness>::parse(image)
        .map_err(|why| err(&why.to_string()))?;
    if file.kind() != ObjectKind::Executable
        || file.architecture() != Architecture::X86_64
        || !file.is_little_endian()
        || file.dynamic_symbols().next().is_some()
    {
        return Err(err("linked static ELF container differs"));
    }
    let mut addresses = BTreeMap::new();
    let mut bodies = BTreeMap::new();
    for (&id, name) in &view.names {
        let mut found = file.symbols().filter(|s| s.name() == Ok(name.as_str()));
        let s = found
            .next()
            .ok_or_else(|| err("linked original function absent"))?;
        if found.next().is_some()
            || !s.is_definition()
            || s.kind() != SymbolKind::Text
            || s.is_global() != (id == view.entry)
        {
            return Err(err("linked original function symbol binding differs"));
        }
        let section = file
            .section_by_index(
                s.section_index()
                    .ok_or_else(|| err("linked function section absent"))?,
            )
            .map_err(|why| err(&why.to_string()))?;
        if section.kind() != SectionKind::Text {
            return Err(err("linked function outside text"));
        }
        let data = section
            .data_range(s.address(), s.size())
            .map_err(|why| err(&why.to_string()))?
            .ok_or_else(|| err("linked function bytes absent"))?;
        addresses.insert(id, s.address());
        bodies.insert(id, data);
    }
    for s in file.symbols() {
        if let Ok(name) = s.name()
            && name.starts_with("rable_resource_fn_")
            && !view.names.values().any(|known| known == name)
        {
            return Err(err("unexpected linked source helper"));
        }
    }
    let mut runtime_symbols = RuntimeImport::ALL
        .map(|r| (r.graph_id(), r.name()))
        .to_vec();
    if typed_mutation {
        runtime_symbols.push((
            super::reloc_object::TYPED_TRUNCATE_TAIL_IMPORT,
            super::reloc_object::TYPED_TRUNCATE_TAIL_NAME,
        ));
    }
    for (runtime_id, runtime_name) in runtime_symbols {
        if !view.runtime_names.contains(runtime_name) {
            continue;
        }
        let mut found = file.symbols().filter(|s| s.name() == Ok(runtime_name));
        let s = found
            .next()
            .ok_or_else(|| err("linked fixed runtime absent"))?;
        if found.next().is_some()
            || !s.is_definition()
            || !s.is_global()
            || s.kind() != SymbolKind::Text
            || s.size() == 0
            || file
                .section_by_index(
                    s.section_index()
                        .ok_or_else(|| err("linked runtime section absent"))?,
                )
                .map_err(|why| err(&why.to_string()))?
                .kind()
                != SectionKind::Text
        {
            return Err(err("linked fixed runtime symbol binding differs"));
        }
        addresses.insert(runtime_id, s.address());
    }
    for d in &view.definitions {
        let actual = *bodies
            .get(&d.id)
            .ok_or_else(|| err("linked exact function absent"))?;
        let mut expected = view.text[d.start..d.end].to_vec();
        if actual.len() != expected.len() {
            return Err(err("linked exact function extent differs"));
        }
        for c in view.calls.iter().filter(|c| c.caller == d.id) {
            let a = c.opcode_offset - d.start;
            let b = c.next_offset - d.start;
            if actual.get(a) != Some(&0xe8) {
                return Err(err("linked typed E8 opcode differs"));
            }
            let disp = i32::from_le_bytes(
                actual
                    .get(a + 1..b)
                    .ok_or_else(|| err("linked E8 field absent"))?
                    .try_into()
                    .map_err(|_| err("linked E8 field extent"))?,
            );
            let next = addresses[&d.id]
                .checked_add(b as u64)
                .ok_or_else(|| err("linked return address overflow"))?;
            if next.checked_add_signed(i64::from(disp)) != addresses.get(&c.callee).copied() {
                return Err(err("linked typed E8 destination differs"));
            }
            expected[a + 1..b].copy_from_slice(&disp.to_le_bytes());
        }
        if expected != actual {
            return Err(err("linked typed bytes outside relocation fields differ"));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::{
        VerifiedSequenceModule, prepare_composed_byte_graph, prepare_composed_typed_machine_layout,
        verify_sequence_module,
    };
    const RECORD: &str =
        include_str!("../../../rable-logic/tests/fixtures/typed_sample_fresh_take_return.rb");
    const FACTORY: &str = include_str!("../../../../examples/closed-typed-sequence/fresh-owner.rb");
    fn proof(source: &str) -> VerifiedSequenceModule {
        verify_sequence_module(&ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap())
            .unwrap()
    }
    #[test]
    fn exact_typed_vector_et_rel_and_old_observer_catalog_for_two_original_sources() {
        for source in [RECORD, FACTORY] {
            let proof = proof(source);
            let graph = prepare_composed_byte_graph(&proof).unwrap();
            let machine = prepare_composed_typed_machine_layout(&graph).unwrap();
            let abi = TypedResourceAbi::new(TypedProfile::Vector(&machine)).unwrap();
            let candidate = TypedVectorObject::build(&abi).unwrap();
            let repeat = TypedVectorObject::build(&abi).unwrap();
            assert!(std::ptr::eq(candidate.abi(), &abi));
            assert_eq!(candidate.object(), repeat.object());
            assert_eq!(candidate.descriptor(), repeat.descriptor());
            assert_eq!(candidate.descriptor().frames.len(), abi.frames().len());
            assert_eq!(candidate.descriptor().entry, abi.entry() as u16);
            assert!(candidate.view.calls.iter().any(|c| c.callee < 64));
            assert!(
                candidate
                    .view
                    .calls
                    .iter()
                    .any(|c| c.callee == RuntimeImport::Push.graph_id())
            );
            assert!(candidate.view.runtime_names.contains("rable_buffer_read"));
            assert!(!candidate.view.runtime_names.contains("rable_buffer_write"));
            let mut site_counts = BTreeMap::new();
            for c in &candidate.view.calls {
                *site_counts
                    .entry((c.caller, c.block, c.statement, c.callee))
                    .or_insert(0) += 1;
            }
            assert!(
                site_counts
                    .iter()
                    .any(|(site, count)| site.3 == RuntimeImport::Push.graph_id() && *count == 4)
            );
            assert!(
                site_counts
                    .iter()
                    .any(|(site, count)| site.3 == RuntimeImport::Read.graph_id() && *count == 4)
            );
            // No widening of the older resource serialization gate.
            assert!(
                RelocObject::new(RelocText {
                    flavor: Flavor::ResourceGraph {
                        entry_id: abi.entry()
                    },
                    ..candidate.view.reloc()
                })
                .is_err()
            );
            assert!(
                candidate
                    .validate_fixed_runtime(candidate.object())
                    .is_err()
            );
            assert!(candidate.bind_linked_image(candidate.object()).is_err());
        }
    }

    #[test]
    fn exact_original_binding_rejects_repeated_relocation_wrong_helper_and_role() {
        let proof = proof(RECORD);
        let graph = prepare_composed_byte_graph(&proof).unwrap();
        let machine = prepare_composed_typed_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Vector(&machine)).unwrap();
        let candidate = TypedVectorObject::build(&abi).unwrap();
        let duplicate = TypedResourceAbi::new(TypedProfile::Vector(&machine)).unwrap();
        assert!(candidate.check(&duplicate).is_err());
        let push = RuntimeImport::Push.graph_id();
        let mut calls = candidate.view.calls.clone();
        let lane = calls.iter().find(|c| c.callee == push).unwrap().clone();
        calls.push(lane);
        assert!(
            RelocObject::new(RelocText {
                calls: &calls,
                ..candidate.view.reloc()
            })
            .is_err()
        );
        let mut defs = candidate.view.definitions.clone();
        let helper = defs.iter_mut().find(|d| !d.export).unwrap();
        helper.signature.params = vec![Word::SharedLoan];
        assert!(
            RelocObject::new(RelocText {
                definitions: &defs,
                ..candidate.view.reloc()
            })
            .is_err()
        );
        let mut descriptor = candidate.descriptor().clone();
        let frame = descriptor
            .frames
            .iter_mut()
            .find(|f| !f.owners.is_empty())
            .unwrap();
        frame.owners[0].shape += 1;
        assert!(crate::composed_typed_compare::check_descriptor(&machine, &descriptor).is_err());
        let mut calls = candidate.view.calls.clone();
        calls[0].opcode_offset += 1;
        assert!(
            candidate
                .object
                .check_binding(RelocText {
                    calls: &calls,
                    ..candidate.view.reloc()
                })
                .is_err()
        );
    }
}
