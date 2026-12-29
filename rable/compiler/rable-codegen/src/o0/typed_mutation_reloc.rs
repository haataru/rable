//! Separate exact typed mutation ET_REL catalog. Original Vector object
//! admission never accepts Write/TruncateTail or mutation exit sites.
#[cfg(any(test, feature = "own-o0-typed-mutation-model"))]
use super::typed_vector_reloc::bind_linked_view;
use super::{
    asm::typed_resource::Target,
    reloc_object::{
        CallSite, Definition, Flavor, Import, RelocObject, RelocText, RuntimeImport, Signature,
        TYPED_TRUNCATE_TAIL_IMPORT, TYPED_TRUNCATE_TAIL_NAME, typed_truncate_tail_signature,
    },
    typed_mutation_emit::{MutationEmission, emit_typed_mutation},
    typed_resource_abi::{Phase, TypedPrimitive as P, TypedProfile, TypedResourceAbi},
    typed_vector_reloc::{View, name, observer_abi, offset, phase, runtime, signature, small},
};
use rable_mir::owned_sequence::{self as ir, LocalKind};
use rable_semantics::{
    ComposedMutationFixturePlan, ComposedTypedCallSite, ComposedTypedFixtureFrame,
    ComposedTypedFixturePlan, ComposedTypedMarkerSite, TypedMutationPrimitive as M,
    TypedSampleCallSite, TypedSampleCopy, TypedSampleOwner,
};
use std::collections::{BTreeMap, BTreeSet};
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private own O0 typed mutation object: {s}")
}
fn mutation_wire(p: P) -> R<(usize, &'static str, Signature, M)> {
    let (r, m) = match p {
        P::Cap => (RuntimeImport::Cap, M::Cap),
        P::Len => (RuntimeImport::Len, M::Len),
        P::Read => (RuntimeImport::Read, M::Read),
        P::Write => (RuntimeImport::Write, M::Write),
        P::TruncateTail => {
            return Ok((
                TYPED_TRUNCATE_TAIL_IMPORT,
                TYPED_TRUNCATE_TAIL_NAME,
                typed_truncate_tail_signature(),
                M::TruncateTail,
            ));
        }
        _ => return Err(err("unexpected terminal mutation primitive")),
    };
    Ok((r.graph_id(), r.name(), r.signature(), m))
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct MutationView {
    base: View,
    pub(super) descriptor: ComposedMutationFixturePlan,
}
impl MutationView {
    fn reloc(&self) -> RelocText<'_> {
        RelocText {
            flavor: Flavor::TypedMutationGraph {
                entry_id: self.base.entry,
            },
            ..self.base.reloc()
        }
    }
}
fn project(e: &MutationEmission<'_, '_>) -> R<MutationView> {
    let abi = e.abi;
    let TypedProfile::Mutation(machine) = abi.profile() else {
        return Err(err("separate original Mutation profile required"));
    };
    let entry = abi.entry();
    if e.frames.len() != abi.frames().len()
        || !e
            .frames
            .iter()
            .map(|f| f.frame.id())
            .eq(std::iter::once(entry).chain((0..abi.frames().len()).filter(|&id| id != entry)))
    {
        return Err(err("source whole mutation frame identity differs"));
    }
    let shapes = (0..abi.verified_module().module().shapes.len())
        .map(|id| {
            abi.shape(id)
                .map(|s| s.observer().clone())
                .ok_or_else(|| err("source shape absent"))
        })
        .collect::<R<Vec<_>>>()?;
    let mut base = View {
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
    let mut mutations = vec![];
    let mut imports = BTreeMap::new();
    for emitted in &e.frames {
        let frame = emitted.frame;
        let id = frame.id();
        if !std::ptr::eq(
            frame,
            abi.frame(id).ok_or_else(|| err("source frame absent"))?,
        ) || emitted.mutation.function != small(id)?
        {
            return Err(err("source frame binding differs"));
        }
        let start = base.text.len();
        base.text.extend_from_slice(&emitted.bytes);
        base.definitions.push(Definition {
            id,
            start,
            end: base.text.len(),
            signature: signature(frame.abi())?,
            export: id == entry,
        });
        base.names.insert(id, name(entry, id));
        let (mut owners, mut copies) = (vec![], vec![]);
        for role in frame.roles() {
            match role.source.kind {
                LocalKind::Owner(owner) if owner.flavor == ir::OwnerFlavor::Vector => {
                    owners.push(TypedSampleOwner {
                        local: small(role.local)?,
                        slot: role.observer_word(),
                        shape: small(owner.shape)?,
                        stride: small(
                            abi.shape(owner.shape)
                                .ok_or_else(|| err("source owner shape absent"))?
                                .layout()
                                .stride() as usize,
                        )?,
                    })
                }
                LocalKind::Value(shape) => copies.push(TypedSampleCopy {
                    local: small(role.local)?,
                    slot: role.observer_word(),
                    shape: small(shape)?,
                    width: small(role.width as usize)?,
                }),
                _ => return Err(err("unexpected non-vector role in mutation graph")),
            }
        }
        let markers = emitted
            .markers
            .iter()
            .filter(|m| !matches!(m.site.phase, Phase::MutationSome | Phase::MutationNone))
            .map(|m| {
                Ok(ComposedTypedMarkerSite {
                    start: offset(m.start)?,
                    end: offset(m.end)?,
                    block: m.site.block,
                    op: m.site.op,
                    phase: phase(m.site.phase)?,
                    value: m.site.value,
                })
            })
            .collect::<R<Vec<_>>>()?;
        let (mut primitives, mut calls) = (vec![], vec![]);
        let mut ordinary = emitted.ordinary.iter();
        let mut terminal = emitted.mutation.calls.iter();
        for c in &emitted.calls {
            let (statement, callee, sig) = if let Some(source_op) = c.op {
                let expected = ordinary
                    .next()
                    .ok_or_else(|| err("ordinary graph call absent"))?;
                if expected.call != *c {
                    return Err(err("ordinary graph call identity differs"));
                }
                let (callee, sig) = match c.target {
                    Target::Runtime {
                        primitive,
                        owner,
                        lane,
                        ordinal,
                    } => {
                        let (r, operation) = runtime(primitive)?;
                        let sig = r.signature();
                        primitives.push(TypedSampleCallSite {
                            offset: offset(c.offset)?,
                            operation,
                            owner: small(owner)?,
                            block: small(c.block)?,
                            instruction: small(source_op)?,
                            ordinal: small(ordinal)?,
                            lane: lane.map(small).transpose()?,
                        });
                        let target = r.graph_id();
                        imports.insert(
                            target,
                            Import {
                                id: target,
                                signature: sig.clone(),
                            },
                        );
                        base.runtime_names.insert(r.name());
                        (target, sig)
                    }
                    Target::OwnerCall { callee, take, dest } => {
                        let target = abi
                            .frame(callee)
                            .ok_or_else(|| err("original helper absent"))?;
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
                (source_op, callee, sig)
            } else {
                let m = terminal
                    .next()
                    .ok_or_else(|| err("terminal source sidecar call absent"))?;
                let Target::Runtime {
                    primitive,
                    owner,
                    lane,
                    ordinal,
                } = c.target
                else {
                    return Err(err("mutation exit may not call source function"));
                };
                let (target, name, sig, operation) = mutation_wire(primitive)?;
                if m.offset != offset(c.offset)?
                    || m.owner != small(owner)?
                    || m.primitive != operation
                    || m.ordinal != small(ordinal)?
                    || m.lane != lane.map(small).transpose()?
                {
                    return Err(err("terminal exact source call offset/identity differs"));
                }
                let block = frame
                    .source()
                    .blocks
                    .get(c.block)
                    .ok_or_else(|| err("original terminal source block absent"))?;
                let statement = block.ops.len(); // reserved original terminator site, distinct from every ordinary statement
                if statement >= 4096 {
                    return Err(err("terminal source ordinal outside serializer bound"));
                }
                imports.insert(
                    target,
                    Import {
                        id: target,
                        signature: sig.clone(),
                    },
                );
                base.runtime_names.insert(name);
                (statement, target, sig)
            };
            base.calls.push(CallSite {
                caller: id,
                block: c.block,
                statement,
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
        if ordinary.next().is_some() || terminal.next().is_some() {
            return Err(err("unused original typed mutation source site"));
        }
        base.descriptor.frames.push(ComposedTypedFixtureFrame {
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
        if !emitted.mutation.exits.is_empty() {
            mutations.push(emitted.mutation.clone());
        }
    }
    base.imports = imports.into_values().collect();
    let descriptor = ComposedMutationFixturePlan {
        composed: base.descriptor.clone(),
        mutations,
    };
    crate::typed_descriptor_common::check_descriptor_mixed(machine, &descriptor)?;
    Ok(MutationView { base, descriptor })
}
#[derive(Debug)]
pub(super) struct TypedMutationObject<'a, 'g> {
    emission: MutationEmission<'a, 'g>,
    view: MutationView,
    object: RelocObject,
}
impl<'a, 'g> TypedMutationObject<'a, 'g> {
    pub(super) fn build(abi: &'a TypedResourceAbi<'g>) -> R<Self> {
        let emission = emit_typed_mutation(abi)?;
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
    #[cfg(any(test, feature = "own-o0-typed-mutation-model"))]
    pub(super) fn descriptor(&self) -> &ComposedMutationFixturePlan {
        &self.view.descriptor
    }
    #[cfg(feature = "own-o0-effects-experimental")]
    pub(super) fn into_unlinked(self) -> (MutationView, Vec<u8>) {
        (self.view, self.object.bytes().to_vec())
    }
    pub(super) fn object(&self) -> &[u8] {
        self.object.bytes()
    }
    pub(super) fn check(&self, abi: &TypedResourceAbi<'_>) -> R<()> {
        if !std::ptr::eq(abi, self.emission.abi) {
            return Err(err("borrowed original mutation proof/ABI differs"));
        }
        if project(&self.emission)? != self.view
            || project(&emit_typed_mutation(self.emission.abi)?)? != self.view
        {
            return Err(err("typed mutation exact re-emission/metadata differs"));
        }
        self.object.check_binding(self.view.reloc())?;
        crate::buffer_link::validate_object(
            self.object(),
            &self.view.base.runtime_names,
            &["rable_main"].into(),
        )
    }
    #[cfg(any(test, feature = "own-o0-typed-mutation-model"))]
    pub(super) fn validate_fixed_runtime(&self, runtime: &[u8]) -> R<()> {
        self.check(self.emission.abi)?;
        let mut exports = crate::buffer_link::FUNCTIONS
            .map(|(n, _)| n)
            .into_iter()
            .collect::<BTreeSet<_>>();
        exports.insert(TYPED_TRUNCATE_TAIL_NAME);
        crate::buffer_link::validate_object(runtime, &BTreeSet::new(), &exports)
    }
    #[cfg(any(test, feature = "own-o0-typed-mutation-model"))]
    pub(super) fn bind_linked_image(&self, image: &[u8]) -> R<()> {
        self.check(self.emission.abi)?;
        bind_linked_view(&self.view.base, image, true)
    }
}

#[test]
fn exact_separate_typed_mutation_object_has_only_original_fixed_runtime_symbols() {
    use rable_logic::{
        prepare_composed_mutation_graph, prepare_composed_mutation_machine_layout,
        verify_sequence_module,
    };
    let source = include_str!("../../../../examples/closed-typed-sequence/composed-mixed.rb");
    let p =
        verify_sequence_module(&ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap())
            .unwrap();
    let g = prepare_composed_mutation_graph(&p).unwrap();
    let m = prepare_composed_mutation_machine_layout(&g).unwrap();
    let abi = TypedResourceAbi::new(TypedProfile::Mutation(&m)).unwrap();
    let a = TypedMutationObject::build(&abi).unwrap();
    let b = TypedMutationObject::build(&abi).unwrap();
    assert_eq!(a.object(), b.object());
    assert_eq!(a.descriptor(), b.descriptor());
    assert!(
        a.view
            .base
            .imports
            .iter()
            .any(|i| i.id == TYPED_TRUNCATE_TAIL_IMPORT)
    );
    assert!(
        a.view
            .base
            .imports
            .iter()
            .any(|i| i.id == RuntimeImport::Write.graph_id())
    );
    for flavor in [
        Flavor::TypedVectorGraph {
            entry_id: abi.entry(),
        },
        Flavor::ResourceGraph {
            entry_id: abi.entry(),
        },
    ] {
        assert!(
            RelocObject::new(RelocText {
                flavor,
                ..a.view.reloc()
            })
            .is_err()
        );
    }
    assert!(a.validate_fixed_runtime(a.object()).is_err());
    assert!(a.bind_linked_image(a.object()).is_err());
}
