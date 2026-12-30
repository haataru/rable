//! Own O0 tiered/typed Map ET_REL, original fixed runtime selector. The
//! typed source owner and result catalog, original proof, exact caller bytes
//! and full-word payload guard metadata stay together. No runtime rewrite,
//! linkage, public selection or execution.
use super::asm::wide_map::{RuntimeSelection, Stores};
use super::heap_associative_reloc::runtime;
#[cfg(any(
    test,
    feature = "own-o0-typed-heap-map-model",
    feature = "own-o0-legacy-map-model"
))]
use super::heap_associative_reloc::{RuntimeMarker, bind_fixed_heap_caller};
use super::reloc_object::{
    CallSite, Definition, Flavor, Import, RelocObject, RelocText, Signature, Word,
};
use super::wide_map_abi::{Action, Mode, Proof, Reply, ReturnWord};
use super::wide_map_emit::{WideMapEmission, emit_map, same_proof, same_site};
use rable_mir::{
    heap_map_graph::{HeapMapTier, TypedResultKind},
    typed_map_scalar::{CollectionType, ScalarKind},
};
use rable_semantics::HeapMapPlan;
use std::collections::{BTreeMap, BTreeSet};
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private own O0 tiered Map object: {s}")
}
#[derive(Debug, Eq, PartialEq)]
struct View {
    text: Vec<u8>,
    definitions: Vec<Definition>,
    imports: Vec<Import>,
    calls: Vec<CallSite>,
    mode: Mode,
    tier: HeapMapTier,
    runtime: RuntimeSelection,
    observer: HeapMapPlan,
    owners: Vec<CollectionType>,
    results: Vec<TypedResultKind>,
    /// Per-original-site typed wire and exact pre-publication boundary. The
    /// same runtime symbol can serve different nominal source owner types;
    /// ELF itself never implies their equality.
    replies: Vec<(usize, Option<ScalarKind>, Stores)>,
    imports_names: BTreeSet<&'static str>,
}
impl View {
    fn reloc(&self) -> RelocText<'_> {
        RelocText {
            text: &self.text,
            definitions: &self.definitions,
            imports: &self.imports,
            calls: &self.calls,
            flavor: Flavor::HeapWideMap {
                entry_id: 0,
                typed: self.mode == Mode::Typed,
                slots: self.tier.max_slots(),
            },
        }
    }
}
fn view(e: &WideMapEmission<'_>) -> R<View> {
    let source = e.source();
    let mode = source.proof().mode();
    let tier = source.budget().tier;
    let selected = e.runtime();
    if selected.marker != (tier != HeapMapTier::Slots8).then_some(tier.max_slots())
        || mode == Mode::Typed && tier != HeapMapTier::Slots8
    {
        return Err(err("retained original mode/tier marker differs"));
    }
    let kind = match source.returned() {
        ReturnWord::Literal { kind, .. } | ReturnWord::Role { kind, .. } => kind,
    };
    let result = match kind {
        ScalarKind::U64 => Word::U64,
        ScalarKind::Bool if mode == Mode::Typed => Word::Bool,
        ScalarKind::U8 if mode == Mode::Typed => Word::U8,
        ScalarKind::I16 if mode == Mode::Typed => Word::I16,
        _ => return Err(err("original exit ABI differs")),
    };
    let mut imports = BTreeMap::new();
    let mut imports_names = BTreeSet::new();
    let mut calls = Vec::new();
    let mut replies = Vec::new();
    let mut seen = BTreeSet::new();
    let mut end = 0;
    for r in e.relocations() {
        let packet = source
            .packets()
            .get(r.ordinal)
            .ok_or_else(|| err("original packet absent"))?;
        let capture = e
            .captures()
            .get(r.ordinal)
            .ok_or_else(|| err("actual capture absent"))?;
        let site = e
            .observer()
            .sites
            .get(r.ordinal)
            .ok_or_else(|| err("observer site absent"))?;
        let Action::Runtime {
            primitive,
            args,
            reply,
        } = &packet.action
        else {
            return Err(err("Move cannot become a relocation"));
        };
        let rt = runtime(*primitive);
        let signature = rt
            .signature(false)
            .ok_or_else(|| err("non-Map runtime operation"))?;
        let (name, arity, returns) = primitive.signature();
        let payload = if let Reply::MapPair { payload_kind, .. } = reply {
            Some(*payload_kind)
        } else {
            None
        };
        if r.primitive != *primitive
            || !same_site(r.source, packet.source)
            || !same_site(capture.source, packet.source)
            || rt.name() != name
            || signature.params.len() != arity
            || args.len() != arity
            || returns != if payload.is_some() { 2 } else { 1 }
            || r.payload_kind != payload
            || r.stores != capture.stores
            || r.opcode_offset != capture.offset
            || r.return_offset != capture.next
            || r.opcode_offset != site.offset as usize
            || site.operation != primitive.observer()
            || site.marker != capture.marker
            || r.opcode_offset < end
            || r.opcode_offset.checked_add(5) != Some(r.return_offset)
            || e.bytes().get(r.opcode_offset..r.return_offset) != Some(&[0xe8, 0, 0, 0, 0])
            || !seen.insert(r.ordinal)
        {
            return Err(err(
                "actual original source runtime/observer/typed result differs",
            ));
        }
        end = r.return_offset;
        imports.insert(
            rt.id(),
            Import {
                id: rt.id(),
                signature: signature.clone(),
            },
        );
        imports_names.insert(name);
        calls.push(CallSite {
            caller: 0,
            block: 0,
            statement: r.ordinal,
            callee: rt.id(),
            opcode_offset: r.opcode_offset,
            next_offset: r.return_offset,
            signature,
        });
        replies.push((r.ordinal, payload, r.stores));
    }
    let expect = source
        .packets()
        .iter()
        .filter(|p| matches!(p.action, Action::Runtime { .. }))
        .map(|p| p.ordinal)
        .collect::<BTreeSet<_>>();
    if expect != seen || imports_names != e.imports().iter().map(|p| p.signature().0).collect() {
        return Err(err("original runtime call/import coverage differs"));
    }
    Ok(View {
        text: e.bytes().to_vec(),
        definitions: vec![Definition {
            id: 0,
            start: 0,
            end: e.bytes().len(),
            signature: Signature {
                params: vec![],
                result,
            },
            export: true,
        }],
        imports: imports.into_values().collect(),
        calls,
        mode,
        tier,
        runtime: selected,
        observer: e.observer().clone(),
        owners: source.owner_types().to_vec(),
        results: source.result_types().to_vec(),
        replies,
        imports_names,
    })
}
#[derive(Debug)]
pub(super) struct WideMapObject<'p> {
    proof: Proof<'p>,
    emission: WideMapEmission<'p>,
    view: View,
    object: RelocObject,
}
impl<'p> WideMapObject<'p> {
    pub(super) fn build(proof: Proof<'p>) -> R<Self> {
        let emission = emit_map(proof)?;
        let view = view(&emission)?;
        let object = RelocObject::new(view.reloc())?;
        let a = Self {
            proof,
            emission,
            view,
            object,
        };
        a.check(proof)?;
        Ok(a)
    }
    pub(super) fn proof(&self) -> Proof<'p> {
        self.proof
    }
    pub(super) fn object(&self) -> &[u8] {
        self.object.bytes()
    }
    pub(super) fn emission(&self) -> &WideMapEmission<'p> {
        &self.emission
    }
    pub(super) fn runtime(&self) -> RuntimeSelection {
        self.view.runtime
    }
    pub(super) fn observer(&self) -> &HeapMapPlan {
        &self.view.observer
    }
    pub(super) fn check(&self, proof: Proof<'_>) -> R<()> {
        if !same_proof(proof, self.proof)
            || !same_proof(proof, self.emission.source().proof())
            || view(&self.emission)? != self.view
            || view(&emit_map(self.proof)?)? != self.view
        {
            return Err(err(
                "retained exact proof/tier/source typed metadata or bytes differ",
            ));
        }
        self.object.check_binding(self.view.reloc())?;
        crate::buffer_link::validate_object(
            self.object(),
            &self.view.imports_names,
            &["rable_main"].into(),
        )
    }
    #[cfg(any(
        test,
        feature = "own-o0-typed-heap-map-model",
        feature = "own-o0-legacy-map-model"
    ))]
    pub(super) fn validate_fixed_runtime(&self, bytes: &[u8]) -> R<()> {
        self.check(self.proof)?;
        crate::buffer_link::validate_tier_heap_runtime(bytes, self.runtime().tier)
    }
    #[cfg(any(
        test,
        feature = "own-o0-typed-heap-map-model",
        feature = "own-o0-legacy-map-model"
    ))]
    pub(super) fn bind_linked_image(&self, image: &[u8]) -> R<&HeapMapPlan> {
        self.check(self.proof)?;
        bind_fixed_heap_caller(
            image,
            &self.view.text,
            &self.view.calls,
            RuntimeMarker::Map(self.runtime().marker),
        )?;
        Ok(self.observer())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::heap_map_proof;
    const NARROW: &str = include_str!("../heap_map_gate_fixtures/collision_rehash.rb");
    const W16: &str = include_str!("../heap_map_gate_fixtures/wide_collision16.rb");
    const W64: &str = include_str!("../heap_map_gate_fixtures/wide_grow64.rb");
    const W256: &str = include_str!("../heap_map_gate_fixtures/wide_collision256.rb");
    const W4096: &str = include_str!("../heap_map_gate_fixtures/wide_rehash4096.rb");
    const T_I16_BOOL: &str = include_str!("../heap_map_gate_fixtures/typed_i16_bool_peer.rb");
    const T_U8_I16: &str = include_str!("../heap_map_gate_fixtures/typed_u8_i16_peer.rb");
    #[test]
    fn all_original_five_tiers_and_two_typed_map_objects() {
        for (tier, source) in [
            (HeapMapTier::Slots8, NARROW),
            (HeapMapTier::Slots16, W16),
            (HeapMapTier::Slots64, W64),
            (HeapMapTier::Slots256, W256),
            (HeapMapTier::Slots4096, W4096),
        ] {
            let proof = heap_map_proof::verify_with_tier(source, tier).unwrap();
            let p = Proof::Legacy(&proof);
            let a = WideMapObject::build(p).unwrap();
            let b = WideMapObject::build(p).unwrap();
            assert!(same_proof(a.proof(), p));
            assert_eq!(a.object(), b.object());
            assert_eq!(
                a.runtime().marker,
                (tier != HeapMapTier::Slots8).then_some(tier.max_slots())
            );
            assert_eq!(a.observer(), a.emission().observer());
            assert!(a.check(p).is_ok());
            assert!(a.bind_linked_image(a.object()).is_err());
            assert!(a.validate_fixed_runtime(a.object()).is_err());
            assert!(a.view.calls.len() <= tier.max_operations());
        }
        for source in [T_I16_BOOL, T_U8_I16] {
            let proof = heap_map_proof::verify_typed(source).unwrap();
            let p = Proof::Typed(&proof);
            let a = WideMapObject::build(p).unwrap();
            let b = WideMapObject::build(p).unwrap();
            assert_eq!(a.object(), b.object());
            assert_eq!(a.runtime().marker, None);
            assert_eq!(a.view.owners, proof.graph().owner_types());
            assert_eq!(a.view.results, proof.graph().result_types());
            assert!(
                a.view
                    .replies
                    .iter()
                    .any(|(_, kind, _)| kind.is_some_and(|k| k != ScalarKind::U64))
            );
        }
    }
    #[test]
    fn exact_typed_tier_and_wire_mode_cannot_be_reclassified() {
        let proof = heap_map_proof::verify_typed(T_I16_BOOL).unwrap();
        let other = heap_map_proof::verify_typed(T_I16_BOOL).unwrap();
        let p = Proof::Typed(&proof);
        let a = WideMapObject::build(p).unwrap();
        assert!(a.check(Proof::Typed(&other)).is_err());
        assert!(
            RelocObject::new(RelocText {
                flavor: Flavor::HeapWideMap {
                    entry_id: 0,
                    typed: true,
                    slots: 16
                },
                ..a.view.reloc()
            })
            .is_err()
        );
        assert!(
            RelocObject::new(RelocText {
                flavor: Flavor::HeapWideMap {
                    entry_id: 0,
                    typed: false,
                    slots: 32
                },
                ..a.view.reloc()
            })
            .is_err()
        );
        assert!(
            RelocObject::new(RelocText {
                flavor: Flavor::HeapAssociative {
                    entry_id: 0,
                    set: true
                },
                ..a.view.reloc()
            })
            .is_err()
        );
        let mut v = view(a.emission()).unwrap();
        v.replies[0].1 = Some(ScalarKind::I16);
        assert_ne!(v, a.view);
        let proof = heap_map_proof::verify_with_tier(W4096, HeapMapTier::Slots4096).unwrap();
        let a = WideMapObject::build(Proof::Legacy(&proof)).unwrap();
        let mut v = view(a.emission()).unwrap();
        v.calls[0].statement = 16;
        assert!(RelocObject::new(v.reloc()).is_err());
    }
}
