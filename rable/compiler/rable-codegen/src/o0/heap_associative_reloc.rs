//! Private own-O0 associative ET_REL. The immutable narrow source proof
//! binds exact caller bytes and original Map/Set observer metadata. Only the
//! compiler's fixed runtime catalog is permitted. No linkage or host launch.
use super::asm::heap_associative::ObserverPlan;
use super::heap_associative_emit::{HeapAssociativeEmission, emit_associative};
use super::heap_associative_lower::{Mode, Primitive, ReturnWord, SourceProof, SourceSite};
use super::reloc_object::{
    CallSite, Definition, Flavor, HeapRuntimeImport as H, Import, RelocObject, RelocText,
    Signature, Word,
};
use rable_mir::typed_map_scalar::ScalarKind;
use std::collections::{BTreeMap, BTreeSet};
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private own O0 heap associative object: {s}")
}
fn same_proof(a: SourceProof<'_>, b: SourceProof<'_>) -> bool {
    match (a, b) {
        (SourceProof::Map(a), SourceProof::Map(b)) => std::ptr::eq(a, b),
        (SourceProof::Set(a), SourceProof::Set(b)) => std::ptr::eq(a, b),
        _ => false,
    }
}
fn same_site(a: SourceSite<'_>, b: SourceSite<'_>) -> bool {
    match (a, b) {
        (SourceSite::Map(a), SourceSite::Map(b)) => std::ptr::eq(a, b),
        (SourceSite::Set(a), SourceSite::Set(b)) => std::ptr::eq(a, b),
        _ => false,
    }
}
pub(super) fn runtime(p: Primitive) -> H {
    match p {
        Primitive::Create => H::Create,
        Primitive::Reserve => H::Reserve,
        Primitive::Put => H::Put,
        Primitive::SetInsert => H::SetInsert,
        Primitive::Get => H::Get,
        Primitive::Remove => H::Remove,
        Primitive::Drop => H::Drop,
    }
}
fn clone_observer(p: &ObserverPlan) -> ObserverPlan {
    match p {
        ObserverPlan::Map(p) => ObserverPlan::Map(p.clone()),
        ObserverPlan::Set(p) => ObserverPlan::Set(p.clone()),
    }
}
#[derive(Debug, Eq, PartialEq)]
struct View {
    text: Vec<u8>,
    definitions: Vec<Definition>,
    imports: Vec<Import>,
    calls: Vec<CallSite>,
    mode: Mode,
    observer: ObserverPlan,
    imports_names: BTreeSet<&'static str>,
}
impl View {
    fn set(&self) -> bool {
        self.mode == Mode::Set
    }
    fn reloc(&self) -> RelocText<'_> {
        RelocText {
            text: &self.text,
            definitions: &self.definitions,
            imports: &self.imports,
            calls: &self.calls,
            flavor: Flavor::HeapAssociative {
                entry_id: 0,
                set: self.set(),
            },
        }
    }
}
fn view(emission: &HeapAssociativeEmission<'_>) -> R<View> {
    let source = emission.source();
    let mode = source.mode();
    let set = mode == Mode::Set;
    let kind = match source.returned() {
        ReturnWord::Literal { kind, .. } | ReturnWord::Role { kind, .. } => kind,
    };
    let result = match (mode, kind) {
        (_, ScalarKind::U64) => Word::U64,
        (Mode::Set, ScalarKind::Bool) => Word::Bool,
        _ => return Err(err("closed original exit type differs")),
    };
    let mut imports = BTreeMap::new();
    let mut imports_names = BTreeSet::new();
    let mut calls = Vec::new();
    let mut seen = BTreeSet::new();
    let mut end = 0;
    let sites = match emission.observer() {
        ObserverPlan::Map(p) if !set => &p.sites,
        ObserverPlan::Set(p) if set => &p.plan.sites,
        _ => return Err(err("original observer mode differs")),
    };
    for r in emission.relocations() {
        let packet = source
            .packets()
            .get(r.ordinal)
            .ok_or_else(|| err("source relocation ordinal absent"))?;
        let capture = emission
            .captures()
            .get(r.ordinal)
            .ok_or_else(|| err("machine relocation capture absent"))?;
        let site = sites
            .get(r.ordinal)
            .ok_or_else(|| err("observer relocation site absent"))?;
        let super::heap_associative_lower::Action::Runtime {
            primitive, args, ..
        } = &packet.action
        else {
            return Err(err("Move cannot become a relocation"));
        };
        let rt = runtime(*primitive);
        let signature = rt
            .signature(set)
            .ok_or_else(|| err("runtime wire not in original mode"))?;
        let (name, arity, returns) = primitive.signature();
        if *primitive != r.primitive
            || !same_site(packet.source, r.source)
            || !same_site(packet.source, capture.source)
            || rt.name() != name
            || signature.params.len() != arity
            || args.len() != arity
            || returns
                != if matches!(
                    signature.result,
                    Word::HeapMapPutPair
                        | Word::HeapMapLookupPair
                        | Word::HeapSetInsertPair
                        | Word::HeapSetPresencePair
                ) {
                    2
                } else {
                    1
                }
            || !seen.insert(r.ordinal)
            || r.opcode_offset < end
            || r.opcode_offset != capture.offset
            || r.return_offset != capture.next
            || r.opcode_offset != site.offset as usize
            || site.operation != primitive.observer()
            || site.marker != capture.marker
            || r.opcode_offset.checked_add(5) != Some(r.return_offset)
            || emission.bytes().get(r.opcode_offset..r.return_offset) != Some(&[0xe8, 0, 0, 0, 0])
        {
            return Err(err("exact source/runtime call and observer site differ"));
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
    }
    let expected = source
        .packets()
        .iter()
        .filter(|p| {
            matches!(
                p.action,
                super::heap_associative_lower::Action::Runtime { .. }
            )
        })
        .map(|p| p.ordinal)
        .collect::<BTreeSet<_>>();
    if seen != expected
        || imports_names != emission.imports().iter().map(|p| p.signature().0).collect()
    {
        return Err(err("original source operation/import coverage differs"));
    }
    Ok(View {
        text: emission.bytes().to_vec(),
        definitions: vec![Definition {
            id: 0,
            start: 0,
            end: emission.bytes().len(),
            signature: Signature {
                params: vec![],
                result,
            },
            export: true,
        }],
        imports: imports.into_values().collect(),
        calls,
        mode,
        observer: clone_observer(emission.observer()),
        imports_names,
    })
}

#[derive(Debug)]
pub(super) struct HeapAssociativeObject<'p> {
    proof: SourceProof<'p>,
    emission: HeapAssociativeEmission<'p>,
    view: View,
    object: RelocObject,
}
impl<'p> HeapAssociativeObject<'p> {
    pub(super) fn build(proof: SourceProof<'p>) -> R<Self> {
        let emission = emit_associative(proof)?;
        let view = view(&emission)?;
        let object = RelocObject::new(view.reloc())?;
        let out = Self {
            proof,
            emission,
            view,
            object,
        };
        out.check(proof)?;
        Ok(out)
    }
    pub(super) fn proof(&self) -> SourceProof<'p> {
        self.proof
    }
    pub(super) fn object(&self) -> &[u8] {
        self.object.bytes()
    }
    pub(super) fn emission(&self) -> &HeapAssociativeEmission<'p> {
        &self.emission
    }
    pub(super) fn observer(&self) -> &ObserverPlan {
        &self.view.observer
    }
    pub(super) fn check(&self, proof: SourceProof<'_>) -> R<()> {
        if !same_proof(self.proof, proof)
            || !same_proof(self.emission.source().proof(), proof)
            || view(&self.emission)? != self.view
            || view(&emit_associative(self.proof)?)? != self.view
        {
            return Err(err("exact original proof/caller/descriptor differs"));
        }
        self.object.check_binding(self.view.reloc())?;
        crate::buffer_link::validate_object(
            self.object(),
            &self.view.imports_names,
            &["rable_main"].into(),
        )
    }
    /// Existing compiler-owned runtime object only. Its exact full catalog,
    /// initial state and collection-mode marker are checked by the unchanged
    /// validator. This checks shape, not authenticity of arbitrary runtime code.
    #[cfg(any(test, feature = "own-o0-typed-heap-set-model"))]
    pub(super) fn validate_fixed_runtime(&self, runtime: &[u8]) -> R<()> {
        self.check(self.proof)?;
        crate::buffer_link::validate_narrow_heap_runtime(runtime, self.view.set())
    }
    /// Later binding of a retained linked image checks every caller byte and
    /// reloc target. It is not a linker, runtime proof or execution admission.
    #[cfg(any(test, feature = "own-o0-typed-heap-set-model"))]
    pub(super) fn bind_linked_image(&self, image: &[u8]) -> R<&ObserverPlan> {
        self.check(self.proof)?;
        let marker = if self.view.set() {
            RuntimeMarker::Set
        } else {
            RuntimeMarker::Map(None)
        };
        bind_fixed_heap_caller(image, &self.view.text, &self.view.calls, marker)?;
        Ok(self.observer())
    }
}

/// The exact original runtime mode marker expected by a sealed caller.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[cfg(any(
    test,
    feature = "own-o0-legacy-map-model",
    feature = "own-o0-typed-heap-map-model",
    feature = "own-o0-typed-heap-set-model"
))]
pub(super) enum RuntimeMarker {
    Map(Option<u64>),
    Set,
}
#[cfg(any(
    test,
    feature = "own-o0-legacy-map-model",
    feature = "own-o0-typed-heap-map-model",
    feature = "own-o0-typed-heap-set-model"
))]
pub(super) fn bind_fixed_heap_caller(
    image: &[u8],
    text: &[u8],
    calls: &[CallSite],
    marker: RuntimeMarker,
) -> R<()> {
    let set = marker == RuntimeMarker::Set;
    use object_reader::{
        Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionKind, SymbolKind,
        read::elf::ElfFile64,
    };

    let file = ElfFile64::<object_reader::Endianness>::parse(image)
        .map_err(|why| err(&why.to_string()))?;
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
        return Err(err("linked static ELF container differs"));
    }
    // Exact full compiler-owned runtime catalog, including unused symbols.
    // Map versus Set has a disjoint insertion symbol and marker.
    let mut ranges = BTreeMap::new();
    let mut symbols = BTreeMap::new();
    let mut names = BTreeSet::from(["_start", "rable_main"]);
    for h in H::ALL {
        if h.signature(set).is_some() {
            names.insert(h.name());
        }
    }
    for name in names {
        let mut found = file.symbols().filter(|s| s.name() == Ok(name));
        let s = found
            .next()
            .ok_or_else(|| err("linked fixed caller/runtime symbol absent"))?;
        if found.next().is_some()
            || !s.is_definition()
            || !s.is_global()
            || s.is_weak()
            || s.kind() != SymbolKind::Text
            || s.size() == 0
        {
            return Err(err("linked fixed function binding differs"));
        }
        let sec = file
            .section_by_index(
                s.section_index()
                    .ok_or_else(|| err("linked function section absent"))?,
            )
            .map_err(|why| err(&why.to_string()))?;
        if sec.kind() != SectionKind::Text {
            return Err(err("linked function outside text"));
        }
        let data = sec
            .data_range(s.address(), s.size())
            .map_err(|why| err(&why.to_string()))?
            .ok_or_else(|| err("linked function bytes absent"))?;
        let end = s
            .address()
            .checked_add(s.size())
            .ok_or_else(|| err("linked function extent overflow"))?;
        if ranges.insert(s.address(), end).is_some() {
            return Err(err("linked functions alias"));
        }
        symbols.insert(name, (s.address(), data));
    }
    let mut end = 0;
    for (start, next) in ranges {
        if start < end {
            return Err(err("linked function range overlap"));
        }
        end = next;
    }
    let wrong = if set {
        H::Put.name()
    } else {
        H::SetInsert.name()
    };
    if file.symbols().any(|s|matches!(s.name(),Ok(n) if n==wrong || n=="rable_map_iter_mode" || n=="rable_map_iter_state")){return Err(err("linked runtime crosses original storage mode"));}
    let expected = match marker {
        RuntimeMarker::Map(None) => None,
        RuntimeMarker::Map(Some(v)) => Some(("rable_map_tier", v)),
        RuntimeMarker::Set => Some(("rable_set_mode", 1u64)),
    };
    let mut markers = file
        .symbols()
        .filter(|s| matches!(s.name(), Ok("rable_map_tier" | "rable_set_mode")));
    match (expected, markers.next()) {
        (None, None) => {}
        (Some((name, value)), Some(s)) if markers.next().is_none() => {
            let sec = file
                .section_by_index(
                    s.section_index()
                        .ok_or_else(|| err("collection mode section absent"))?,
                )
                .map_err(|why| err(&why.to_string()))?;
            if s.name() != Ok(name)
                || !s.is_definition()
                || !s.is_global()
                || s.is_weak()
                || s.kind() != SymbolKind::Data
                || s.size() != 8
                || sec.kind() != SectionKind::ReadOnlyData
                || sec.align() < 8
                || !s.address().is_multiple_of(8)
                || sec
                    .data_range(s.address(), s.size())
                    .map_err(|why| err(&why.to_string()))?
                    != Some(value.to_le_bytes().as_slice())
            {
                return Err(err("linked collection mode marker differs"));
            }
        }
        _ => return Err(err("linked collection mode marker inventory differs")),
    }
    let (base, actual) = symbols["rable_main"];
    let (entry, startup) = symbols["_start"];
    let displacement = i32::try_from(i128::from(base) - i128::from(entry) - 5)
        .map_err(|_| err("fixed startup call span differs"))?;
    let mut expected_startup = [
        0xe8, 0, 0, 0, 0, 0x48, 0x89, 0xc7, 0xb8, 0x3c, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b,
    ];
    expected_startup[1..5].copy_from_slice(&displacement.to_le_bytes());
    if entry != file.entry() || startup != expected_startup {
        return Err(err("linked original startup bytes or entry differs"));
    }
    let mut expected = text.to_vec();
    if actual.len() != expected.len() {
        return Err(err("linked exact caller extent differs"));
    }
    for c in calls {
        let h = H::ALL
            .into_iter()
            .find(|h| h.id() == c.callee)
            .ok_or_else(|| err("linked unknown runtime ID"))?;
        if actual.get(c.opcode_offset) != Some(&0xe8) {
            return Err(err("linked caller E8 opcode differs"));
        }
        let field = actual
            .get(c.opcode_offset + 1..c.next_offset)
            .ok_or_else(|| err("linked call field absent"))?;
        let disp = i32::from_le_bytes(
            field
                .try_into()
                .map_err(|_| err("linked rel32 extent differs"))?,
        );
        let next = base
            .checked_add(c.next_offset as u64)
            .ok_or_else(|| err("linked next address overflow"))?;
        if next.checked_add_signed(i64::from(disp)) != Some(symbols[h.name()].0) {
            return Err(err("linked call target differs"));
        }
        expected[c.opcode_offset + 1..c.next_offset].copy_from_slice(field);
    }
    if actual != expected.as_slice() {
        return Err(err("linked caller bytes outside relocation fields differ"));
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::heap_map_proof;
    const COLLISION: &str = include_str!("../heap_map_gate_fixtures/collision_rehash.rb");
    const PEER: &str = include_str!("../heap_map_gate_fixtures/peer_move.rb");
    const NOOP: &str = include_str!("../heap_map_gate_fixtures/zero_and_noop.rb");
    const FULL: &str = include_str!("../heap_map_gate_fixtures/full_probe_hole.rb");
    const SET_COLLISION: &str = include_str!("../heap_map_gate_fixtures/set_i16_bool_collision.rb");
    const SET_REFILL: &str = include_str!("../heap_map_gate_fixtures/set_u8_u64_refill.rb");
    #[test]
    fn original_six_sources_exact_deterministic_objects_and_observer_roles() {
        for source in [COLLISION, PEER, NOOP, FULL] {
            let proof = heap_map_proof::verify(source).unwrap();
            let p = SourceProof::Map(&proof);
            let a = HeapAssociativeObject::build(p).unwrap();
            let b = HeapAssociativeObject::build(p).unwrap();
            assert!(same_proof(a.proof(), p));
            assert_eq!(a.object(), b.object());
            assert_eq!(a.observer(), a.emission().observer());
            assert_eq!(a.view.calls.len(), a.emission().relocations().len());
            assert!(matches!(a.observer(), ObserverPlan::Map(_)));
            assert!(!a.view.imports_names.contains(H::SetInsert.name()));
            assert!(a.check(p).is_ok());
            assert!(a.bind_linked_image(a.object()).is_err());
            assert!(a.validate_fixed_runtime(a.object()).is_err());
        }
        for source in [SET_COLLISION, SET_REFILL] {
            let proof = heap_map_proof::verify_set(source).unwrap();
            let p = SourceProof::Set(&proof);
            let a = HeapAssociativeObject::build(p).unwrap();
            let b = HeapAssociativeObject::build(p).unwrap();
            assert_eq!(a.object(), b.object());
            let ObserverPlan::Set(desc) = a.observer() else {
                panic!("Set descriptor required")
            };
            assert_eq!(desc.owner_keys.len(), proof.graph().owner_types().len());
            assert!(a.view.imports_names.contains(H::SetInsert.name()));
            assert!(!a.view.imports_names.contains(H::Put.name()));
            assert!(
                a.view
                    .calls
                    .iter()
                    .filter(|c| c.callee == H::SetInsert.id())
                    .all(|c| c.signature.result == Word::HeapSetInsertPair)
            );
            assert!(
                a.view
                    .calls
                    .iter()
                    .filter(|c| c.callee == H::Get.id() || c.callee == H::Remove.id())
                    .all(|c| c.signature.result == Word::HeapSetPresencePair)
            );
        }
    }
    #[test]
    fn mismatched_mode_import_result_pair_and_source_proof_refused() {
        let proof = heap_map_proof::verify_set(SET_COLLISION).unwrap();
        let other = heap_map_proof::verify_set(SET_COLLISION).unwrap();
        let p = SourceProof::Set(&proof);
        let a = HeapAssociativeObject::build(p).unwrap();
        assert!(a.check(SourceProof::Set(&other)).is_err());
        let mut v = view(a.emission()).unwrap();
        v.mode = Mode::MapU64;
        assert!(RelocObject::new(v.reloc()).is_err());
        let mut v = view(a.emission()).unwrap();
        let i = v.imports.iter_mut().find(|i| i.id == H::Get.id()).unwrap();
        i.signature.result = Word::HeapMapLookupPair;
        for c in v.calls.iter_mut().filter(|c| c.callee == H::Get.id()) {
            c.signature.result = Word::HeapMapLookupPair;
        }
        assert!(RelocObject::new(v.reloc()).is_err());
        let mut v = view(a.emission()).unwrap();
        let i = v
            .imports
            .iter_mut()
            .find(|i| i.id == H::SetInsert.id())
            .unwrap();
        i.id = 79;
        for c in v.calls.iter_mut().filter(|c| c.callee == H::SetInsert.id()) {
            c.callee = 79;
        }
        assert!(RelocObject::new(v.reloc()).is_err());
        let mut v = view(a.emission()).unwrap();
        v.calls[0].statement = 64;
        assert!(RelocObject::new(v.reloc()).is_err());
    }
}
