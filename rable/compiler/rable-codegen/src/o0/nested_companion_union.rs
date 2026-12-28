//! Actual two-root own O0 ordinary union for the exact nested canonical
//! mixed fixture. Each of the three original resource-to-pure source sites
//! is retained separately, even though the two score emissions must be
//! identical before their bytes are deduplicated. The only remapping is
//! the synthetic wrapper IDs; original pure MIR and canonical global IDs
//! remain untouched. No linker, executable creation, or host admission.
use super::asm::RelocatableFunction;
use super::nested_mixed_lower::plan_nested;
use super::nested_mixed_reloc::{Catalog, Root};
use super::reloc_object::{CallSite as ObjectCall, Definition, Flavor, RelocObject, RelocText};
use super::selected_companion::{CompanionEmission, emit_selected_companion};
use super::verified_link::word;
use rable_logic::canonical_resource::VerifiedCanonicalResource;
use rable_mir::canonical_program::{CallKind, CallSite};
use std::collections::{BTreeMap, BTreeSet};

fn same_function(a: &RelocatableFunction, b: &RelocatableFunction) -> bool {
    a.identity() == b.identity()
        && a.frame() == b.frame()
        && a.bytes() == b.bytes()
        && a.call_sites() == b.call_sites()
}
/// Compare every actual emitted byte plus all original body/frame/guard and
/// local call metadata. Distinct resource CallSite identities are compared
/// separately by the proof-bound inventory, not discarded with deduplication.
fn same_root(a: &CompanionEmission<'_, '_>, b: &CompanionEmission<'_, '_>) -> bool {
    std::ptr::eq(a.verified(), b.verified())
        && std::ptr::eq(a.graph(), b.graph())
        && a.site().callee == b.site().callee
        && a.selected() == b.selected()
        && a.symbol() == b.symbol()
        && a.formals() == b.formals()
        && a.result() == b.result()
        && same_function(a.wrapper(), b.wrapper())
        && a.ingress() == b.ingress()
        && a.invalid_offset() == b.invalid_offset()
        && a.functions().len() == b.functions().len()
        && a.functions()
            .iter()
            .zip(b.functions())
            .all(|(x, y)| same_function(x, y))
        && a.metadata() == b.metadata()
        && a.canonical_ids() == b.canonical_ids()
        && a.calls() == b.calls()
        && a.max_depth() == b.max_depth()
        && a.max_chain_bytes() == b.max_chain_bytes()
}
fn emit_sites<'p, 'g>(
    proof: &VerifiedCanonicalResource<'p, 'g>,
) -> Result<Vec<CompanionEmission<'p, 'g>>, String> {
    let plan = plan_nested(proof)?;
    plan.pure_sites()
        .iter()
        .map(|p| emit_selected_companion(proof.pure(), p.site))
        .collect()
}
fn verify_root(e: &CompanionEmission<'_, '_>, root: &Root) -> Result<(), String> {
    let graph = e.graph();
    let wrapper = e.wrapper();
    let [body] = e.functions() else {
        return Err("own nested selected ordinary body closure differs".into());
    };
    let [call] = wrapper.call_sites() else {
        return Err("own nested selected checked wrapper call absent".into());
    };
    let selected = graph
        .pure_program()
        .functions
        .get(root.mir)
        .ok_or("own nested original pure body absent")?;
    let metadata = e
        .metadata()
        .get(&root.mir)
        .ok_or("own nested exact frame/guard metadata absent")?;
    if e.site().kind != CallKind::ResourceToPure
        || !graph.calls().contains(&e.site())
        || e.site().callee != root.global
        || e.selected() != root.mir
        || e.canonical_ids().len() != 1
        || e.canonical_ids().get(&root.mir) != Some(&root.global)
        || graph.pure_function_index(root.global) != Some(root.mir)
        || e.symbol() != crate::canonical_mixed_native::SYMBOL
        || selected.params
            != e.formals()
                .iter()
                .map(|p| p.source_local)
                .collect::<Vec<_>>()
        || root.signature.params != e.formals().iter().map(|p| word(p.kind)).collect::<Vec<_>>()
        || root.signature.result != word(e.result())
        || e.formals().iter().enumerate().any(|(i, f)| i != f.position)
        || wrapper.identity().index() != super::object::SCALAR_WRAPPER_ID
        || call.target.index() != root.mir
        || call.opcode_offset.checked_add(5) != Some(call.return_offset)
        || wrapper.bytes().get(call.opcode_offset..call.return_offset) != Some(&[0xe8, 0, 0, 0, 0])
        || wrapper
            .bytes()
            .get(call.return_offset..call.return_offset + 3)
            != Some(&[0x48, 0x89, 0xc2])
        || e.invalid_offset() >= wrapper.bytes().len()
        || body.identity().index() != root.mir
        || !body.call_sites().is_empty()
        || !e.calls().is_empty()
        || e.metadata().len() != 1
        || metadata.function != root.mir
        || metadata.start != 0
        || metadata.end != body.bytes().len()
        || metadata.frame_bytes != body.frame().frame_bytes()
        || metadata.block_offsets.len() != selected.blocks.len()
        || metadata.result != e.result()
    {
        return Err("own nested selected original wrapper/body signature/range differs".into());
    }
    Ok(())
}
#[derive(Debug, Eq, PartialEq)]
struct Projection {
    text: Vec<u8>,
    defs: Vec<Definition>,
    calls: Vec<ObjectCall>,
    sites: Vec<CallSite>,
    expected: BTreeMap<String, Vec<String>>,
}
impl Projection {
    fn input(&self) -> RelocText<'_> {
        RelocText {
            text: &self.text,
            definitions: &self.defs,
            imports: &[],
            calls: &self.calls,
            flavor: Flavor::NestedCheckedScalar,
        }
    }
}
fn project(
    proof: &VerifiedCanonicalResource<'_, '_>,
    emissions: &[CompanionEmission<'_, '_>],
) -> Result<Projection, String> {
    let catalog = Catalog::prepare(proof)?;
    let plan = plan_nested(proof)?;
    let sites = plan.pure_sites().iter().map(|p| p.site).collect::<Vec<_>>();
    if emissions.len() != sites.len()
        || emissions
            .iter()
            .map(CompanionEmission::site)
            .collect::<Vec<_>>()
            != sites
    {
        return Err("own nested selected exact three-site inventory differs".into());
    }
    let mut by_global = BTreeMap::new();
    for e in emissions {
        if !std::ptr::eq(e.verified(), proof.pure()) || !std::ptr::eq(e.graph(), proof.graph()) {
            return Err("own nested selected different borrowed original pure proof".into());
        }
        let root = catalog
            .roots()
            .iter()
            .find(|r| r.global == e.site().callee)
            .ok_or("own nested unexpected selected root")?;
        verify_root(e, root)?;
        if let Some(previous) = by_global.insert(root.global, e)
            && !same_root(previous, e)
        {
            return Err("own nested repeated original score emission differs".into());
        }
    }
    let mut p = Projection {
        text: vec![],
        defs: vec![],
        calls: vec![],
        sites,
        expected: catalog.ordinary_expected(),
    };
    for root in catalog.roots() {
        let e = by_global
            .get(&root.global)
            .ok_or("own nested missing selected root emission")?;
        let wrapper = e.wrapper();
        let [call] = wrapper.call_sites() else {
            return Err("own nested missing selected actual wrapper call".into());
        };
        let start = p.text.len();
        p.text.extend_from_slice(wrapper.bytes());
        p.defs.push(Definition {
            id: root.wrapper,
            start,
            end: p.text.len(),
            signature: root.signature.clone(),
            export: true,
        });
        p.calls.push(ObjectCall {
            caller: root.wrapper,
            block: 0,
            statement: 0,
            callee: root.mir,
            opcode_offset: start + call.opcode_offset,
            next_offset: start + call.return_offset,
            signature: root.signature.clone(),
        });
        let start = p.text.len();
        p.text.extend_from_slice(e.functions()[0].bytes());
        p.defs.push(Definition {
            id: root.mir,
            start,
            end: p.text.len(),
            signature: root.signature.clone(),
            export: false,
        });
    }
    if by_global.len() != 2 {
        return Err("own nested exactly two distinct selected roots required".into());
    }
    Ok(p)
}
#[derive(Debug)]
pub(super) struct Candidate<'r, 'p, 'g> {
    proof: &'r VerifiedCanonicalResource<'p, 'g>,
    emissions: Vec<CompanionEmission<'p, 'g>>,
    projection: Projection,
    object: RelocObject,
}
impl<'r, 'p, 'g> Candidate<'r, 'p, 'g> {
    pub(super) fn build(proof: &'r VerifiedCanonicalResource<'p, 'g>) -> Result<Self, String> {
        let emissions = emit_sites(proof)?;
        let projection = project(proof, &emissions)?;
        let object = Catalog::prepare(proof)?.pending_companion_object(
            &projection.text,
            &projection.defs,
            &projection.calls,
        )?;
        let c = Self {
            proof,
            emissions,
            projection,
            object,
        };
        c.check(proof)?;
        Ok(c)
    }
    pub(super) fn check(&self, proof: &VerifiedCanonicalResource<'_, '_>) -> Result<(), String> {
        if !std::ptr::eq(self.proof, proof) {
            return Err("own nested selected different retained resource proof".into());
        }
        let fresh = emit_sites(self.proof)?;
        if fresh.len() != self.emissions.len()
            || fresh
                .iter()
                .zip(&self.emissions)
                .any(|(a, b)| a.site() != b.site() || !same_root(a, b))
            || project(self.proof, &fresh)? != self.projection
            || project(self.proof, &self.emissions)? != self.projection
        {
            return Err("own nested retained selected body/guard/source catalog differs".into());
        }
        self.object.check_binding(self.projection.input())?;
        let roots = Catalog::prepare(self.proof)?;
        crate::freestanding::validate_scalar_companions(
            self.object.bytes(),
            &roots
                .roots()
                .iter()
                .map(|r| r.symbol.clone())
                .collect::<Vec<_>>(),
        )
    }
    pub(super) fn emissions(&self) -> &[CompanionEmission<'p, 'g>] {
        &self.emissions
    }
    pub(super) fn object(&self) -> &[u8] {
        self.object.bytes()
    }
    pub(super) fn expected(&self) -> &BTreeMap<String, Vec<String>> {
        &self.projection.expected
    }
    /// A later actual resource candidate owns the caller and each direct
    /// pure-site binding; this only verifies original ordinary text/rel32.
    /// No linked machine image is constructed or executed here.
    pub(super) fn bind_linked_image(
        &self,
        proof: &VerifiedCanonicalResource<'_, '_>,
        image: &[u8],
    ) -> Result<(), String> {
        self.check(proof)?;
        let globals: BTreeSet<_> = Catalog::prepare(self.proof)?
            .roots()
            .iter()
            .map(|r| r.symbol.clone())
            .collect();
        crate::closed_resource_fixture::bind_ordinary_functions(
            self.object(),
            image,
            self.expected(),
            &globals,
        )
    }
}

#[test]
fn actual_nested_selected_union_retains_three_sites_and_two_exact_wrappers() {
    let graph =
        rable_mir::canonical_program::lower_source(crate::canonical_mixed_native::NESTED_SOURCE)
            .unwrap();
    let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
    let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    let c = Candidate::build(&proof).unwrap();
    c.check(&proof).unwrap();
    assert_eq!(
        c.emissions()
            .iter()
            .map(|e| (e.site().caller, e.site().callee, e.selected()))
            .collect::<Vec<_>>(),
        [(1, 0, 0), (1, 2, 1), (4, 0, 0)]
    );
    assert!(same_root(&c.emissions()[0], &c.emissions()[2]));
    assert_ne!(c.emissions()[0].site(), c.emissions()[2].site());
    assert!(!same_root(&c.emissions()[0], &c.emissions()[1]));
    assert_eq!(
        c.projection.defs.iter().map(|d| d.id).collect::<Vec<_>>(),
        [62, 0, 63, 1]
    );
    assert_eq!(c.projection.calls.len(), 2);
    assert_eq!(
        c.expected(),
        &[
            ("rable_entry_scalar_0".into(), vec!["rable_fn_0".into()]),
            ("rable_fn_0".into(), vec![]),
            ("rable_entry_scalar_2".into(), vec!["rable_fn_1".into()]),
            ("rable_fn_1".into(), vec![])
        ]
        .into()
    );
    assert_eq!(c.object(), Candidate::build(&proof).unwrap().object());
    assert!(c.bind_linked_image(&proof, c.object()).is_err());
    let duplicate = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    assert!(c.check(&duplicate).is_err());
    let mut wrong = c.projection.calls.clone();
    wrong[1].callee = 0;
    assert!(
        c.object
            .check_binding(RelocText {
                calls: &wrong,
                ..c.projection.input()
            })
            .is_err()
    );
    let mut changed = c.projection.defs.clone();
    changed[0].id = 63;
    assert!(
        c.object
            .check_binding(RelocText {
                definitions: &changed,
                ..c.projection.input()
            })
            .is_err()
    );
    // Equal root bytes alone cannot substitute a different original caller.
    let mut wrong_sites = emit_sites(&proof).unwrap();
    wrong_sites.swap(0, 2);
    assert!(project(&proof, &wrong_sites).is_err());
    let wrong_pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
    let wrong_proof =
        rable_logic::canonical_resource::verify_canonical_resource(&wrong_pure).unwrap();
    let wrong_sites = emit_sites(&wrong_proof).unwrap();
    assert!(project(&proof, &wrong_sites).is_err());
}
