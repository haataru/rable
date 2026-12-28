//! Independent model-only actual typed Pop/Replace acceptance. Exact original
//! source, unchanged existing mutation runtime and observer, no physical run.
use super::{
    typed_mutation_reloc::TypedMutationObject,
    typed_resource_abi::{TypedProfile, TypedResourceAbi},
    typed_vector_validate::Retained,
};
use crate::composed_typed_compare::compare_mixed_all;
use rable_logic::{
    TypedMutationProfile, prepare_composed_mutation_graph,
    prepare_composed_mutation_machine_layout, verify_sequence_module,
};
use rable_semantics::{
    ComposedMutationObservation, ResourceFixtureAllocation as A, TypedMutationExitKind as K,
    TypedMutationMarkerOutcome as O, TypedMutationPrimitive as P, TypedMutationSite,
    model_closed_composed_mutation_elf,
};
const SOURCE: &str = include_str!("../../../../examples/closed-typed-sequence/composed-mixed.rb");
const FUEL: u64 = 5_000_000;
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("own O0 typed mutation actual model: {s}")
}
fn status(s: &[A]) -> R<(u8, usize)> {
    match s {
        [A::Denied, ..] if s.len() <= 3 => Ok((17, 1)),
        [A::Available, A::Denied, ..] if s.len() <= 3 => Ok((19, 2)),
        [A::Available, A::Available, _] => Ok((41, 3)),
        _ => Err(err("literal mutation schedule not complete")),
    }
}
/// Independent literal old value, new value, nominal peer and transfer
/// chronology, separate from the proof/reference/machine comparator.
fn literal(s: &[A], actual: &ComposedMutationObservation) -> R<()> {
    let (result, consumed) = status(s)?;
    if actual.ordinary.elf.exit != result
        || actual.ordinary.elf.exit_arg != u64::from(result)
        || actual.ordinary.allocations_consumed != consumed
        || actual.ordinary.unused_allocations != s.len() - consumed
    {
        return Err(err("literal exit/response consumption differs"));
    }
    if result != 41 {
        return if actual.mutations.is_empty() {
            Ok(())
        } else {
            Err(err("mutation executed after denied initial growth"))
        };
    }
    let [none, replace, pop] = actual.mutations.as_slice() else {
        return Err(err("literal Some/None chronology differs"));
    };
    let old = [1, 0, 128, 173];
    let new = [0, 255, 127, 41];
    let peer_bytes = [1, 0, 128, 42];
    let capacity = if s[2] == A::Available { 8 } else { 4 };
    let id = none
        .primitives
        .first()
        .ok_or_else(|| err("selected original owner missing"))?
        .owner_id;
    let peer = none
        .owners
        .iter()
        .find(|o| o.id != id)
        .ok_or_else(|| err("nominal peer missing"))?;
    let selected = none
        .owners
        .iter()
        .find(|o| o.id == id)
        .ok_or_else(|| err("selected original nominal binding absent"))?;
    if peer.activation != 0
        || none.activation != 1
        || replace.activation != 1
        || pop.activation != 0
        || none.site.outcome != O::None
        || replace.site.outcome != O::Some
        || pop.site.outcome != O::Some
        || selected.shape == peer.shape
        || selected.stride != 4
        || peer.stride != 4
        || none.primitives.len() != 2
        || !matches!(
            none.site.site,
            TypedMutationSite::Exit {
                kind: K::Replace,
                ..
            }
        )
        || !matches!(
            replace.site.site,
            TypedMutationSite::Exit {
                kind: K::Replace,
                ..
            }
        )
        || !matches!(pop.site.site, TypedMutationSite::Exit { kind: K::Pop, .. })
    {
        return Err(err("literal nominal identity/activation/edge differs"));
    }
    for (boundary, expected_bytes, expected_old) in [
        (none, old.as_slice(), None),
        (replace, new.as_slice(), Some(old)),
        (pop, &[][..], Some(new)),
    ] {
        let owner = boundary
            .owners
            .iter()
            .find(|o| o.id == id)
            .ok_or_else(|| err("transferred owner absent"))?;
        let h = boundary
            .live
            .iter()
            .find(|h| h.id == id)
            .ok_or_else(|| err("selected storage absent"))?;
        let peer_h = boundary
            .live
            .iter()
            .find(|h| h.id == peer.id)
            .ok_or_else(|| err("peer storage absent"))?;
        if owner.activation != boundary.activation
            || owner.function != boundary.function
            || owner.shape != selected.shape
            || owner.stride != 4
            || !boundary.owners.contains(peer)
            || boundary.owners.len() != 2
            || boundary.live.len() != 2
            || h.bytes != expected_bytes
            || h.capacity != capacity
            || peer_h.bytes != peer_bytes
            || peer_h.capacity != 4
            || boundary.primitives.iter().any(|p| p.owner_id != id)
        {
            return Err(err(
                "literal old/new storage, capacity or unchanged peer differs",
            ));
        }
        let reads = boundary
            .primitives
            .iter()
            .filter(|p| p.site.primitive == P::Read)
            .map(|p| p.result)
            .collect::<Vec<_>>();
        let writes = boundary
            .copies
            .iter()
            .filter(|c| {
                c.activation == boundary.activation && c.copy.freshly_written.iter().any(|b| *b)
            })
            .collect::<Vec<_>>();
        match expected_old {
            None if reads.is_empty() && writes.is_empty() => {}
            Some(v)
                if reads == v.map(i64::from)
                    && writes.len() == 1
                    && writes[0].copy.shape == selected.shape
                    && writes[0].copy.bytes == v
                    && writes[0].copy.freshly_written == [true; 4] => {}
            _ => {
                return Err(err(
                    "literal old-result Copy, or no destination write on None, differs",
                ));
            }
        }
    }
    Ok(())
}
#[test]
fn actual_own_typed_mutation_all_full_and_short_histories_no_launch() {
    use rable_mir::owned_sequence as ir;
    let source = ir::lower_module(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
    let proof = verify_sequence_module(&source).unwrap();
    let graph = prepare_composed_mutation_graph(&proof).unwrap();
    let plan = prepare_composed_mutation_machine_layout(&graph).unwrap();
    assert_eq!(plan.max_growth_responses(), 3);
    assert_eq!(plan.capacity_limit(), 64);
    let abi = TypedResourceAbi::new(TypedProfile::Mutation(&plan)).unwrap();
    let candidate = TypedMutationObject::build(&abi).unwrap();
    let runtime =
        crate::typed_mutation_fixture::compile_mutation_runtime(TypedMutationProfile::Mixed)
            .unwrap();
    candidate.validate_fixed_runtime(&runtime).unwrap();
    let retained = Retained::link(candidate.object(), &runtime).unwrap();
    candidate.bind_linked_image(&retained.bytes).unwrap();
    let desc = candidate.descriptor();
    let observe = |s: &[A]| -> R<ComposedMutationObservation> {
        retained.check()?;
        let result = model_closed_composed_mutation_elf(&retained.bytes, FUEL, desc, s);
        retained.check()?;
        result
    };
    let mut histories = 0;
    let facts = compare_mixed_all(&plan, desc, |s| {
        histories += 1;
        let actual = observe(s)?;
        literal(s, &actual)?;
        Ok(actual)
    })
    .unwrap();
    assert_eq!(histories, 15);
    assert_eq!(facts.len(), 8);
    assert!(facts.iter().any(|f| f.status == 41));
    assert!(facts.iter().any(|f| f.status == 17));
    assert!(facts.iter().any(|f| f.status == 19));
    let normal = [A::Available; 3];
    let original = observe(&normal).unwrap();
    assert_eq!(original.ordinary.elf.exit, 41);
    // Same exact final status, wrong nominal binding or old Copy or unchanged
    // peer. Negative trace mutation alone, no generated process or disk write.
    for what in 0..3 {
        let mut bad = original.clone();
        let replace = &mut bad.mutations[1];
        match what {
            0 => {
                let old = replace
                    .copies
                    .iter_mut()
                    .find(|c| c.copy.freshly_written.iter().all(|b| *b))
                    .unwrap();
                assert_eq!(old.copy.bytes, [1, 0, 128, 173]);
                old.copy.bytes[2] ^= 1;
            }
            1 => {
                let id = replace.primitives[0].owner_id;
                let peer = replace.live.iter_mut().find(|h| h.id != id).unwrap();
                assert_eq!(peer.bytes, [1, 0, 128, 42]);
                peer.bytes[2] ^= 1;
            }
            2 => {
                let id = replace.primitives[0].owner_id;
                let peer = replace.owners.iter().find(|o| o.id != id).unwrap().shape;
                replace
                    .owners
                    .iter_mut()
                    .find(|o| o.id == id)
                    .unwrap()
                    .shape = peer;
            }
            _ => unreachable!(),
        }
        assert_eq!(bad.ordinary.elf.exit, 41);
        assert!(
            compare_mixed_all(&plan, desc, |s| if s == normal {
                Ok(bad.clone())
            } else {
                observe(s)
            })
            .is_err()
        );
    }
    retained.check().unwrap();
    eprintln!(
        "own O0 typed mutation actual linked {} bytes, all {} histories, normal/denied exits41/17/19; old/peer/nominal trace mismatches rejected",
        retained.bytes.len(),
        histories
    );
}
