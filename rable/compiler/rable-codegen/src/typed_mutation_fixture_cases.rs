//! Exact literal fixtures and independent application expectations for the
//! private mutation regression. The reusable comparator has no literal
//! fixture knowledge; it checks source, byte and decoded observations only.
use super::compare::{
    CompareFailure, check_descriptor, compare_all, compare_case, require, require_eq,
};
use super::prepare_mutation_fixture;
use rable_logic::{
    PreparedTypedMutationMachineLayout, prepare_byte_pop_graph, prepare_byte_replace_graph,
    prepare_typed_pop_machine_layout, prepare_typed_replace_machine_layout, verify_sequence_module,
};
use rable_mir::owned_sequence as ir;
use rable_semantics::{
    ResourceFixtureAllocation as A, TypedMutationFixtureFrame, TypedMutationMarkerOutcome as O,
    TypedMutationObservation, TypedMutationPrimitive as P, TypedMutationSite as S,
};
use std::collections::BTreeSet;
type R<T> = Result<T, String>;

pub(super) const POP: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==17 || result==73}
{
 let mut values:Vec<i16>=vec_empty::<i16>();
 let mut peer:Vec<u8>=vec_empty::<u8>();
 match vec_try_pop(&mut values){Option::<i16>::Some(impossible)=>{vec_drop(peer);vec_drop(values);return 99;},Option::<i16>::None=>{},}
 let ready:bool=vec_try_reserve(&mut values,2);
 if ready {} else {vec_drop(peer);vec_drop(values);return 17;}
 let a:bool=vec_try_push(&mut values,-32768);let b:bool=vec_try_push(&mut values,32767);
 let peer_ready:bool=vec_try_reserve(&mut peer,1);
 if peer_ready {let put:bool=vec_try_push(&mut peer,173);} else {}
 let full:bool=vec_try_push(&mut values,-1);
 let mut moved:Vec<i16>=values;
 let grew:bool=vec_try_reserve(&mut moved,3);
 match vec_try_pop(&mut moved){Option::<i16>::Some(first)=>{},Option::<i16>::None=>{vec_drop(peer);vec_drop(moved);return 99;},}
 let reused:bool=vec_try_push(&mut moved,-1);
 match vec_try_pop(&mut moved){Option::<i16>::Some(second)=>{},Option::<i16>::None=>{vec_drop(peer);vec_drop(moved);return 99;},}
 match vec_try_pop(&mut moved){Option::<i16>::Some(third)=>{},Option::<i16>::None=>{vec_drop(peer);vec_drop(moved);return 99;},}
 match vec_try_pop(&mut moved){Option::<i16>::Some(unexpected)=>{vec_drop(peer);vec_drop(moved);return 99;},Option::<i16>::None=>{},}
 let small:bool=vec_try_reserve(&mut moved,1);
 let reused_again:bool=vec_try_push(&mut moved,0);
 match vec_try_pop(&mut moved){Option::<i16>::Some(zero)=>{},Option::<i16>::None=>{vec_drop(peer);vec_drop(moved);return 99;},}
 vec_drop(moved);vec_drop(peer);return 73;
}
"#;

pub(super) const REPLACE: &str = r#"
struct Packet {reading:i16,present:bool,code:u8}
struct Peer {reading:i16,present:bool,code:u8}
#[verified] fn main()->u8 effects [Alloc] ensures{result==17 || result==42}
{
 let mut values:Vec<Packet>=vec_empty::<Packet>();
 let mut peer:Vec<Peer>=vec_empty::<Peer>();
 let first:Packet=new Packet{reading:-32768,present:true,code:42};
 let second:Packet=new Packet{reading:32767,present:false,code:17};
 let third:Packet=new Packet{reading:-1,present:true,code:173};
 match vec_try_replace(&mut values,18446744073709551615,third){Option::<Packet>::Some(impossible)=>{vec_drop(peer);vec_drop(values);return 99;},Option::<Packet>::None=>{},}
 let ready:bool=vec_try_reserve(&mut values,2);
 if ready {} else {vec_drop(peer);vec_drop(values);return 17;}
 let added:bool=vec_try_push(&mut values,first);
 match vec_try_replace(&mut values,1,second){Option::<Packet>::Some(spare)=>{vec_drop(peer);vec_drop(values);return 99;},Option::<Packet>::None=>{},}
 let second_added:bool=vec_try_push(&mut values,second);
 let peer_ready:bool=vec_try_reserve(&mut peer,1);
 if peer_ready {let item:Peer=new Peer{reading:-32768,present:true,code:42};let put:bool=vec_try_push(&mut peer,item);} else {}
 let mut moved:Vec<Packet>=values;
 let grew:bool=vec_try_reserve(&mut moved,3);
 match vec_try_replace(&mut moved,18446744073709551615,third){Option::<Packet>::Some(wrapped)=>{vec_drop(peer);vec_drop(moved);return 99;},Option::<Packet>::None=>{},}
 match vec_try_replace(&mut moved,1,third){Option::<Packet>::Some(old_second)=>{},Option::<Packet>::None=>{vec_drop(peer);vec_drop(moved);return 99;},}
 match vec_try_replace(&mut moved,1,first){Option::<Packet>::Some(old_third)=>{},Option::<Packet>::None=>{vec_drop(peer);vec_drop(moved);return 99;},}
 match vec_try_replace(&mut moved,0,second){Option::<Packet>::Some(old_first)=>{let code:u8=old_first.code;vec_drop(moved);vec_drop(peer);return code;},Option::<Packet>::None=>{vec_drop(peer);vec_drop(moved);return 99;},}
}
"#;

pub(super) fn proof(source: &str) -> rable_logic::VerifiedSequenceModule {
    let source = ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
    verify_sequence_module(&source).unwrap()
}

// Literal oracle separate from source and byte evaluator: every Some payload
// is the bytes present before actual mutation (not new value, not zero fill).
fn literal(schedule: &[A], actual: &TypedMutationObservation, pop: bool) -> R<()> {
    let selected = actual
        .boundaries
        .iter()
        .filter(|b| matches!(b.site.site, S::Exit { .. }))
        .collect::<Vec<_>>();
    let denied = *schedule
        .first()
        .ok_or("literal mutation history incomplete")?
        == A::Denied;
    require!(schedule.len() <= 3 && (denied || schedule.len() == 3));
    require_eq!(
        actual.elf.exit,
        if denied {
            17
        } else if pop {
            73
        } else {
            42
        }
    );
    require_eq!(actual.allocations_consumed, if denied { 1 } else { 3 });
    require_eq!(
        actual.unused_allocations,
        schedule.len() - actual.allocations_consumed
    );
    let outcomes = selected.iter().map(|b| b.site.outcome).collect::<Vec<_>>();
    if denied {
        require_eq!(outcomes, [O::None]);
    } else if pop {
        require_eq!(
            outcomes,
            [O::None, O::Some, O::Some, O::Some, O::None, O::Some]
        );
    } else {
        require_eq!(
            outcomes,
            [O::None, O::None, O::None, O::Some, O::Some, O::Some]
        );
    }
    let mut before = 0;
    let mut old_values = Vec::new();
    for boundary in &actual.boundaries {
        let issued = actual
            .events
            .get(before..boundary.primitive_count)
            .ok_or("literal mutation primitive range differs")?;
        before = boundary.primitive_count;
        if let S::Exit { .. } = boundary.site.site {
            if boundary.site.outcome == O::None {
                require_eq!(
                    issued.iter().map(|e| e.site.primitive).collect::<Vec<_>>(),
                    [P::Cap, P::Len]
                );
                require!(
                    boundary
                        .copies
                        .iter()
                        .all(|c| c.freshly_written.iter().all(|fresh| !*fresh))
                );
            } else {
                let fresh = boundary
                    .copies
                    .iter()
                    .filter(|c| c.freshly_written.iter().all(|b| *b))
                    .collect::<Vec<_>>();
                require_eq!(fresh.len(), 1);
                old_values.push(fresh[0].bytes.clone());
            }
        }
    }
    let expected = if denied {
        vec![]
    } else if pop {
        vec![vec![255, 127], vec![255, 255], vec![0, 128], vec![0, 0]]
    } else {
        vec![
            vec![255, 127, 0, 17],
            vec![255, 255, 1, 173],
            vec![0, 128, 1, 42],
        ]
    };
    require_eq!(old_values, expected);
    // Exact retired backing, including peer distinct identity and nominal role.
    let releases = actual
        .events
        .iter()
        .filter(|e| e.site.primitive == P::Release)
        .collect::<Vec<_>>();
    require_eq!(releases.len(), 2);
    for e in releases {
        let map = e
            .before
            .iter()
            .find(|map| map.id == e.owner_id)
            .ok_or("literal release lacks exact backing")?;
        if e.owner_id == 1 {
            let width = if pop { 2 } else { 4 };
            require_eq!(
                map.capacity,
                if denied {
                    0
                } else if schedule[2] == A::Available {
                    3 * width
                } else {
                    2 * width
                }
            );
            require_eq!(
                map.bytes,
                if denied || pop {
                    vec![]
                } else {
                    vec![255, 127, 0, 17, 0, 128, 1, 42]
                }
            );
        } else {
            require_eq!(e.owner_id, 2);
            let available = !denied && schedule[1] == A::Available;
            require_eq!(
                map.capacity,
                if available {
                    if pop { 1 } else { 4 }
                } else {
                    0
                }
            );
            require_eq!(
                map.bytes,
                if !available {
                    vec![]
                } else if pop {
                    vec![173]
                } else {
                    vec![0, 128, 1, 42]
                }
            );
            let peer_shape = e
                .owners_before
                .iter()
                .find(|o| o.id == 2)
                .ok_or("literal peer owner absent")?
                .shape;
            let value_shape = actual
                .events
                .iter()
                .find(|e| e.owner_id == 1 && e.site.primitive == P::Release)
                .ok_or("literal value release absent")?
                .owners_before
                .iter()
                .find(|o| o.id == 1)
                .ok_or("literal value owner absent")?
                .shape;
            require!(peer_shape != value_shape);
        }
    }
    Ok(())
}

fn check_fixture(plan: &PreparedTypedMutationMachineLayout<'_>, pop: bool) {
    let fixture = prepare_mutation_fixture(plan).unwrap();
    assert_eq!(plan.max_growth_responses(), 3);
    let coverage = compare_all(plan, &fixture.frame, |schedule| {
        let observed = fixture.observe(schedule)?;
        // compare_all also observes shorter completed prefixes. Missing replies
        // reject before a literal completion can be asserted.
        literal(schedule, &observed, pop)?;
        Ok(observed)
    })
    .unwrap();
    assert_eq!(coverage.full.len(), 8);
    assert_eq!(
        (coverage.shorter_complete, coverage.shorter_incomplete),
        (3, 4)
    );
    for row in coverage.full {
        assert_eq!(
            row.status,
            if row.schedule[0] == A::Denied {
                17
            } else if pop {
                73
            } else {
                42
            }
        );
        assert_eq!(
            row.consumed,
            if row.schedule[0] == A::Denied { 1 } else { 3 }
        );
    }
    assert!(fixture.observe(&[A::Available; 4]).is_err());
    let mut called = false;
    assert!(matches!(
        compare_case(plan, &fixture.frame, &[], |_| {
            called = true;
            Err("not usable".into())
        }),
        Err(CompareFailure::Incomplete { consumed: 0 })
    ));
    assert!(!called);
    assert!(matches!(
        compare_case(plan, &fixture.frame, &[A::Available; 4], |_| {
            called = true;
            Err("not usable".into())
        }),
        Err(CompareFailure::OutsideSchedule)
    ));
    assert!(!called);
    assert!(matches!(
        compare_all(plan, &fixture.frame, |schedule| {
            if schedule.is_empty() {
                Err("model instruction budget exhausted (inconclusive)".into())
            } else {
                fixture.observe(schedule)
            }
        }),
        Err(CompareFailure::DecoderExhaustionMismatch(_))
    ));
    // Actual captured byte/descriptor binding: observer must decline altered
    // static identity, role or result marker rather than reinterpret the ELF.
    let schedule = [A::Available; 3];
    let observe = |frame: &TypedMutationFixtureFrame| {
        rable_semantics::model_closed_typed_mutation_elf(
            &fixture.bytes,
            5_000_000,
            frame,
            &schedule,
        )
    };
    let mut wrong = fixture.frame.clone();
    let marker = wrong
        .markers
        .iter_mut()
        .find(|m| m.outcome == O::Some)
        .unwrap();
    marker.value = 0;
    assert!(observe(&wrong).is_err());
    assert!(matches!(
        compare_case(plan, &wrong, &schedule, |_| {
            called = true;
            Err("not usable".into())
        }),
        Err(CompareFailure::Descriptor(_))
    ));
    assert!(!called);
    let mut wrong = fixture.frame.clone();
    let owner = wrong.owners[0].local;
    wrong.owners[1].local = owner;
    assert!(observe(&wrong).is_err());
    let mut wrong = fixture.frame.clone();
    let selected = wrong
        .calls
        .iter_mut()
        .find(|c| matches!(c.primitive, P::Write | P::TruncateTail))
        .unwrap();
    selected.ordinal = selected.ordinal.wrapping_add(1);
    assert!(observe(&wrong).is_err());
    // Independent comparator must reject forged decoded second ABI argument
    // even if all other state, exits and markers remain genuine.
    let good = fixture.observe(&schedule).unwrap();
    let mut wrong_old_payload = good.clone();
    let old = wrong_old_payload
        .boundaries
        .iter_mut()
        .find(|boundary| boundary.site.outcome == O::Some)
        .unwrap()
        .copies
        .iter_mut()
        .find(|copy| copy.freshly_written.iter().all(|fresh| *fresh))
        .unwrap();
    old.bytes[0] ^= 1;
    assert!(matches!(
        compare_case(plan, &fixture.frame, &schedule, |_| Ok(
            wrong_old_payload.clone()
        )),
        Err(CompareFailure::Mismatch(_))
    ));
    let mut forged = good;
    forged
        .events
        .iter_mut()
        .find(|e| matches!(e.site.primitive, P::Write | P::TruncateTail))
        .unwrap()
        .second_argument = Some(999);
    assert!(compare_case(plan, &fixture.frame, &schedule, |_| Ok(forged.clone())).is_err());
}
#[test]
fn signed_scalar_pop_all_histories_and_exact_tail_reuse() {
    let proof = proof(POP);
    let graph = prepare_byte_pop_graph(&proof).unwrap();
    let plan = prepare_typed_pop_machine_layout(&graph).unwrap();
    check_fixture(&plan, true);
}
#[test]
fn nominal_replace_all_histories_and_u64_max_none_exact_old_payloads() {
    let proof = proof(REPLACE);
    let graph = prepare_byte_replace_graph(&proof).unwrap();
    let plan = prepare_typed_replace_machine_layout(&graph).unwrap();
    check_fixture(&plan, false);
}

#[path = "typed_mutation_fixture_native.rs"]
mod native;

pub(super) const MIXED: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==17 || result==41}
{
 let mut codes:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut codes,1);
 if ready {} else {vec_drop(codes);return 17;}
 let added:bool=vec_try_push(&mut codes,93);
 match vec_try_replace(&mut codes,18446744073709551615,17) {
  Option::<u8>::Some(unexpected)=>{vec_drop(codes);return 99;},
  Option::<u8>::None=>{},
 }
 match vec_try_replace(&mut codes,0,41) {
  Option::<u8>::Some(previous)=>{},
  Option::<u8>::None=>{vec_drop(codes);return 99;},
 }
 match vec_try_pop(&mut codes){
  Option::<u8>::Some(code)=>{vec_drop(codes);return code;},
  Option::<u8>::None=>{vec_drop(codes);return 99;},
 }
}
"#;

#[test]
fn private_mixed_mutation_model_preserves_old_values_and_exact_history_without_launch() {
    use rable_logic::{
        TypedMutationPrimitive as Primitive, TypedMutationProfile, prepare_byte_mixed_graph,
        prepare_typed_mixed_machine_layout,
    };
    let verified = proof(MIXED);
    assert!(prepare_byte_pop_graph(&verified).is_err());
    assert!(prepare_byte_replace_graph(&verified).is_err());
    assert!(prepare_byte_mixed_graph(&proof(POP)).is_err());
    assert!(prepare_byte_mixed_graph(&proof(REPLACE)).is_err());
    // Classification now recognizes mixed; only the model-only builder may publish it.
    assert_eq!(
        super::typed_mutation_profile(&verified).unwrap(),
        Some(TypedMutationProfile::Mixed)
    );
    let graph = prepare_byte_mixed_graph(&verified).unwrap();
    let plan = prepare_typed_mixed_machine_layout(&graph).unwrap();
    assert_eq!(plan.profile(), TypedMutationProfile::Mixed);
    let required = plan.required_primitives();
    assert!(required.contains(&Primitive::Write));
    assert!(required.contains(&Primitive::TruncateTail));
    let image = prepare_mutation_fixture(&plan).unwrap();
    let coverage = compare_all(&plan, &image.frame, |schedule| image.observe(schedule)).unwrap();
    assert_eq!(coverage.full.len(), 2);
    assert_eq!(
        (coverage.shorter_complete, coverage.shorter_incomplete),
        (0, 1)
    );
    for full in &coverage.full {
        assert_eq!(full.consumed, 1);
        assert_eq!(
            full.status,
            if full.schedule == [A::Available] {
                41
            } else {
                17
            }
        );
    }
    mixed_literal(&[A::Available], &image.observe(&[A::Available]).unwrap()).unwrap();
    mixed_literal(&[A::Denied], &image.observe(&[A::Denied]).unwrap()).unwrap();
    // The image must never be published or executed by this test; the
    // comparator checks it in read-only mode on the exact retained bytes.
}

/// Independent literal oracle shared by the read-only and retained physical preflight.
fn mixed_literal(schedule: &[A], observation: &TypedMutationObservation) -> R<()> {
    require_eq!(schedule.len(), 1);
    require_eq!(observation.allocations_consumed, 1);
    require_eq!(observation.unused_allocations, 0);
    let mut previous = 0;
    let mut mutation_results = Vec::new();
    let mut old_values = Vec::new();
    let mut primitive_order = Vec::new();
    for boundary in &observation.boundaries {
        let issued = observation
            .events
            .get(previous..boundary.primitive_count)
            .ok_or("mixed mutation nonmonotone primitive range")?;
        previous = boundary.primitive_count;
        if let S::Exit { .. } = boundary.site.site {
            mutation_results.push(boundary.site.outcome);
            if boundary.site.outcome == O::Some {
                let fresh = boundary
                    .copies
                    .iter()
                    .filter(|copy| copy.freshly_written.iter().all(|fresh| *fresh))
                    .collect::<Vec<_>>();
                require_eq!(fresh.len(), 1);
                old_values.extend(fresh[0].bytes.iter().copied());
            }
            primitive_order.extend(issued.iter().filter_map(|event| {
                matches!(event.site.primitive, P::Write | P::TruncateTail)
                    .then_some(event.site.primitive)
            }));
        }
    }
    require_eq!(previous, observation.events.len());
    if schedule == [A::Available] {
        require_eq!(observation.elf.exit, 41);
        require_eq!(observation.elf.exit_arg, 41);
        require_eq!(mutation_results, [O::None, O::Some, O::Some]);
        require_eq!(old_values, [93, 41]);
        require_eq!(primitive_order, [P::Write, P::TruncateTail]);
    } else {
        require_eq!(observation.elf.exit, 17);
        require_eq!(observation.elf.exit_arg, 17);
        require!(
            mutation_results.is_empty() && old_values.is_empty() && primitive_order.is_empty()
        );
    }
    Ok(())
}

#[cfg(feature = "own-o0-typed-mutation-model")]
#[test]
fn original_one_frame_own_pop_replace_all_full_and_short_histories_no_launch() {
    use crate::o0::single_vector_caller::mutation::with_linked;
    for (source, pop, success, counts) in [
        (POP, true, 73, (9, 147, 16, 22, 520, 9)),
        (REPLACE, false, 42, (8, 131, 16, 18, 520, 8)),
    ] {
        let p = proof(source);
        with_linked(&p, |plan, own| {
            assert_eq!(plan.max_growth_responses(), 3);
            assert_eq!(own.runtime_counts(), counts);
            let coverage = compare_all(plan, own.descriptor(), |schedule| {
                let actual = own.observe(schedule)?;
                literal(schedule, &actual, pop)?;
                Ok(actual)
            })
            .map_err(|why| why.to_string())?;
            assert_eq!(coverage.full.len(), 8);
            assert_eq!(
                (coverage.shorter_complete, coverage.shorter_incomplete),
                (3, 4)
            );
            assert_eq!(
                coverage
                    .full
                    .iter()
                    .map(|h| h.status)
                    .collect::<BTreeSet<_>>(),
                BTreeSet::from([17, success])
            );
            for n in 0..3 {
                let schedule = vec![A::Available; n];
                let mut observed = false;
                assert!(
                    matches!(compare_case(plan, own.descriptor(), &schedule, |s| {
                    observed=true; own.observe(s)
                }), Err(CompareFailure::Incomplete { consumed }) if consumed==n)
                );
                assert!(!observed);
                assert!(
                    own.observe(&schedule)
                        .unwrap_err()
                        .contains("allocation schedule exhausted")
                );
            }
            assert!(
                own.observe(&[A::Available; 4])
                    .unwrap_err()
                    .contains("outside sealed bound")
            );
            own.rejection_controls();
            Ok(())
        })
        .unwrap();
    }
}

#[cfg(feature = "own-o0-typed-mutation-model")]
#[test]
fn original_one_frame_own_mutation_examples_old_value_and_no_alternative_route_no_launch() {
    use crate::o0::single_vector_caller::mutation::with_linked;
    for (source, expected) in [
        (
            include_str!("../../../examples/closed-typed-sequence/pop-status.rb"),
            93,
        ),
        (
            include_str!("../../../examples/closed-typed-sequence/replace-sample.rb"),
            137,
        ),
    ] {
        with_linked(&proof(source), |plan, own| {
            let coverage = compare_all(plan, own.descriptor(), |s| own.observe(s))
                .map_err(|why| why.to_string())?;
            assert_eq!(coverage.full.len(), 2);
            assert_eq!(
                (coverage.shorter_complete, coverage.shorter_incomplete),
                (0, 1)
            );
            assert_eq!(own.observe(&[A::Available])?.elf.exit, expected);
            let mut wrong = own.descriptor().clone();
            wrong.markers[0].value ^= 1;
            assert!(compare_case(plan, &wrong, &[A::Available], |s| own.observe(s)).is_err());
            let actual = own.observe(&[A::Available])?;
            assert!(
                compare_case(plan, own.descriptor(), &[A::Available], |_| {
                    let mut bad = actual.clone();
                    bad.boundaries[0].primitive_count = usize::MAX;
                    Ok(bad)
                })
                .is_err()
            );
            Ok(())
        })
        .unwrap();
    }
    // The original Mixed route now also has its own private linked model.
    with_linked(&proof(MIXED), |plan, own| {
        assert_eq!(plan.profile(), rable_logic::TypedMutationProfile::Mixed);
        let coverage = compare_all(plan, own.descriptor(), |schedule| {
            let actual = own.observe(schedule)?;
            mixed_literal(schedule, &actual)?;
            Ok(actual)
        })
        .map_err(|why| why.to_string())?;
        assert_eq!(coverage.full.len(), 2);
        assert_eq!(
            (coverage.shorter_complete, coverage.shorter_incomplete),
            (0, 1)
        );
        Ok(())
    })
    .unwrap();
    for source in [
        include_str!("../../../examples/closed-typed-sequence/zero-growth.rb"),
        include_str!("../../../examples/closed-typed-sequence/composed-mixed.rb"),
    ] {
        let mut called = false;
        assert!(
            with_linked(&proof(source), |_, _| {
                called = true;
                Ok(())
            })
            .is_err()
        );
        assert!(!called);
    }
}

// Distinct one-function source, with both operations on the same moved
// nominal owner and an independent same-width peer. All three growth
// responses remain original source-dependent; the fixed bounds are unchanged.
#[cfg(feature = "own-o0-typed-mutation-model")]
const MIXED_NOMINAL: &str = r#"
struct Packet {reading:i16,present:bool,code:u8}
struct Peer {reading:i16,present:bool,code:u8}
#[verified] fn main()->u8 effects [Alloc] ensures{result==17 || result==42}
{
 let mut values:Vec<Packet>=vec_empty::<Packet>();
 let mut peer:Vec<Peer>=vec_empty::<Peer>();
 let first:Packet=new Packet{reading:-32768,present:true,code:42};
 let second:Packet=new Packet{reading:32767,present:false,code:17};
 let third:Packet=new Packet{reading:-1,present:true,code:173};
 match vec_try_pop(&mut values){Option::<Packet>::Some(impossible)=>{vec_drop(peer);vec_drop(values);return 99;},Option::<Packet>::None=>{},}
 let ready:bool=vec_try_reserve(&mut values,2);
 if ready {} else {vec_drop(peer);vec_drop(values);return 17;}
 let added:bool=vec_try_push(&mut values,first);
 let second_added:bool=vec_try_push(&mut values,second);
 let peer_ready:bool=vec_try_reserve(&mut peer,1);
 if peer_ready {let item:Peer=new Peer{reading:-32768,present:true,code:42};let put:bool=vec_try_push(&mut peer,item);} else {}
 let mut moved:Vec<Packet>=values;
 let grew:bool=vec_try_reserve(&mut moved,3);
 match vec_try_replace(&mut moved,18446744073709551615,third){Option::<Packet>::Some(wrapped)=>{vec_drop(peer);vec_drop(moved);return 99;},Option::<Packet>::None=>{},}
 match vec_try_replace(&mut moved,1,third){Option::<Packet>::Some(old_second)=>{},Option::<Packet>::None=>{vec_drop(peer);vec_drop(moved);return 99;},}
 match vec_try_replace(&mut moved,1,first){Option::<Packet>::Some(old_third)=>{},Option::<Packet>::None=>{vec_drop(peer);vec_drop(moved);return 99;},}
 match vec_try_replace(&mut moved,0,second){Option::<Packet>::Some(old_first)=>{},Option::<Packet>::None=>{vec_drop(peer);vec_drop(moved);return 99;},}
 match vec_try_pop(&mut moved){Option::<Packet>::Some(tail)=>{let code:u8=tail.code;vec_drop(moved);vec_drop(peer);return code;},Option::<Packet>::None=>{vec_drop(peer);vec_drop(moved);return 99;},}
}
"#;

#[cfg(feature = "own-o0-typed-mutation-model")]
fn mixed_nominal_literal(schedule: &[A], actual: &TypedMutationObservation) -> R<()> {
    let denied = schedule.first().ok_or("missing first response")? == &A::Denied;
    require!(schedule.len() <= 3 && (denied || schedule.len() == 3));
    require_eq!(actual.elf.exit_arg, if denied { 17 } else { 42 });
    require_eq!(actual.allocations_consumed, if denied { 1 } else { 3 });
    require_eq!(
        actual.unused_allocations,
        schedule.len() - actual.allocations_consumed
    );
    let mut previous = 0;
    let mut outcomes = Vec::new();
    let mut old = Vec::new();
    let mut changes = Vec::new();
    for b in &actual.boundaries {
        let issued = actual
            .events
            .get(previous..b.primitive_count)
            .ok_or("mixed nominal primitive range")?;
        previous = b.primitive_count;
        if let S::Exit { .. } = b.site.site {
            outcomes.push(b.site.outcome);
            if b.site.outcome == O::None {
                require_eq!(
                    issued.iter().map(|e| e.site.primitive).collect::<Vec<_>>(),
                    [P::Cap, P::Len]
                );
                require!(
                    b.copies
                        .iter()
                        .all(|c| c.freshly_written.iter().all(|f| !*f))
                );
            } else {
                let fresh = b
                    .copies
                    .iter()
                    .filter(|c| c.freshly_written.iter().all(|f| *f))
                    .collect::<Vec<_>>();
                require_eq!(fresh.len(), 1);
                old.push(fresh[0].bytes.clone());
                changes.push(
                    issued
                        .iter()
                        .filter_map(|e| {
                            matches!(e.site.primitive, P::Write | P::TruncateTail)
                                .then_some(e.site.primitive)
                        })
                        .collect::<Vec<_>>(),
                );
            }
        }
    }
    require_eq!(previous, actual.events.len());
    if denied {
        require_eq!(outcomes, [O::None]);
        require!(old.is_empty() && changes.is_empty());
    } else {
        require_eq!(
            outcomes,
            [O::None, O::None, O::Some, O::Some, O::Some, O::Some]
        );
        require_eq!(
            old,
            [
                vec![255, 127, 0, 17],
                vec![255, 255, 1, 173],
                vec![0, 128, 1, 42],
                vec![0, 128, 1, 42]
            ]
        );
        require_eq!(
            changes,
            [
                vec![P::Write; 4],
                vec![P::Write; 4],
                vec![P::Write; 4],
                vec![P::TruncateTail]
            ]
        );
    }
    let releases = actual
        .events
        .iter()
        .filter(|e| e.site.primitive == P::Release)
        .collect::<Vec<_>>();
    require_eq!(releases.len(), 2);
    for e in releases {
        let backing = e
            .before
            .iter()
            .find(|map| map.id == e.owner_id)
            .ok_or("missing retired owner")?;
        if e.owner_id == 1 {
            require_eq!(
                backing.capacity,
                if denied {
                    0
                } else if schedule[2] == A::Available {
                    12
                } else {
                    8
                }
            );
            require_eq!(
                backing.bytes,
                if denied {
                    vec![]
                } else {
                    vec![255, 127, 0, 17]
                }
            );
        } else {
            require_eq!(e.owner_id, 2);
            let available = !denied && schedule[1] == A::Available;
            require_eq!(backing.capacity, if available { 4 } else { 0 });
            require_eq!(
                backing.bytes,
                if available {
                    vec![0, 128, 1, 42]
                } else {
                    vec![]
                }
            );
        }
    }
    Ok(())
}

#[cfg(feature = "own-o0-typed-mutation-model")]
#[test]
fn original_one_frame_own_mixed_same_owner_exact_histories_and_mutations_no_launch() {
    use crate::o0::single_vector_caller::mutation::with_linked;
    use rable_logic::TypedMutationProfile;
    assert_eq!(
        MIXED.trim(),
        include_str!("../../../examples/closed-typed-sequence/mixed-status.rb").trim()
    );
    for (source, k) in [(MIXED, 1), (MIXED_NOMINAL, 3)] {
        let p = proof(source);
        with_linked(&p, |plan, own| {
            assert_eq!(plan.profile(), TypedMutationProfile::Mixed);
            assert_eq!(plan.max_growth_responses(), k);
            assert_eq!(own.runtime_counts(), (9,147,16,22,520,9));
            let oracle = if k == 1 { mixed_literal } else { mixed_nominal_literal };
            let coverage = compare_all(plan, own.descriptor(), |s| {
                let a = own.observe(s)?;
                oracle(s, &a)?;
                Ok(a)
            }).map_err(|why| why.to_string())?;
            assert_eq!(coverage.full.len(), 1 << k);
            assert_eq!((coverage.shorter_complete, coverage.shorter_incomplete), if k == 1 {(0,1)} else {(3,4)});
            let schedule = vec![A::Available; k];
            let actual = own.observe(&schedule)?;
            assert_eq!(actual, own.observe(&schedule)?);
            for n in 0..k {
                let short = &schedule[..n];
                assert!(matches!(compare_case(plan, own.descriptor(), short, |_| panic!("incomplete must reject before callback")), Err(CompareFailure::Incomplete { consumed }) if consumed == n));
                assert!(own.observe(short).unwrap_err().contains("allocation schedule exhausted"));
            }
            assert!(own.observe(&vec![A::Available; k+1]).unwrap_err().contains("outside sealed bound"));
            let mut wrong = own.descriptor().clone();
            wrong.markers[0].value ^= 1;
            assert!(compare_case(plan, &wrong, &schedule, |s| own.observe(s)).is_err());
            // Same final value, changed actual old copy or primitive chronology.
            assert!(compare_case(plan, own.descriptor(), &schedule, |_| {
                let mut bad = actual.clone();
                let b = bad.boundaries.iter_mut().find(|b| matches!(b.site.site, S::Exit { .. }) && b.site.outcome == O::Some).unwrap();
                let c = b.copies.iter_mut().find(|c| c.freshly_written.iter().all(|f| *f)).unwrap();
                c.bytes[0] ^= 1;
                Ok(bad)
            }).is_err());
            assert!(compare_case(plan, own.descriptor(), &schedule, |_| {
                let mut bad = actual.clone();
                bad.boundaries[0].primitive_count = usize::MAX;
                Ok(bad)
            }).is_err());
            own.rejection_controls();
            Ok(())
        }).unwrap();
    }
}

#[cfg(feature = "own-o0-typed-sequence-profile-model")]
#[test]
fn original_single_mutation_normal_summary_all_maximal_full_and_short_histories() {
    use crate::{
        OwnO0OriginalTypedSequenceRoute as R,
        validate_experimental_own_original_typed_sequence_model as validate,
    };
    for (source, route, status) in [(POP, R::SinglePop, 73), (REPLACE, R::SingleReplace, 42)] {
        let p = proof(source);
        let report = validate(&p).unwrap();
        assert_eq!(report.route(), route);
        assert_eq!(report.max_growth_responses(), 3);
        assert_eq!(report.history_counts(), (8, 3, 4));
        assert_eq!(report.modeled_normal_status(), status);
        assert_eq!(
            report.checked_full_statuses(),
            &BTreeSet::from([17, status])
        );
        report.check_proof_identity(&p, route).unwrap();
    }
}

#[cfg(feature = "own-o0-typed-sequence-profile-model")]
#[test]
fn original_single_mixed_normal_summary_all_maximal_full_and_short_histories() {
    use crate::{
        OwnO0OriginalTypedSequenceRoute as R,
        validate_experimental_own_original_typed_sequence_model as validate,
    };
    for (source, k, counts, status) in
        [(MIXED, 1, (2, 0, 1), 41), (MIXED_NOMINAL, 3, (8, 3, 4), 42)]
    {
        let p = proof(source);
        let report = validate(&p).unwrap();
        assert_eq!(report.route(), R::SingleMixed);
        assert_eq!(report.max_growth_responses(), k);
        assert_eq!(report.history_counts(), counts);
        assert_eq!(report.modeled_normal_status(), status);
        assert_eq!(
            report.checked_full_statuses(),
            &BTreeSet::from([17, status])
        );
        report.check_proof_identity(&p, R::SingleMixed).unwrap();
        assert!(
            report
                .check_proof_identity(&proof(source), R::SingleMixed)
                .is_err()
        );
    }
}

#[cfg(feature = "own-o0-single-mixed-build-data")]
#[test]
fn original_mixed_build_data_full_and_short_nominal_owner_peer_witnesses_no_launch() {
    use crate::{
        OwnO0OriginalTypedSequenceRoute as R, OwnO0SingleMixedWitnessCounts as C,
        with_experimental_own_original_single_typed_sequence_model_artifact as with_artifact,
    };
    for (source, counts, normal, expected) in [
        (
            MIXED,
            (2, 0, 1),
            41,
            C {
                pop_some: 1,
                pop_none: 0,
                replace_some: 1,
                replace_none: 1,
                old_payload_bytes: 2,
                unchanged_peer_snapshots: 0,
                retired_owners: 2,
            },
        ),
        (
            MIXED_NOMINAL,
            (8, 3, 4),
            42,
            C {
                pop_some: 4,
                pop_none: 11,
                replace_some: 12,
                replace_none: 4,
                old_payload_bytes: 64,
                unchanged_peer_snapshots: 31,
                retired_owners: 22,
            },
        ),
    ] {
        let p = proof(source);
        with_artifact(&p, |artifact| {
            let data = artifact.mixed_build_data(&p, R::SingleMixed)?;
            assert_eq!(data.history_counts(), counts);
            assert_eq!(data.modeled_normal_status(), normal);
            assert_eq!(data.witness_counts(), expected);
            data.check_binding(&p, R::SingleMixed)?;
            Ok(())
        })
        .unwrap();
    }
}

#[cfg(feature = "own-o0-single-mixed-build-data")]
#[test]
fn original_mixed_build_projection_independently_rejects_old_peer_fresh_and_chronology_no_launch() {
    use crate::o0::single_vector_caller::mutation::with_linked;
    use crate::o0::typed_sequence_profile_model::check_mixed_witness_projection as collect;
    let p = proof(MIXED_NOMINAL);
    with_linked(&p, |plan, own| {
        let k = plan.max_growth_responses();
        let mut rows = Vec::new();
        for n in 0..=k {
            for mask in 0..(1usize << n) {
                let schedule = (0..n)
                    .map(|i| {
                        if mask & (1 << i) == 0 {
                            A::Denied
                        } else {
                            A::Available
                        }
                    })
                    .collect::<Vec<_>>();
                rows.push((schedule.clone(), own.observe(&schedule)));
            }
        }
        // Independent projection controls on genuine retained observations;
        // no substitution for the original source/byte/CPU comparator.
        collect(k, own.descriptor(), &rows).unwrap();
        for control in 0..4 {
            let mut changed = rows.clone();
            let actual = changed
                .iter_mut()
                .find(|(s, _)| s.len() == k && s.iter().all(|a| *a == A::Available))
                .unwrap()
                .1
                .as_mut()
                .unwrap();
            let b = actual
                .boundaries
                .iter_mut()
                .find(|b| matches!(b.site.site, S::Exit { .. }) && b.site.outcome == O::Some)
                .unwrap();
            match control {
                0 => {
                    b.copies
                        .iter_mut()
                        .find(|v| v.freshly_written.iter().all(|f| *f))
                        .unwrap()
                        .bytes[0] ^= 1
                }
                1 => b.live.iter_mut().find(|m| m.id == 2).unwrap().bytes[0] ^= 1,
                2 => {
                    b.copies
                        .iter_mut()
                        .find(|v| v.freshly_written.iter().all(|f| *f))
                        .unwrap()
                        .freshly_written[0] = false
                }
                _ => b.primitive_count -= 1,
            }
            assert!(
                collect(k, own.descriptor(), &changed).is_err(),
                "control {control}"
            );
        }
        Ok(())
    })
    .unwrap();
}

#[cfg(feature = "own-o0-single-mixed-build")]
#[test]
fn original_single_mixed_build_nominal_full_short_and_peer_report_no_launch() {
    use crate::{
        OwnO0SingleMixedBuildDirectory, OwnO0SingleMixedWitnessCounts as C,
        build_experimental_own_single_mixed_model_elf as build,
    };
    use std::{
        fs,
        os::unix::fs::{MetadataExt, PermissionsExt},
    };
    let tmp = tempfile::tempdir().unwrap();
    fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).unwrap();
    let root = OwnO0SingleMixedBuildDirectory::open_private(&fs::canonicalize(tmp.path()).unwrap())
        .unwrap();
    let p = proof(MIXED_NOMINAL);
    let report = build(&p, &root, "nominal").unwrap();
    assert_eq!(
        (
            report.modeled_full_histories,
            report.modeled_short_complete,
            report.modeled_short_incomplete,
            report.max_growth_responses,
            report.modeled_normal_status
        ),
        (8, 3, 4, 3, 42)
    );
    assert_eq!(
        report.witnesses,
        C {
            pop_some: 4,
            pop_none: 11,
            replace_some: 12,
            replace_none: 4,
            old_payload_bytes: 64,
            unchanged_peer_snapshots: 31,
            retired_owners: 22
        }
    );
    let path = tmp.path().join("nominal");
    let metadata = fs::symlink_metadata(&path).unwrap();
    assert_eq!(metadata.mode() & 0o7777, 0o500);
    assert_eq!(metadata.nlink(), 1);
    assert_eq!(&fs::read(path).unwrap()[..4], b"\x7fELF");
    assert_eq!(fs::read_dir(tmp.path()).unwrap().count(), 1);
}

#[cfg(feature = "own-o0-single-mutation-held-preflight")]
#[test]
fn original_one_kind_same_held_preflight_maximal_histories_no_launch() {
    use crate::{
        OwnO0OriginalTypedSequenceRoute as R,
        with_experimental_own_single_mutation_held_preflight as check,
    };
    for (source, route, status) in [(POP, R::SinglePop, 73), (REPLACE, R::SingleReplace, 42)] {
        let p = proof(source);
        check(&p, |data| {
            assert_eq!(data.route(), route);
            assert_eq!(data.history_counts(), (8, 3, 4));
            assert_eq!(data.expected_normal_exit(), status);
            assert_eq!(data.modeled_allocation_consumption(), (3, 0));
            data.check_binding(&p, route)?;
            Ok(())
        })
        .unwrap();
    }
}
