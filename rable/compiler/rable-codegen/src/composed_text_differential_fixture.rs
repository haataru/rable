//! Original Text differential tests (legacy fixture adapter only).
//! Keep test paths stable; all independent production comparators are neutral.
#[cfg(test)]
use super::{PreparedFixture, prepare_fixture};
pub(super) use crate::composed_text_model::differential::check_descriptor;
#[cfg(test)]
pub(super) use crate::composed_text_model::differential::{
    compare_decoded, compare_decoded_with_append, exhausted, schedules,
};
#[cfg(test)]
use crate::composed_text_model::differential::{event, live, site};
#[cfg(test)]
use rable_logic::{
    ComposedByteCompletion, ComposedByteStep, PreparedComposedTextMachineLayout, SequenceByteError,
    evaluate_composed_text_graph, prepare_composed_byte_graph, prepare_composed_text_graph,
    prepare_composed_text_machine_layout, verify_sequence_module,
};
#[cfg(test)]
use rable_mir::{
    Ty,
    owned_sequence::{self as ir, LocalKind, Value},
};
#[cfg(test)]
use rable_semantics::{
    ResourceFixtureAllocation as A, TextTypedEvent, TextTypedFlavor, TextTypedPhase,
    owned_sequence_reference::{Incomplete, ModuleCompletion, run_module},
    resource_reference::ReserveResponse as R,
};

#[cfg(test)]
pub(super) fn lower(s: &str) -> ir::SequenceModule {
    ir::lower_module(&rable_syntax::parse(s).unwrap()).unwrap()
}

#[cfg(test)]
fn compare_one(
    fixture: &PreparedFixture<'_, '_>,
    plan: &PreparedComposedTextMachineLayout<'_>,
    schedule: &[A],
) -> Option<(u8, usize, Vec<ComposedByteStep>)> {
    let module = plan.graph().verified_module().module();
    let logical = schedule
        .iter()
        .map(|a| match a {
            A::Available => R::Available,
            A::Denied => R::Denied,
        })
        .collect::<Vec<_>>();
    let source = run_module(module, &logical, ir::MAX_WORK as u64).unwrap();
    let expected = source
        .steps
        .iter()
        .map(|s| ComposedByteStep {
            site: site(s.site),
            event: event(module, &s.event).unwrap(),
            live: live(module, &s.live).unwrap(),
        })
        .collect::<Vec<_>>();
    let byte = evaluate_composed_text_graph(plan.graph(), &logical);
    assert_eq!(expected, byte.steps, "source vs byte history {schedule:?}");
    assert_eq!(byte.live, live(module, &source.live).unwrap());
    assert_eq!(byte.responses_consumed, source.reserves_consumed);
    assert_eq!(
        byte.unused_responses,
        schedule.len() - source.reserves_consumed
    );
    match source.completion {
        ModuleCompletion::Returned(Some(Value::U8(status))) => {
            assert_eq!(byte.completion, ComposedByteCompletion::Returned(status));
            assert!(byte.live.is_empty());
            let actual = fixture.observe(schedule).unwrap();
            assert_eq!(
                (actual.elf.exit, actual.elf.exit_arg),
                (status, u64::from(status))
            );
            assert_eq!(actual.allocations_consumed, source.reserves_consumed);
            assert_eq!(
                actual.unused_allocations,
                schedule.len() - source.reserves_consumed
            );
            compare_decoded(module, &expected, &fixture.descriptor, &actual).unwrap();
            Some((status, source.reserves_consumed, expected))
        }
        ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse) => {
            assert_eq!(source.reserves_consumed, schedule.len());
            assert!(matches!(
                byte.completion,
                ComposedByteCompletion::Stopped {
                    error: SequenceByteError::MissingResponse,
                    ..
                }
            ));
            let e = fixture.observe(schedule).unwrap_err();
            assert!(exhausted(&e), "unexpected decoded exhaustion failure: {e}");
            None
        }
        other => panic!("fixture source nonordinary: {other:?}"),
    }
}
#[cfg(test)]
fn all(source: &str, expected_status: u8, expected_prefixes: &[(&[u8], bool)], expected_k: usize) {
    let module = lower(source);
    let proof = verify_sequence_module(&module).unwrap();
    assert!(prepare_composed_byte_graph(&proof).is_err());
    let graph = prepare_composed_text_graph(&proof).unwrap();
    let plan = prepare_composed_text_machine_layout(&graph).unwrap();
    let fixture = prepare_fixture(&plan).unwrap();
    check_descriptor(&plan, &fixture.descriptor).unwrap();
    let k = plan.max_growth_responses();
    assert_eq!(k, expected_k);
    let matched =
        super::compare::compare_all(&plan, &fixture.descriptor, |s| fixture.observe(s)).unwrap();
    assert_eq!(
        (matched.normal, matched.count, matched.growth),
        (expected_status, 1usize << k, k)
    );
    assert_eq!(
        matched.short_complete + matched.short_exhausted,
        (1usize << k) - 1
    );
    let mut complete = Vec::new();
    for schedule in schedules(k) {
        let result =
            compare_one(&fixture, &plan, &schedule).expect("all length K schedules complete");
        if schedule.iter().all(|a| *a == A::Available) {
            assert_eq!(result.0, expected_status);
            let observed = fixture.observe(&schedule).unwrap();
            let vals = observed
                .events
                .iter()
                .filter_map(|e| {
                    if let TextTypedEvent::Utf8(v) = e {
                        Some(v)
                    } else {
                        None
                    }
                })
                .collect::<Vec<_>>();
            assert_eq!(vals.len(), expected_prefixes.len());
            for (v, (bytes, valid)) in vals.iter().zip(expected_prefixes) {
                assert_eq!(v.result, u8::from(*valid));
                assert_eq!(
                    v.before
                        .iter()
                        .find(|h| h.id == v.owner_id)
                        .unwrap()
                        .bytes
                        .as_slice(),
                    *bytes
                );
                assert_eq!(v.before, v.after);
            }
            // Tamper each category on an independently produced completed history.
            let mut bad = observed.clone();
            bad.events
                .iter_mut()
                .find_map(|e| {
                    if let TextTypedEvent::Utf8(v) = e {
                        Some(v)
                    } else {
                        None
                    }
                })
                .unwrap()
                .result ^= 1;
            assert!(compare_decoded(&module, &result.2, &fixture.descriptor, &bad).is_err());
            let mut bad = observed.clone();
            bad.events
                .iter_mut()
                .find_map(|e| {
                    if let TextTypedEvent::Utf8(v) = e {
                        Some(v)
                    } else {
                        None
                    }
                })
                .unwrap()
                .owner_id += 1;
            assert!(compare_decoded(&module, &result.2, &fixture.descriptor, &bad).is_err());
            let mut bad = observed.clone();
            bad.events
                .iter_mut()
                .find_map(|e| {
                    if let TextTypedEvent::Utf8(v) = e {
                        Some(v)
                    } else {
                        None
                    }
                })
                .unwrap()
                .activation += 1;
            assert!(compare_decoded(&module, &result.2, &fixture.descriptor, &bad).is_err());
            let mut bad = observed.clone();
            bad.events
                .iter_mut()
                .find_map(|e| {
                    if let TextTypedEvent::Utf8(v) = e {
                        Some(v)
                    } else {
                        None
                    }
                })
                .unwrap()
                .after[0]
                .capacity += 1;
            assert!(compare_decoded(&module, &result.2, &fixture.descriptor, &bad).is_err());
            let mut bad = observed.clone();
            let boundary = bad
                .events
                .iter_mut()
                .find_map(|e| {
                    if let TextTypedEvent::Boundary(v) = e
                        && matches!(
                            v.site.phase,
                            TextTypedPhase::Utf8Ok | TextTypedPhase::Utf8Err
                        )
                    {
                        Some(v)
                    } else {
                        None
                    }
                })
                .unwrap();
            boundary.owners[0].flavor = match boundary.owners[0].flavor {
                TextTypedFlavor::Vector => TextTypedFlavor::Utf8Text,
                TextTypedFlavor::Utf8Text => TextTypedFlavor::Vector,
            };
            assert!(compare_decoded(&module, &result.2, &fixture.descriptor, &bad).is_err());
        }
        complete.push((schedule, result));
    }
    assert_eq!(complete.len(), 1usize << k);
    for len in 0..k {
        for schedule in schedules(len) {
            if let Some(short) = compare_one(&fixture, &plan, &schedule) {
                assert!(
                    complete
                        .iter()
                        .any(|(full, result)| full.starts_with(&schedule) && result == &short)
                );
            }
        }
    }
}
// Deliberate fixed literal corpus independent of either source verifier or native
// UTF-8 implementation. Spare allocation is never initialized or decoded.
#[cfg(test)]
fn single(bytes: &[u8], cap: u64) -> String {
    let pushes = bytes
        .iter()
        .enumerate()
        .map(|(i, b)| format!("let p{i}:bool=vec_try_push(&mut v,{b});"))
        .collect::<Vec<_>>()
        .join("\n");
    format!(
        r#"#[verified] fn main()->u8 effects [Alloc] ensures{{result==20 || result==42 || result==43}} {{
 let mut v:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut v,{cap});if ready {{}} else {{vec_drop(v);return 20;}}
 {pushes}
 match string_try_from_utf8(v){{
 Result::<String,Vec<u8>>::Ok(t)=>{{let n:u64=string_byte_len(&t);string_drop(t);return 42;}},
 Result::<String,Vec<u8>>::Err(raw)=>{{vec_drop(raw);return 43;}},
 }}
 }}"#
    )
}
#[test]
fn decoded_text_literal_boundary_matrix_all_schedules() {
    for (bytes, valid) in [
        (&[][..], true),
        (&[0, 127][..], true),
        (&[194, 128][..], true),
        (&[223, 191][..], true),
        (&[224, 160, 128][..], true),
        (&[239, 191, 191][..], true),
        (&[240, 144, 128, 128][..], true),
        (&[244, 143, 191, 191][..], true),
        (&[192, 128][..], false),
        (&[237, 160, 128][..], false),
        (&[244, 144, 128, 128][..], false),
        (&[128][..], false),
        (&[226, 130][..], false),
    ] {
        all(
            &single(bytes, 4),
            if valid { 42 } else { 43 },
            &[(bytes, valid)],
            1,
        );
    }
    let full = [0x61; 64];
    all(&single(&full, 64), 42, &[(&full, true)], 1);
}

#[test]
fn reusable_text_gate_rejects_descriptor_decoder_and_false_exhaustion_without_launch() {
    let module = lower(&single(&[0xc2, 0x80], 2));
    let proof = verify_sequence_module(&module).unwrap();
    let graph = prepare_composed_text_graph(&proof).unwrap();
    let plan = prepare_composed_text_machine_layout(&graph).unwrap();
    let fixture = prepare_fixture(&plan).unwrap();
    let mut bad = fixture.descriptor.clone();
    bad.shapes[0].width += 1;
    let mut called = false;
    assert!(
        super::compare::compare_all(&plan, &bad, |_| {
            called = true;
            Err("unexpected callback".into())
        })
        .is_err()
    );
    assert!(!called);
    assert!(
        super::compare::compare_all(&plan, &fixture.descriptor, |s| {
            let mut actual = fixture.observe(s)?;
            actual.elf.exit ^= 1;
            Ok(actual)
        })
        .is_err()
    );
    assert!(
        super::compare::compare_all(&plan, &fixture.descriptor, |s| {
            if s.is_empty() {
                Err("unknown error instead of exact missing response".into())
            } else {
                fixture.observe(s)
            }
        })
        .is_err()
    );
}
#[test]
fn reusable_text_scope_checks_dormant_shapes_and_owner_roles() {
    let m = lower(&single(&[0xc2, 0x80], 2));
    super::compare::check_scope(&m).unwrap();
    let mut bad = m.clone();
    bad.shapes.push(Ty::I16);
    assert!(super::compare::check_scope(&bad).is_err());
    let mut bad = m;
    let wide = bad.shapes.iter().position(|s| *s == Ty::U64).unwrap();
    let local = bad
        .functions
        .iter_mut()
        .flat_map(|f| f.locals.iter_mut())
        .find(|l| matches!(l.kind, LocalKind::Owner(_)))
        .unwrap();
    local.kind = LocalKind::Owner(ir::OwnerType::vector(wide));
    assert!(super::compare::check_scope(&bad).is_err());
}
#[test]
fn decoded_text_recover_retry_peer_and_helper_all_three_growth_histories() {
    const SOURCE: &str = r#"
#[verified] fn keep(text:String)->String effects [Alloc]
ensures{proof_same_owner(result,old(text))}
ensures{proof_cap(result)==proof_cap(old(text)) && proof_prefix(result)==proof_prefix(old(text))}
{let n:u64=string_byte_len(&text);return text;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==21 || result==22 || result==42 || result==43}
{
 let mut bytes:Vec<u8>=vec_empty::<u8>();
 let mut peer:Vec<u16>=vec_empty::<u16>();
 let ready:bool=vec_try_reserve(&mut bytes,4);
 if ready {} else {vec_drop(peer);vec_drop(bytes);return 20;}
 let p:bool=vec_try_reserve(&mut peer,1);
 if p {} else {vec_drop(peer);vec_drop(bytes);return 21;}
 let pushed:bool=vec_try_push(&mut peer,65535);
 if pushed {} else {vec_drop(peer);vec_drop(bytes);return 99;}
 let first:bool=vec_try_push(&mut bytes,226);
 let second:bool=vec_try_push(&mut bytes,130);
 match string_try_from_utf8(bytes) {
  Result::<String,Vec<u8>>::Ok(text)=>{string_drop(text);vec_drop(peer);return 99;},
  Result::<String,Vec<u8>>::Err(raw)=>{
   let mut recovered:Vec<u8>=raw;
   let grown:bool=vec_try_reserve(&mut recovered,5);
   if grown {} else {vec_drop(recovered);vec_drop(peer);return 22;}
   let third:bool=vec_try_push(&mut recovered,172);
   match string_try_from_utf8(recovered) {
    Result::<String,Vec<u8>>::Ok(text)=>{
     let moved:String=text;
     let output:String=keep(moved);
     let n:u64=string_byte_len(&output);
     let selected:u8=string_byte_at(&output,2);
     let restored:Vec<u8>=string_into_bytes(output);
     let saved:u8=vec_at(&restored,0);
     vec_drop(restored);vec_drop(peer);return 42;
    },
    Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);vec_drop(peer);return 43;},
   }
  },
 }
}
"#;
    all(
        SOURCE,
        42,
        &[(&[226, 130], false), (&[226, 130, 172], true)],
        3,
    );
}
