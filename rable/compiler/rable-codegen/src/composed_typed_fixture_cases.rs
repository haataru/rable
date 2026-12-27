//! Fixed independent literal QA and private controlled physical fixture tests.
//! Ordinary reference/byte/decoder correspondence is separately reusable.
use super::prepare_fixture;
use crate::composed_typed_compare::{self, CompleteObservation as Complete, response, stride};
use rable_logic::{
    ComposedByteCompletion, PreparedComposedTypedMachineLayout, evaluate_composed_byte_graph,
    prepare_composed_byte_graph, prepare_composed_typed_machine_layout,
    prepare_native_sequence_layout, verify_sequence_module,
};
use rable_mir::{
    Ty,
    owned_sequence::{self as ir, Value},
};
use rable_semantics::{
    ComposedTypedEvent, ComposedTypedFixturePlan, ComposedTypedObservation, ComposedTypedPhase,
    ResourceFixtureAllocation as A, ResourceFixturePrimitive as P, ResourceGraphEvent,
    ResourceGraphValue, model_closed_composed_typed_elf,
    owned_sequence_reference::{Incomplete, ModuleCompletion, run_module},
};
type Result<T> = std::result::Result<T, String>;
const TAKE: &str = include_str!("../../rable-logic/tests/fixtures/typed_sample_take_return.rb");
const FACTORY: &str =
    include_str!("../../rable-logic/tests/fixtures/typed_sample_fresh_take_return.rb");
const SAMPLE: [u8; 4] = [1, 0, 128, 173];
macro_rules! need {
    ($cond:expr) => {
        if !$cond {
            return Err(format!(
                "composed typed mismatch line {}: {}",
                line!(),
                stringify!($cond)
            ));
        }
    };
}
macro_rules! same {
    ($a:expr,$b:expr) => {
        if (&$a) != (&$b) {
            return Err(format!(
                "composed typed mismatch line {}: {} != {}",
                line!(),
                stringify!($a),
                stringify!($b)
            ));
        }
    };
}
fn descriptor(
    plan: &PreparedComposedTypedMachineLayout<'_>,
    desc: &ComposedTypedFixturePlan,
) -> Result<()> {
    composed_typed_compare::check_descriptor(plan, desc).map_err(|e| e.to_string())
}
fn compare_one(
    plan: &PreparedComposedTypedMachineLayout<'_>,
    desc: &ComposedTypedFixturePlan,
    schedule: &[A],
    observe: impl FnOnce(&[A]) -> Result<ComposedTypedObservation>,
) -> Result<Complete> {
    composed_typed_compare::compare_case(plan, desc, schedule, observe).map_err(|e| e.to_string())
}
fn literal_releases(
    actual: &ComposedTypedObservation,
    schedule: &[A],
    factory: bool,
    repeated: bool,
) -> Result<()> {
    let status = if schedule[0] == A::Denied { 17 } else { 173 };
    same!(actual.elf.exit, status);
    let released = actual
        .events
        .iter()
        .filter_map(|e| match e {
            ComposedTypedEvent::Primitive(p) if p.site.operation == P::Release => Some(p),
            _ => None,
        })
        .collect::<Vec<_>>();
    same!(released.len(), if factory { 2 } else { 1 });
    let id = if factory { 2 } else { 1 };
    same!(released[0].owner_id, id);
    let old = released[0]
        .before
        .iter()
        .find(|h| h.id == id)
        .ok_or("literal sample release absent")?;
    if status == 17 {
        need!(old.bytes.is_empty());
        same!(old.capacity, 0);
    } else {
        same!(old.bytes, SAMPLE);
        let grown = schedule[1] == A::Available || (repeated && schedule[2] == A::Available);
        same!(old.capacity, if grown { 8 } else { 4 });
        let calls = actual
            .events
            .iter()
            .filter_map(|e| match e {
                ComposedTypedEvent::Boundary(b) if b.site.phase == ComposedTypedPhase::Call => {
                    Some(b)
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        same!(calls.len(), if factory || repeated { 2 } else { 1 });
        // Every Take boundary after initial population owns the same identity,
        // even in the fixture calling expand twice with distinct activations.
        for b in calls.iter().skip(usize::from(factory)) {
            need!(b.owners.iter().any(|o| o.activation == 0 && o.id == id));
            same!(
                b.live
                    .iter()
                    .find(|h| h.id == id)
                    .ok_or("literal taken owner absent")?
                    .bytes,
                SAMPLE
            );
        }
        if repeated {
            let children = actual
                .resource_events
                .iter()
                .filter_map(|e| match e {
                    ResourceGraphEvent::Enter {
                        activation,
                        function,
                        arguments,
                        ..
                    } if *activation != 0 => Some((*activation, *function, arguments.clone())),
                    _ => None,
                })
                .collect::<Vec<_>>();
            same!(children.len(), 2);
            same!(children[0].0, 1);
            same!(children[1].0, 2);
            same!(children[0].1, children[1].1);
            same!(children[0].2, [ResourceGraphValue::Owner(id)]);
            same!(children[1].2, [ResourceGraphValue::Owner(id)]);
        }
    }
    if factory {
        same!(released[1].owner_id, 1);
        let peer = released[1]
            .before
            .iter()
            .find(|h| h.id == 1)
            .ok_or("literal peer release absent")?;
        same!(peer.capacity, 0);
        need!(peer.bytes.is_empty());
        // Peer remains in the caller's activation during actual helper
        // execution, with unchanged capacity, exact bytes and nominal role.
        for event in &actual.events {
            if let ComposedTypedEvent::Boundary(b) = event
                && b.activation != 0
            {
                let peer = b
                    .owners
                    .iter()
                    .find(|o| o.activation == 0 && o.id == 1)
                    .ok_or("suspended literal peer absent")?;
                same!(peer.stride, 4);
                let h = b
                    .live
                    .iter()
                    .find(|h| h.id == 1)
                    .ok_or("suspended peer map absent")?;
                same!(h.capacity, 0);
                need!(h.bytes.is_empty());
            }
        }
    }
    Ok(())
}
fn lower(source: &str) -> ir::SequenceModule {
    ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap()
}
fn schedules(k: usize) -> Vec<Vec<A>> {
    (0..(1usize << k))
        .map(|mask| {
            (0..k)
                .map(|i| {
                    if mask & (1 << i) == 0 {
                        A::Denied
                    } else {
                        A::Available
                    }
                })
                .collect()
        })
        .collect()
}
fn compare_fixture(source: &str, k: usize, factory: bool, repeated: bool) {
    let module = lower(source);
    let verified = verify_sequence_module(&module).unwrap();
    assert!(prepare_native_sequence_layout(&verified).is_err());
    let graph = prepare_composed_byte_graph(&verified).unwrap();
    let plan = prepare_composed_typed_machine_layout(&graph).unwrap();
    assert_eq!(plan.max_growth_responses(), k);
    let fixture = prepare_fixture(&plan).unwrap();
    descriptor(&plan, fixture.frame_plan()).unwrap();
    let mut covered = vec![];
    let facts = composed_typed_compare::compare_all(&plan, fixture.frame_plan(), |a| {
        let actual = fixture.observe(a)?;
        literal_releases(&actual, a, factory, repeated)?;
        Ok(actual)
    })
    .unwrap();
    assert_eq!(facts.len(), 1usize << k);
    for (matched, schedule) in facts.into_iter().zip(schedules(k)) {
        assert_eq!(matched.schedule, schedule);
        assert_eq!(
            matched.status,
            if schedule[0] == A::Denied { 17 } else { 173 }
        );
        let expected = if schedule[0] == A::Denied {
            1
        } else if repeated && schedule[1] == A::Denied {
            3
        } else {
            2
        };
        assert_eq!(matched.consumed, expected);
        if !covered.contains(&matched.proof) {
            covered.push(matched.proof);
        }
    }
    assert!(
        verified
            .observations()
            .iter()
            .all(|history| covered.contains(history))
    );
    // Short, genuinely completed denial is distinct from missing positive
    // replies. The latter must not call the ordinary comparator callback.
    let short = compare_one(&plan, fixture.frame_plan(), &[A::Denied], |a| {
        fixture.observe(a)
    })
    .unwrap();
    assert_eq!((short.status, short.consumed), (17, 1));
    for a in [&[][..], &[A::Available][..]] {
        let logical = a.iter().copied().map(response).collect::<Vec<_>>();
        let source = run_module(&module, &logical, ir::MAX_WORK as u64).unwrap();
        assert!(matches!(
            source.completion,
            ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
        ));
        assert!(matches!(
            evaluate_composed_byte_graph(&graph, &logical).completion,
            ComposedByteCompletion::Stopped {
                error: rable_logic::SequenceByteError::MissingResponse,
                ..
            }
        ));
        assert!(
            matches!(composed_typed_compare::compare_case(&plan, fixture.frame_plan(), a, |_| panic!("incomplete source passed as ordinary observation")),Err(composed_typed_compare::CompareFailure::Incomplete{consumed}) if consumed==a.len())
        );
        let err = fixture.observe(a).unwrap_err();
        let expected = "resource fixture allocation schedule exhausted (inconclusive)";
        assert!(
            err == expected
                || err
                    .strip_prefix(expected)
                    .and_then(|s| s.strip_prefix(" at 0x"))
                    .and_then(|s| s.strip_suffix(" (Syscall)"))
                    .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit())),
            "unexpected incomplete decoder rejection: {err}"
        );
    }
    let excess = vec![A::Available; k + 1];
    assert!(
        compare_one(&plan, fixture.frame_plan(), &excess, |_| panic!(
            "excess schedule passed"
        ))
        .is_err()
    );
    assert!(fixture.observe(&excess).is_err());
}
#[test]
fn exact_take_return_private_machine_matches_all_histories() {
    compare_fixture(TAKE, 2, false, false);
}
#[test]
fn exact_factory_take_private_machine_preserves_suspended_peer() {
    compare_fixture(FACTORY, 2, true, false);
}
fn repeated_source() -> String {
    TAKE.replace(
        "let observed:Sample=vec_at(&expanded,0);",
        "let repeated:Vec<Sample>=expand(expanded);let observed:Sample=vec_at(&repeated,0);",
    )
    .replace("vec_drop(expanded)", "vec_drop(repeated)")
}
#[test]
fn exact_repeated_take_private_machine_preserves_owner_across_activations() {
    compare_fixture(&repeated_source(), 3, false, true);
}
#[test]
fn private_composed_machine_rejects_mutated_source_roles_and_phase_descriptors() {
    let module = lower(FACTORY);
    let verified = verify_sequence_module(&module).unwrap();
    let graph = prepare_composed_byte_graph(&verified).unwrap();
    let plan = prepare_composed_typed_machine_layout(&graph).unwrap();
    let fixture = prepare_fixture(&plan).unwrap();
    let schedule = [A::Available; 2];
    let mut changed = fixture.frame_plan().clone();
    let f = changed
        .frames
        .iter_mut()
        .find(|f| f.function == plan.entry())
        .unwrap();
    f.markers.retain(|m| m.phase != ComposedTypedPhase::Resume);
    assert!(descriptor(&plan, &changed).is_err());
    assert!(
        model_closed_composed_typed_elf(&fixture.bytes, 5_000_000, &changed, &schedule).is_err()
    );
    let mut changed = fixture.frame_plan().clone();
    let f = changed
        .frames
        .iter_mut()
        .find(|f| f.function == plan.entry())
        .unwrap();
    let enter = f
        .markers
        .iter_mut()
        .find(|m| m.phase == ComposedTypedPhase::Enter)
        .unwrap();
    enter.value = 0;
    assert!(descriptor(&plan, &changed).is_err());
    assert!(
        model_closed_composed_typed_elf(&fixture.bytes, 5_000_000, &changed, &schedule).is_err()
    );
    let mut changed = fixture.frame_plan().clone();
    let f = changed
        .frames
        .iter_mut()
        .find(|f| f.function == plan.entry())
        .unwrap();
    f.owners[0].slot += 1;
    assert!(descriptor(&plan, &changed).is_err());
    assert!(
        model_closed_composed_typed_elf(&fixture.bytes, 5_000_000, &changed, &schedule).is_err()
    );
    // Actual decoded observation substitution must not pass even if the
    // completion status is unchanged. No fresh native/model authority.
    let actual = fixture.observe(&schedule).unwrap();
    let mut wrong = actual.clone();
    let b = wrong
        .events
        .iter_mut()
        .find_map(|e| match e {
            ComposedTypedEvent::Boundary(b) if b.activation > 0 && b.owners.len() > 1 => Some(b),
            _ => None,
        })
        .unwrap();
    b.owners[0].id += 1;
    assert!(compare_one(&plan, fixture.frame_plan(), &schedule, |_| Ok(wrong)).is_err());
    let mut wrong = actual;
    wrong.resource_events.pop();
    assert!(compare_one(&plan, fixture.frame_plan(), &schedule, |_| Ok(wrong)).is_err());
}

#[test]
fn private_composed_all_history_gate_rejects_nonexhaustion_decoder_error() {
    let source = lower(TAKE);
    let verified = verify_sequence_module(&source).unwrap();
    let graph = prepare_composed_byte_graph(&verified).unwrap();
    let plan = prepare_composed_typed_machine_layout(&graph).unwrap();
    let fixture = prepare_fixture(&plan).unwrap();
    let failure = composed_typed_compare::compare_all(&plan, fixture.frame_plan(), |schedule| {
        if schedule.is_empty() {
            Err("model instruction budget exhausted (inconclusive)".into())
        } else {
            fixture.observe(schedule)
        }
    })
    .unwrap_err();
    assert_eq!(
        failure,
        composed_typed_compare::CompareFailure::DecoderExhaustionMismatch(
            "model instruction budget exhausted (inconclusive)".into()
        )
    );
}

fn distinct_nominal_source() -> String {
    FACTORY.replace("struct Sample { valid:bool, reading:i16, code:u8 }","struct Sample { valid:bool, reading:i16, code:u8 }\nstruct Twin { valid:bool, reading:i16, code:u8 }")
        .replace("let peer:Vec<Sample>=vec_empty::<Sample>();","let peer:Vec<Twin>=vec_empty::<Twin>();")
}
#[test]
fn exact_distinct_nominal_peer_survives_same_width_owner_calls() {
    let source = distinct_nominal_source();
    let module = lower(&source);
    let ids = module
        .shapes
        .iter()
        .enumerate()
        .filter_map(|(i, ty)| match ty {
            Ty::Record { name, .. } if matches!(name.as_str(), "Sample" | "Twin") => Some(i),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(ids.len(), 2);
    assert_ne!(ids[0], ids[1]);
    assert_eq!(stride(&module, ids[0]).unwrap(), 4);
    assert_eq!(stride(&module, ids[1]).unwrap(), 4);
    compare_fixture(&source, 2, true, false);
}

#[path = "composed_typed_fixture_native.rs"]
mod native;
