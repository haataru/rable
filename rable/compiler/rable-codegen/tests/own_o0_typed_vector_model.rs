#![cfg(all(
    feature = "own-o0-typed-vector-model",
    target_os = "linux",
    target_arch = "x86_64"
))]

// Normal dependency library, not cfg(test). Returns only model reports.
use rable_codegen::{
    OwnO0EffectObjectRoute, OwnO0Error, OwnO0TypedVectorOutcome,
    compile_experimental_own_typed_vector_linked, validate_experimental_own_typed_vector_model,
};
use rable_logic::{
    VerifiedSequenceModule, prepare_composed_byte_graph, prepare_composed_typed_machine_layout,
    verify_sequence_module,
};
use rable_mir::owned_sequence;
use rable_semantics::{
    ComposedTypedEvent, ResourceFixtureAllocation as A, ResourceFixturePrimitive as P,
};
use std::collections::BTreeSet;

const FACTORY: &str =
    include_str!("../../rable-logic/tests/fixtures/typed_sample_fresh_take_return.rb");
const TAKE: &str = include_str!("../../rable-logic/tests/fixtures/typed_sample_take_return.rb");

fn proof(source: &str) -> VerifiedSequenceModule {
    let source = owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
    verify_sequence_module(&source).unwrap()
}

#[test]
fn normal_library_models_nonfixture_nominal_owners_and_full_histories() {
    use OwnO0EffectObjectRoute::TypedVector;
    // Not any retained fixed fixture: independent result, signed payload
    // and nominal peer of the same physical size.
    let source = FACTORY
        .replace("173", "137")
        .replace("-32768", "-1234")
        .replace(
            "struct Sample { valid:bool, reading:i16, code:u8 }",
            "struct Sample { valid:bool, reading:i16, code:u8 }
struct Twin { valid:bool, reading:i16, code:u8 }",
        )
        .replace(
            "let peer:Vec<Sample>=vec_empty::<Sample>();",
            "let peer:Vec<Twin>=vec_empty::<Twin>();",
        );
    let original = proof(&source);
    let graph = prepare_composed_byte_graph(&original).unwrap();
    let plan = prepare_composed_typed_machine_layout(&graph).unwrap();
    let report = validate_experimental_own_typed_vector_model(&plan, TypedVector).unwrap();
    assert_eq!(
        report.runtime_correspondence_counts(),
        (8, 131, 16, 18, 520, 8)
    );
    assert_eq!(report.route(), TypedVector);
    assert_eq!(report.history_counts(), (4, 3));
    assert_eq!(report.histories().len(), 7);
    assert_eq!(report.checked_statuses(), &BTreeSet::from([17, 137]));
    report.check_binding(&plan, TypedVector).unwrap();
    let duplicate = prepare_composed_typed_machine_layout(&graph).unwrap();
    assert!(matches!(
        report.check_binding(&duplicate, TypedVector),
        Err(OwnO0Error::BindingRejected(_))
    ));

    let history = report
        .histories()
        .iter()
        .find(|h| h.schedule() == [A::Available, A::Available])
        .unwrap();
    let OwnO0TypedVectorOutcome::Returned(actual) = history.outcome() else {
        panic!("missing complete available history");
    };
    assert_eq!(actual.elf.exit_arg, 137);
    let pushes = actual
        .events
        .iter()
        .filter_map(|e| match e {
            ComposedTypedEvent::Primitive(p) if p.site.operation == P::Push => p.argument,
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(pushes, [1, 46, 251, 137]);
    assert!(actual.events.iter().any(|e| match e {
        ComposedTypedEvent::Boundary(b) => b.owners.iter().any(|a| {
            b.owners
                .iter()
                .any(|c| a.id != c.id && a.stride == c.stride && a.shape != c.shape)
        }),
        _ => false,
    }));
    assert!(report.histories().iter().any(|h| {
        h.schedule().is_empty()
            && matches!(
                h.outcome(),
                OwnO0TypedVectorOutcome::Incomplete { consumed: 0, .. }
            )
    }));
}

#[test]
fn normal_library_models_distinct_repeated_take_graph_and_rejects_wrong_route() {
    use OwnO0EffectObjectRoute::{TypedMutation, TypedVector};
    let source = TAKE
        .replace("173", "149")
        .replace("-32768", "-128")
        .replace(
            "let observed:Sample=vec_at(&expanded,0);",
            "let repeated:Vec<Sample>=expand(expanded);let observed:Sample=vec_at(&repeated,0);",
        )
        .replace("vec_drop(expanded)", "vec_drop(repeated)");
    let original = proof(&source);
    let graph = prepare_composed_byte_graph(&original).unwrap();
    let plan = prepare_composed_typed_machine_layout(&graph).unwrap();
    assert!(matches!(
        validate_experimental_own_typed_vector_model(&plan, TypedMutation),
        Err(OwnO0Error::RouteRejected(_))
    ));
    let report = validate_experimental_own_typed_vector_model(&plan, TypedVector).unwrap();
    assert_eq!(
        report.runtime_correspondence_counts(),
        (8, 131, 16, 18, 520, 8)
    );
    assert_eq!(report.history_counts(), (8, 7));
    let linked = compile_experimental_own_typed_vector_linked(&plan, TypedVector).unwrap();
    assert_eq!(linked.report().histories(), report.histories());
    assert_eq!(
        linked.report().checked_statuses(),
        report.checked_statuses()
    );
    linked.check_binding(&plan, TypedVector).unwrap();
    assert_eq!(report.checked_statuses(), &BTreeSet::from([17, 149]));
    let history = report
        .histories()
        .iter()
        .find(|h| h.schedule() == [A::Available, A::Denied, A::Available])
        .unwrap();
    let OwnO0TypedVectorOutcome::Returned(actual) = history.outcome() else {
        panic!("missing complete recovered growth history");
    };
    assert_eq!(actual.elf.exit_arg, 149);
    assert_eq!(actual.allocations_consumed, 3);
    assert!(actual.events.iter().any(|e| match e {
        ComposedTypedEvent::Primitive(p) if p.site.operation == P::Grow && p.result == -7 => {
            p.before == p.after && p.before.iter().any(|s| s.bytes == [1, 128, 255, 149])
        }
        _ => false,
    }));
    assert!(matches!(
        report.check_binding(&plan, TypedMutation),
        Err(OwnO0Error::BindingRejected(_))
    ));

    // The independently verified mutation graph uses a distinct proof
    // preparation. Do not repair or reinterpret it as a Vector-only graph.
    let mutation = proof(include_str!(
        "../../rable-logic/tests/fixtures/composed_mixed_mutation.rb"
    ));
    assert!(prepare_composed_byte_graph(&mutation).is_err());
}

#[test]
fn normal_library_linked_artifacts_bind_same_result_different_exact_image_and_proof() {
    use OwnO0EffectObjectRoute::{TypedMutation, TypedVector};
    let first = proof(&FACTORY.replace("173", "137").replace("-32768", "-1234"));
    let second = proof(&FACTORY.replace("173", "137").replace("-32768", "-1235"));
    let first_graph = prepare_composed_byte_graph(&first).unwrap();
    let second_graph = prepare_composed_byte_graph(&second).unwrap();
    let first_plan = prepare_composed_typed_machine_layout(&first_graph).unwrap();
    let second_plan = prepare_composed_typed_machine_layout(&second_graph).unwrap();
    let detached = prepare_composed_typed_machine_layout(&first_graph).unwrap();
    let a = compile_experimental_own_typed_vector_linked(&first_plan, TypedVector).unwrap();
    let b = compile_experimental_own_typed_vector_linked(&second_plan, TypedVector).unwrap();
    assert_eq!(a.route(), TypedVector);
    assert_eq!(&a.bytes()[..4], b"\x7fELF");
    assert_eq!(&b.bytes()[..4], b"\x7fELF");
    assert_ne!(a.bytes(), b.bytes());
    assert_eq!(a.report().checked_statuses(), &BTreeSet::from([17, 137]));
    assert_eq!(a.report().checked_statuses(), b.report().checked_statuses());
    assert_eq!(a.report().history_counts(), (4, 3));
    assert_eq!(a.report().history_counts(), b.report().history_counts());
    assert_ne!(a.report().histories(), b.report().histories());
    assert_eq!(
        a.report().runtime_correspondence_counts(),
        (8, 131, 16, 18, 520, 8)
    );
    assert_eq!(
        a.report().runtime_correspondence_counts(),
        b.report().runtime_correspondence_counts()
    );
    a.check_binding(&first_plan, TypedVector).unwrap();
    b.check_binding(&second_plan, TypedVector).unwrap();
    assert!(matches!(
        a.check_binding(&second_plan, TypedVector),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        a.check_binding(&detached, TypedVector),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        a.check_binding(&first_plan, TypedMutation),
        Err(OwnO0Error::BindingRejected(_))
    ));
    assert!(matches!(
        compile_experimental_own_typed_vector_linked(&first_plan, TypedMutation),
        Err(OwnO0Error::RouteRejected(_))
    ));
}
