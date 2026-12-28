#![cfg(all(
    feature = "own-o0-effects-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]

// Integration test: dependency library compiled without cfg(test).
// Only unlinked data is requested. No runtime compilation or linking.
use rable_codegen::{OwnO0EffectObjectRoute, OwnO0Error, compile_experimental_own_effect_object};
use rable_logic::{
    VerifiedSequenceModule, prepare_composed_byte_graph, prepare_composed_typed_machine_layout,
    verify_sequence_module,
};
use rable_mir::owned_sequence;

const ORIGINAL: &str =
    include_str!("../../rable-logic/tests/fixtures/typed_sample_fresh_take_return.rb");

fn proof(source: &str) -> VerifiedSequenceModule {
    let source = owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
    verify_sequence_module(&source).unwrap()
}

#[test]
fn normal_library_emits_exact_unlinked_typed_graph_without_fixture_whitelist() {
    use OwnO0EffectObjectRoute::TypedVector;
    let original = proof(ORIGINAL);
    let g = prepare_composed_byte_graph(&original).unwrap();
    let plan = prepare_composed_typed_machine_layout(&g).unwrap();
    let first = compile_experimental_own_effect_object(&plan, TypedVector).unwrap();
    assert_eq!(first.route(), TypedVector);
    assert_eq!(&first.bytes()[..4], b"\x7fELF");
    assert_eq!(&first.bytes()[16..18], &1u16.to_le_bytes()); // ET_REL
    assert_eq!(&first.bytes()[18..20], &62u16.to_le_bytes()); // x86-64
    assert_eq!(first.machine_descriptor().entry, plan.entry());
    assert_eq!(first.machine_descriptor().frames.len(), plan.frames().len());
    assert_eq!(
        first.machine_descriptor().max_growth_responses as usize,
        plan.max_growth_responses()
    );
    assert!(first.check_binding(&plan, TypedVector).is_ok());

    // Not any of the four accepted fixed Linux fixture source forms.
    // Output must carry distinct source code and nominal layout identity.
    let changed = ORIGINAL
        .replace("173", "137")
        .replace(
            "struct Sample { valid:bool, reading:i16, code:u8 }",
            "struct Sample { valid:bool, reading:i16, code:u8 }\nstruct Twin { valid:bool, reading:i16, code:u8 }",
        )
        .replace(
            "let peer:Vec<Sample>=vec_empty::<Sample>();",
            "let peer:Vec<Twin>=vec_empty::<Twin>();",
        );
    let other = proof(&changed);
    let other_graph = prepare_composed_byte_graph(&other).unwrap();
    let other_plan = prepare_composed_typed_machine_layout(&other_graph).unwrap();
    let second = compile_experimental_own_effect_object(&other_plan, TypedVector).unwrap();
    assert_ne!(first.bytes(), second.bytes());
    assert_ne!(
        first.machine_descriptor().shapes,
        second.machine_descriptor().shapes
    );
    assert!(second.check_binding(&other_plan, TypedVector).is_ok());
    assert!(matches!(
        first.check_binding(&other_plan, TypedVector),
        Err(OwnO0Error::BindingRejected(_))
    ));

    // Structurally identical separate plan is not the retained token.
    let duplicate = prepare_composed_typed_machine_layout(&g).unwrap();
    assert!(matches!(
        first.check_binding(&duplicate, TypedVector),
        Err(OwnO0Error::BindingRejected(_))
    ));
    let repeat = compile_experimental_own_effect_object(&plan, TypedVector).unwrap();
    assert_eq!(repeat.bytes(), first.bytes());
    assert_eq!(repeat.machine_descriptor(), first.machine_descriptor());
}
