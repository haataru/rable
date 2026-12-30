#![cfg(all(
    any(feature = "legacy-cranelift", feature = "own-o0-typed-mutation-model"),
    target_os = "linux",
    target_arch = "x86_64"
))]

// Normal dependency, no fixture emitter, linking, model callback or publication.
use rable_codegen::typed_mutation_profile;
use rable_logic::{TypedMutationProfile as Profile, verify_sequence_module};
use rable_mir::owned_sequence::{self, Exit};

const POP: &str = include_str!("../../../examples/closed-typed-sequence/pop-status.rb");
const REPLACE: &str = include_str!("../../../examples/closed-typed-sequence/replace-sample.rb");
const MIXED: &str = include_str!("../../../examples/closed-typed-sequence/mixed-status.rb");
const NONE: &str = include_str!("../../../examples/closed-typed-sequence/zero-growth.rb");
const COMPOSED: &str = include_str!("../../../examples/closed-typed-sequence/composed-mixed.rb");

#[test]
fn exact_original_single_profile_classifies_all_stored_exits_without_admission() {
    for (source, expected) in [
        (NONE, None),
        (POP, Some(Profile::Pop)),
        (REPLACE, Some(Profile::Replace)),
        (MIXED, Some(Profile::Mixed)),
    ] {
        let source = owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
        let proof = verify_sequence_module(&source).unwrap();
        assert_eq!(typed_mutation_profile(&proof).unwrap(), expected);
    }

    // Original CLI negative fixture: the replacement and oversized reserve
    // are both stored but unreachable. Classify them anyway; do not infer
    // a Pop profile or use the proof's reachable result to select an emitter.
    let dormant = POP.replace("match vec_try_pop", "let dormant:bool=false; if dormant { let oversized:bool=vec_try_reserve(&mut codes,65); match vec_try_replace(&mut codes,0,9){ Option::<u8>::Some(prior)=>{}, Option::<u8>::None=>{}, } } else {} match vec_try_pop");
    assert_ne!(dormant, POP);
    let source = owned_sequence::lower_module(&rable_syntax::parse(&dormant).unwrap()).unwrap();
    let proof = verify_sequence_module(&source).unwrap();
    assert!(
        proof.module().functions[0]
            .blocks
            .iter()
            .any(|b| matches!(b.exit, Exit::TryReplace { .. }))
    );
    assert_eq!(
        typed_mutation_profile(&proof).unwrap(),
        Some(Profile::Mixed)
    );
    assert!(rable_logic::prepare_byte_mixed_graph(&proof).is_err());

    let source = owned_sequence::lower_module(&rable_syntax::parse(COMPOSED).unwrap()).unwrap();
    let proof = verify_sequence_module(&source).unwrap();
    assert_eq!(
        typed_mutation_profile(&proof).unwrap_err(),
        "typed mutation classification requires exactly one stored function"
    );
    assert!(rable_codegen::composed_mixed_mutation_profile(&proof).unwrap());
}
