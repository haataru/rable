#![cfg(all(
    feature = "own-o0-single-mutation-held-preflight",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, OwnO0OriginalTypedSequenceRoute as R,
    with_experimental_own_single_mutation_held_preflight as check,
};
use rable_logic::{VerifiedSequenceModule, verify_sequence_module};
use rable_mir::owned_sequence;
use std::time::Duration;
const POP: &str = include_str!("../../../examples/closed-typed-sequence/pop-status.rb");
const REPLACE: &str = include_str!("../../../examples/closed-typed-sequence/replace-sample.rb");
const MIXED: &str = include_str!("../../../examples/closed-typed-sequence/mixed-status.rb");
const ORDINARY: &str = include_str!("../../../examples/closed-typed-sequence/signed-scalar.rb");
const COMPOSED: &str = include_str!("../../../examples/closed-typed-sequence/composed-mixed.rb");
fn proof(s: &str) -> VerifiedSequenceModule {
    verify_sequence_module(&owned_sequence::lower_module(&rable_syntax::parse(s).unwrap()).unwrap())
        .unwrap()
}

#[test]
fn exact_one_kind_held_preflight_pop_replace_initial_data_only_no_launch() {
    for (s, r, status) in [(POP, R::SinglePop, 93), (REPLACE, R::SingleReplace, 137)] {
        let p = proof(s);
        let detached = proof(s);
        check(&p, |data| {
            assert_eq!(data.route(), r);
            assert_eq!(data.history_counts(), (2, 0, 1));
            assert_eq!(data.expected_normal_exit(), status);
            assert_eq!(data.modeled_allocation_consumption(), (1, 0));
            assert!(data.modeled_instruction_count() > 0);
            assert_eq!(
                data.expected_stdin_contents(),
                b"unused typed mutation input"
            );
            assert_eq!(data.expected_initial_offsets(), (0, 0, 0));
            assert_eq!(data.expected_output_lengths(), (0, 0));
            assert_eq!(data.legacy_deadline(), Duration::from_secs(5));
            assert_eq!(data.legacy_core_limit(), 0);
            assert_eq!(data.legacy_file_size_limit(), 4096);
            assert!(matches!(
                data.check_binding(&detached, r),
                Err(OwnO0Error::BindingRejected(_))
            ));
            for wrong in [
                R::SingleOrdinary,
                R::SinglePop,
                R::SingleReplace,
                R::SingleMixed,
                R::ComposedOrdinary,
                R::ComposedMixed,
            ] {
                if wrong != r {
                    assert!(matches!(
                        data.check_binding(&p, wrong),
                        Err(OwnO0Error::BindingRejected(_))
                    ));
                }
            }
            data.check_binding(&p, r)?;
            data.check_binding(&p, r)?;
            Ok(())
        })
        .unwrap();
    }
}
#[test]
fn exact_one_kind_held_preflight_refuses_unselected_invalid_and_callback_no_retry() {
    let dynamic = POP.replace(
        "let ready:bool=vec_try_reserve(&mut codes,1);",
        "let target:u64=1;let ready:bool=vec_try_reserve(&mut codes,target);",
    );
    assert_ne!(dynamic, POP);
    for s in [MIXED, ORDINARY, COMPOSED, dynamic.as_str()] {
        let p = proof(s);
        let mut called = false;
        assert!(matches!(
            check(&p, |_| {
                called = true;
                Ok(())
            }),
            Err(OwnO0Error::RouteRejected(_))
        ));
        assert!(!called);
    }
    let p = proof(POP);
    let mut calls = 0;
    let outcome: Result<(), _> = check(&p, |_| {
        calls += 1;
        Err(OwnO0Error::BindingRejected("callback sentinel".into()))
    });
    assert!(matches!(outcome,Err(OwnO0Error::BindingRejected(e)) if e=="callback sentinel"));
    assert_eq!(calls, 1);
}
