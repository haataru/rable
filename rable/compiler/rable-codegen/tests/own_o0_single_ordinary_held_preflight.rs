#![cfg(all(
    feature = "own-o0-single-ordinary-held-preflight",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, OwnO0OriginalTypedSequenceRoute as R,
    with_experimental_own_single_ordinary_held_preflight as check,
};
use rable_logic::{VerifiedSequenceModule, verify_sequence_module};
use rable_mir::owned_sequence;
use std::time::Duration;
const SCALAR: &str = include_str!("../../../examples/closed-typed-sequence/signed-scalar.rb");
const NOMINAL: &str = include_str!("../../../examples/closed-typed-sequence/distinct-records.rb");
const ZERO: &str = include_str!("../../../examples/closed-typed-sequence/zero-growth.rb");
const POP: &str = include_str!("../../../examples/closed-typed-sequence/pop-status.rb");
const REPLACE: &str = include_str!("../../../examples/closed-typed-sequence/replace-sample.rb");
const MIXED: &str = include_str!("../../../examples/closed-typed-sequence/mixed-status.rb");
const COMPOSED: &str = include_str!("../../../examples/closed-typed-sequence/composed-mixed.rb");
fn proof(s: &str) -> VerifiedSequenceModule {
    verify_sequence_module(&owned_sequence::lower_module(&rable_syntax::parse(s).unwrap()).unwrap())
        .unwrap()
}

#[test]
fn exact_ordinary_fresh_held_preflight_zero_scalar_nominal_no_launch() {
    let nominal = NOMINAL.replace("149", "73");
    for (s, counts, exit, growth) in [
        (ZERO, (1, 0, 0), 157, 0),
        (SCALAR, (4, 1, 2), 73, 2),
        (&nominal, (4, 1, 2), 73, 2),
    ] {
        let p = proof(s);
        let detached = proof(s);
        check(&p, |d| {
            assert_eq!(d.route(), R::SingleOrdinary);
            assert_eq!(d.history_counts(), counts);
            assert_eq!(d.expected_normal_exit(), exit);
            assert_eq!(d.modeled_allocation_consumption(), (growth, 0));
            assert!(d.modeled_instruction_count() > 0);
            assert_eq!(d.expected_stdin_contents(), b"");
            assert_eq!(d.expected_initial_offsets(), (0, 0, 0));
            assert_eq!(d.expected_output_lengths(), (0, 0));
            assert_eq!(d.legacy_deadline(), Duration::from_secs(5));
            assert_eq!(d.legacy_core_limit(), 0);
            assert_eq!(d.legacy_file_size_limit(), None);
            assert!(matches!(
                d.check_binding(&detached, R::SingleOrdinary),
                Err(OwnO0Error::BindingRejected(_))
            ));
            for wrong in [
                R::SinglePop,
                R::SingleReplace,
                R::SingleMixed,
                R::ComposedOrdinary,
                R::ComposedMixed,
            ] {
                assert!(matches!(
                    d.check_binding(&p, wrong),
                    Err(OwnO0Error::BindingRejected(_))
                ));
            }
            d.check_binding(&p, R::SingleOrdinary)?;
            d.check_binding(&p, R::SingleOrdinary)?;
            Ok(())
        })
        .unwrap();
    }
}

#[test]
fn exact_ordinary_held_preflight_refuses_other_routes_and_callback_no_retry() {
    let dynamic = SCALAR.replace(
        "let ready:bool=vec_try_reserve(&mut values,1);",
        "let target:u64=1;let ready:bool=vec_try_reserve(&mut values,target);",
    );
    assert_ne!(dynamic, SCALAR);
    for s in [POP, REPLACE, MIXED, COMPOSED, dynamic.as_str()] {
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
    let p = proof(SCALAR);
    let mut calls = 0;
    let result: Result<(), _> = check(&p, |_| {
        calls += 1;
        Err(OwnO0Error::BindingRejected("callback sentinel".into()))
    });
    assert!(matches!(result,Err(OwnO0Error::BindingRejected(e)) if e=="callback sentinel"));
    assert_eq!(calls, 1);
}
