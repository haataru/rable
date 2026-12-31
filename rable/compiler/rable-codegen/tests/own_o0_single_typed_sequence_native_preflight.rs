#![cfg(all(
    feature = "own-o0-single-typed-sequence-native-preflight",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, OwnO0OriginalTypedSequenceRoute as R,
    with_experimental_own_original_single_typed_sequence_model_artifact as with_artifact,
};
use rable_logic::{VerifiedSequenceModule, verify_sequence_module};
use rable_mir::owned_sequence;
use std::time::Duration;
const ZERO: &str = include_str!("../../../examples/closed-typed-sequence/zero-growth.rb");
const SIGNED: &str = include_str!("../../../examples/closed-typed-sequence/signed-scalar.rb");
const NOMINAL: &str = include_str!("../../../examples/closed-typed-sequence/distinct-records.rb");
const POP: &str = include_str!("../../../examples/closed-typed-sequence/pop-status.rb");
const REPLACE: &str = include_str!("../../../examples/closed-typed-sequence/replace-sample.rb");
const MIXED: &str = include_str!("../../../examples/closed-typed-sequence/mixed-status.rb");
const COMPOSED: &str = include_str!("../../../examples/closed-typed-sequence/composed-mixed.rb");
fn proof(source: &str) -> VerifiedSequenceModule {
    verify_sequence_module(
        &owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap(),
    )
    .unwrap()
}

#[test]
fn exact_native_preflight_original_three_routes_held_model_and_descriptor_expectations_no_launch() {
    let nominal = NOMINAL.replace("149", "73");
    for (s, route, counts, status, growth, stdin, fsize) in [
        (
            ZERO,
            R::SingleOrdinary,
            (1, 0, 0),
            157,
            0,
            b"".as_slice(),
            None,
        ),
        (
            SIGNED,
            R::SingleOrdinary,
            (4, 1, 2),
            73,
            2,
            b"".as_slice(),
            None,
        ),
        (
            &nominal,
            R::SingleOrdinary,
            (4, 1, 2),
            73,
            2,
            b"".as_slice(),
            None,
        ),
        (
            POP,
            R::SinglePop,
            (2, 0, 1),
            93,
            1,
            b"unused typed mutation input".as_slice(),
            Some(4096),
        ),
        (
            REPLACE,
            R::SingleReplace,
            (2, 0, 1),
            137,
            1,
            b"unused typed mutation input".as_slice(),
            Some(4096),
        ),
    ] {
        let p = proof(s);
        let detached = proof(s);
        with_artifact(&p, |artifact| {
            let data = artifact.native_preflight_data(&p, route)?;
            assert_eq!(data.route(), route);
            assert_eq!(data.history_counts(), counts);
            assert_eq!(data.expected_normal_exit(), status);
            assert_eq!(data.modeled_full_exit_arg(), u64::from(status));
            assert!(data.modeled_instruction_count() > 0);
            assert!(data.retained_image_len() > 0);
            assert_eq!(data.modeled_allocation_consumption(), (growth, 0));
            assert_eq!(data.expected_stdin_contents(), stdin);
            assert_eq!(data.expected_stdin_offset(), 0);
            assert_eq!(data.expected_output_lengths(), (0, 0));
            assert_eq!(data.legacy_deadline(), Duration::from_secs(5));
            assert_eq!(data.legacy_core_limit(), 0);
            assert_eq!(data.legacy_file_size_limit(), fsize);
            assert!(matches!(
                data.check_binding(&detached, route),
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
                if wrong != route {
                    assert!(matches!(
                        data.check_binding(&p, wrong),
                        Err(OwnO0Error::BindingRejected(_))
                    ));
                    assert!(matches!(
                        artifact.native_preflight_data(&p, wrong),
                        Err(OwnO0Error::BindingRejected(_))
                    ));
                }
            }
            assert!(matches!(
                artifact.native_preflight_data(&detached, route),
                Err(OwnO0Error::BindingRejected(_))
            ));
            data.check_binding(&p, route)?;
            data.check_binding(&p, route)?;
            Ok(())
        })
        .unwrap();
    }
}

#[test]
fn exact_native_preflight_mixed_policy_is_not_native_and_invalid_sources_do_not_retry_no_launch() {
    let p = proof(MIXED);
    with_artifact(&p,|artifact| {
        assert!(matches!(artifact.native_preflight_data(&p,R::SingleMixed),Err(OwnO0Error::RouteRejected(e)) if e=="original single Mixed has no controlled native Build requirement"));
        artifact.check_binding(&p,R::SingleMixed)?;
        assert_eq!(artifact.report().modeled_normal_status(),41);
        Ok(())
    }).unwrap();
    let dynamic = POP.replace(
        "let ready:bool=vec_try_reserve(&mut codes,1);",
        "let target:u64=1;let ready:bool=vec_try_reserve(&mut codes,target);",
    );
    assert_ne!(dynamic, POP);
    for s in [dynamic.as_str(), COMPOSED] {
        let p = proof(s);
        let mut called = false;
        assert!(matches!(
            with_artifact(&p, |_| {
                called = true;
                Ok(())
            }),
            Err(OwnO0Error::RouteRejected(_))
        ));
        assert!(!called);
    }
}
