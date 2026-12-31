#![cfg(all(
    feature = "own-o0-single-mixed-build-data",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, OwnO0OriginalTypedSequenceRoute as R, OwnO0SingleMixedWitnessCounts as C,
    with_experimental_own_original_single_typed_sequence_model_artifact as with_artifact,
};
use rable_logic::{VerifiedSequenceModule, verify_sequence_module};
use rable_mir::owned_sequence;
const MIXED: &str = include_str!("../../../examples/closed-typed-sequence/mixed-status.rb");
const POP: &str = include_str!("../../../examples/closed-typed-sequence/pop-status.rb");
const REPLACE: &str = include_str!("../../../examples/closed-typed-sequence/replace-sample.rb");
const ORDINARY: &str = include_str!("../../../examples/closed-typed-sequence/signed-scalar.rb");
const COMPOSED: &str = include_str!("../../../examples/closed-typed-sequence/composed-mixed.rb");
fn proof(source: &str) -> VerifiedSequenceModule {
    verify_sequence_module(
        &owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap(),
    )
    .unwrap()
}

#[test]
fn original_single_mixed_build_data_replays_same_bound_models_only_no_launch() {
    let other = MIXED.replace(
        "vec_try_push(&mut codes,93)",
        "vec_try_push(&mut codes,173)",
    );
    let p = proof(MIXED);
    let q = proof(&other);
    for (checked, detached) in [(&p, &q), (&q, &p)] {
        with_artifact(checked, |artifact| {
            let data = artifact.mixed_build_data(checked, R::SingleMixed)?;
            assert_eq!(data.history_counts(), (2, 0, 1));
            assert_eq!(data.modeled_normal_status(), 41);
            assert_eq!(
                data.witness_counts(),
                C {
                    pop_some: 1,
                    pop_none: 0,
                    replace_some: 1,
                    replace_none: 1,
                    old_payload_bytes: 2,
                    unchanged_peer_snapshots: 0,
                    retired_owners: 2
                }
            );
            data.check_binding(checked, R::SingleMixed)?;
            data.check_binding(checked, R::SingleMixed)?;
            assert!(matches!(
                data.check_binding(detached, R::SingleMixed),
                Err(OwnO0Error::BindingRejected(_))
            ));
            assert!(matches!(
                artifact.mixed_build_data(detached, R::SingleMixed),
                Err(OwnO0Error::BindingRejected(_))
            ));
            for wrong in [
                R::SingleOrdinary,
                R::SinglePop,
                R::SingleReplace,
                R::ComposedOrdinary,
                R::ComposedMixed,
            ] {
                assert!(matches!(
                    data.check_binding(checked, wrong),
                    Err(OwnO0Error::BindingRejected(_))
                ));
                assert!(matches!(
                    artifact.mixed_build_data(checked, wrong),
                    Err(OwnO0Error::BindingRejected(_))
                ));
            }
            Ok(())
        })
        .unwrap();
    }
}

#[test]
fn original_single_mixed_build_data_refuses_other_original_routes_and_invalid_sources_no_launch() {
    for (s, route) in [
        (ORDINARY, R::SingleOrdinary),
        (POP, R::SinglePop),
        (REPLACE, R::SingleReplace),
    ] {
        let p = proof(s);
        with_artifact(&p,|artifact| {
            assert!(matches!(artifact.mixed_build_data(&p,route),Err(OwnO0Error::RouteRejected(e)) if e=="original single Mixed model-only Build data requires both stored operations"));
            artifact.check_binding(&p,route)?;
            #[cfg(feature="own-o0-single-typed-sequence-native-preflight")]
            artifact.native_preflight_data(&p,route)?.check_binding(&p,route)?;
            Ok(())
        }).unwrap();
    }
    let dynamic = MIXED.replace(
        "match vec_try_replace(&mut codes,0,41)",
        "let index:u64=0;match vec_try_replace(&mut codes,index,41)",
    );
    assert_ne!(dynamic, MIXED);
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

#[test]
fn original_single_mixed_build_data_admits_zero_growth_and_dormant_stored_mutation_no_launch() {
    let dormant=MIXED.replace("result==17 || result==41","result==17 || result==93")
        .replace(" match vec_try_replace(&mut codes,18446744073709551615,17)", " let dormant:bool=false; if dormant { match vec_try_replace(&mut codes,18446744073709551615,17)")
        .replace(" match vec_try_pop(&mut codes)", " } else {} match vec_try_pop(&mut codes)");
    assert_ne!(dormant, MIXED);
    let zero = r#"#[verified] fn main()->u8 effects [Alloc] ensures{result==47}
    { let mut values:Vec<u8>=vec_empty::<u8>();
      match vec_try_pop(&mut values){ Option::<u8>::Some(x)=>{vec_drop(values);return 99;},Option::<u8>::None=>{}, }
      match vec_try_replace(&mut values,0,9){ Option::<u8>::Some(x)=>{vec_drop(values);return 99;},Option::<u8>::None=>{}, }
      vec_drop(values);return 47;
    }"#;
    for (s, counts, status, witness) in [
        (
            dormant.as_str(),
            (2, 0, 1),
            93,
            C {
                pop_some: 1,
                pop_none: 0,
                replace_some: 0,
                replace_none: 0,
                old_payload_bytes: 1,
                unchanged_peer_snapshots: 0,
                retired_owners: 2,
            },
        ),
        (
            zero,
            (1, 0, 0),
            47,
            C {
                pop_some: 0,
                pop_none: 1,
                replace_some: 0,
                replace_none: 1,
                old_payload_bytes: 0,
                unchanged_peer_snapshots: 0,
                retired_owners: 1,
            },
        ),
    ] {
        let p = proof(s);
        with_artifact(&p, |artifact| {
            let data = artifact.mixed_build_data(&p, R::SingleMixed)?;
            assert_eq!(data.history_counts(), counts);
            assert_eq!(data.modeled_normal_status(), status);
            assert_eq!(data.witness_counts(), witness);
            data.check_binding(&p, R::SingleMixed)?;
            Ok(())
        })
        .unwrap();
    }
}
