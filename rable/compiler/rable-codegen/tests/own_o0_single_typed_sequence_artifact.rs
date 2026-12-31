#![cfg(all(
    feature = "own-o0-single-typed-sequence-artifact",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, OwnO0OriginalTypedSequenceRoute as R,
    validate_experimental_own_original_typed_sequence_model as validate,
    with_experimental_own_original_single_typed_sequence_model_artifact as with_artifact,
};
use rable_logic::{VerifiedSequenceModule, verify_sequence_module};
use rable_mir::owned_sequence;
use std::collections::BTreeSet;

const ZERO: &str = include_str!("../../../examples/closed-typed-sequence/zero-growth.rb");
const SIGNED: &str = include_str!("../../../examples/closed-typed-sequence/signed-scalar.rb");
const NOMINAL: &str = include_str!("../../../examples/closed-typed-sequence/distinct-records.rb");
const POP: &str = include_str!("../../../examples/closed-typed-sequence/pop-status.rb");
const REPLACE: &str = include_str!("../../../examples/closed-typed-sequence/replace-sample.rb");
const MIXED: &str = include_str!("../../../examples/closed-typed-sequence/mixed-status.rb");
const COMPOSED: &str = include_str!("../../../examples/closed-typed-sequence/composed-mixed.rb");
const FACTORY: &str =
    include_str!("../../rable-logic/tests/fixtures/typed_sample_fresh_take_return.rb");

fn proof(s: &str) -> VerifiedSequenceModule {
    let source = owned_sequence::lower_module(&rable_syntax::parse(s).unwrap()).unwrap();
    verify_sequence_module(&source).unwrap()
}

#[test]
fn scoped_original_artifact_all_four_routes_repeat_same_closed_model_no_launch() {
    let changed = MIXED.replace(
        "vec_try_push(&mut codes,93)",
        "vec_try_push(&mut codes,173)",
    );
    let nominal = NOMINAL.replace("149", "73");
    for (s, route, k, counts, status, statuses) in [
        (
            ZERO,
            R::SingleOrdinary,
            0,
            (1, 0, 0),
            157,
            BTreeSet::from([157]),
        ),
        (
            SIGNED,
            R::SingleOrdinary,
            2,
            (4, 1, 2),
            73,
            BTreeSet::from([13, 29, 73]),
        ),
        (
            &nominal,
            R::SingleOrdinary,
            2,
            (4, 1, 2),
            73,
            BTreeSet::from([31, 37, 73]),
        ),
        (
            POP,
            R::SinglePop,
            1,
            (2, 0, 1),
            93,
            BTreeSet::from([17, 93]),
        ),
        (
            REPLACE,
            R::SingleReplace,
            1,
            (2, 0, 1),
            137,
            BTreeSet::from([17, 137]),
        ),
        (
            MIXED,
            R::SingleMixed,
            1,
            (2, 0, 1),
            41,
            BTreeSet::from([17, 41]),
        ),
        (
            &changed,
            R::SingleMixed,
            1,
            (2, 0, 1),
            41,
            BTreeSet::from([17, 41]),
        ),
    ] {
        let p = proof(s);
        let detached = proof(s);
        let mut calls = 0;
        let result = with_artifact(&p, |artifact| {
            calls += 1;
            let report = artifact.report();
            assert_eq!(report.route(), route);
            assert_eq!(report.max_growth_responses(), k);
            assert_eq!(report.history_counts(), counts);
            assert_eq!(report.modeled_normal_status(), status);
            assert_eq!(report.checked_full_statuses(), &statuses);
            assert!(matches!(
                artifact.check_binding(&detached, route),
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
                        artifact.check_binding(&p, wrong),
                        Err(OwnO0Error::BindingRejected(_))
                    ));
                }
            }
            artifact.check_binding(&p, route)?;
            artifact.check_binding(&p, route)?;
            Ok((report.history_counts(), report.modeled_normal_status()))
        })
        .unwrap();
        assert_eq!(calls, 1);
        assert_eq!(result, (counts, status));
    }
}

#[test]
fn scoped_original_artifact_rejects_composed_and_selected_invalid_before_callback() {
    let dormant=POP.replace("match vec_try_pop", "let dormant:bool=false; if dormant { let oversized:bool=vec_try_reserve(&mut codes,65); match vec_try_replace(&mut codes,0,9){ Option::<u8>::Some(prior)=>{}, Option::<u8>::None=>{}, } } else {} match vec_try_pop");
    let dynamic = MIXED.replace(
        "match vec_try_replace(&mut codes,0,41)",
        "let index:u64=0;match vec_try_replace(&mut codes,index,41)",
    );
    let reserve = SIGNED.replace(
        "let ready:bool=vec_try_reserve(&mut values,1);",
        "let target:u64=1;let ready:bool=vec_try_reserve(&mut values,target);",
    );
    assert_ne!(dormant, POP);
    assert_ne!(dynamic, MIXED);
    assert_ne!(reserve, SIGNED);
    for (s, prefix) in [
        (
            FACTORY,
            "original scoped artifact requires exactly one stored function",
        ),
        (
            COMPOSED,
            "original scoped artifact requires exactly one stored function",
        ),
        (&dormant, "typed Mixed byte graph: "),
        (&dynamic, "typed Mixed byte graph: "),
        (&reserve, "single typed machine preparation: "),
    ] {
        let p = proof(s);
        let mut called = false;
        assert!(
            matches!(with_artifact(&p, |_|{called=true;Ok(())}),Err(OwnO0Error::RouteRejected(e)) if e.starts_with(prefix))
        );
        assert!(!called);
    }
    // Existing composed normal model summaries still work unchanged.
    assert_eq!(
        validate(&proof(FACTORY)).unwrap().route(),
        R::ComposedOrdinary
    );
    assert_eq!(
        validate(&proof(COMPOSED)).unwrap().route(),
        R::ComposedMixed
    );
}

#[test]
fn scoped_original_artifact_callback_error_is_not_another_producer_or_callback() {
    let p = proof(MIXED);
    let mut calls = 0;
    let result = with_artifact(&p, |_| {
        calls += 1;
        Err::<(), _>(OwnO0Error::BindingRejected("callback stopped".into()))
    });
    assert!(matches!(result,Err(OwnO0Error::BindingRejected(e)) if e=="callback stopped"));
    assert_eq!(calls, 1);
}
