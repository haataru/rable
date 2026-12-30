#![cfg(all(
    feature = "own-o0-typed-sequence-profile-model",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, OwnO0OriginalTypedSequenceRoute as R,
    classify_experimental_own_original_typed_sequence as classify,
    validate_experimental_own_original_typed_sequence_model as validate,
};
use rable_logic::{VerifiedSequenceModule, verify_sequence_module};
use rable_mir::owned_sequence;
use std::collections::BTreeSet;

const FACTORY: &str =
    include_str!("../../rable-logic/tests/fixtures/typed_sample_fresh_take_return.rb");
const MIXED: &str = include_str!("../../../examples/closed-typed-sequence/composed-mixed.rb");
const SINGLE: &str = include_str!("../../../examples/closed-typed-sequence/zero-growth.rb");
const POP: &str = include_str!("../../../examples/closed-typed-sequence/pop-status.rb");
const REPLACE: &str = include_str!("../../../examples/closed-typed-sequence/replace-sample.rb");
const BOTH: &str = include_str!("../../../examples/closed-typed-sequence/mixed-status.rb");

fn proof(s: &str) -> VerifiedSequenceModule {
    let source = owned_sequence::lower_module(&rable_syntax::parse(s).unwrap()).unwrap();
    verify_sequence_module(&source).unwrap()
}

#[test]
fn original_profile_model_compares_two_distinct_composed_sources_and_all_schedules() {
    // All-available paths return 83 in both programs; failure statuses and
    // short prefixes differ. A single terminal status cannot select a route.
    for (s, route, k, counts, statuses) in [
        (
            FACTORY.replace("173", "83"),
            R::ComposedOrdinary,
            2,
            (4, 1, 2),
            BTreeSet::from([17, 83]),
        ),
        (
            MIXED.replace("41", "83"),
            R::ComposedMixed,
            3,
            (8, 4, 3),
            BTreeSet::from([17, 19, 83]),
        ),
    ] {
        let p = proof(&s);
        assert_eq!(classify(&p).unwrap(), route);
        let model = validate(&p).unwrap();
        assert_eq!(model.route(), route);
        assert_eq!(model.history_counts(), counts);
        assert_eq!(model.max_growth_responses(), k);
        assert_eq!(model.modeled_normal_status(), 83);
        assert_eq!(model.checked_full_statuses(), &statuses);
        model.check_proof_identity(&p, route).unwrap();
        assert!(matches!(
            model.check_proof_identity(&proof(&s), route),
            Err(OwnO0Error::BindingRejected(_))
        ));
        assert!(matches!(
            model.check_proof_identity(&p, R::SingleOrdinary),
            Err(OwnO0Error::BindingRejected(_))
        ));
    }
}

#[test]
fn original_profile_model_never_substitutes_composed_authority_for_single_frame() {
    let dormant=POP.replace("match vec_try_pop", "let dormant:bool=false; if dormant { let oversized:bool=vec_try_reserve(&mut codes,65); match vec_try_replace(&mut codes,0,9){ Option::<u8>::Some(prior)=>{}, Option::<u8>::None=>{}, } } else {} match vec_try_pop");
    assert_ne!(dormant, POP);
    for (s, route) in [
        (POP, R::SinglePop),
        (REPLACE, R::SingleReplace),
        (BOTH, R::SingleMixed),
        (&dormant, R::SingleMixed),
    ] {
        let p = proof(s);
        assert_eq!(classify(&p).unwrap(), route);
        assert!(
            matches!(validate(&p),Err(OwnO0Error::RouteRejected(e)) if e==format!("original {route:?} typed-sequence model unavailable"))
        );
    }
}

#[test]
fn original_profile_model_keeps_one_kind_composed_rejection_before_any_preparation() {
    let one_kind=MIXED.replace("\r\n","\n").replace("match vec_try_pop(&mut returned){\n        Option::<Sample>::Some(item)=>{let code:u8=item.code;vec_drop(returned);vec_drop(peers);return code;},\n        Option::<Sample>::None=>{vec_drop(returned);vec_drop(peers);return 99;},\n    }","let remaining:Sample=vec_at(&returned,0);let code:u8=remaining.code;vec_drop(returned);vec_drop(peers);return code;");
    assert!(!one_kind.contains("vec_try_pop"));
    let p = proof(&one_kind);
    let expected = "multi-function typed mutation requires both stored operation kinds; one-kind composed mutation is unsupported";
    assert_eq!(classify(&p).unwrap_err(), expected);
    assert!(matches!(validate(&p),Err(OwnO0Error::RouteRejected(e)) if e==expected));
}

#[test]
fn original_profile_model_keeps_selected_composed_graph_failure_without_retry() {
    // The source is proved, and has both operations; this model requires a
    // literal Replace index. Reject that one selected graph before linking.
    let s = MIXED.replace(
        "match vec_try_replace(&mut buffer,0,next)",
        "let idx:u64=0;match vec_try_replace(&mut buffer,idx,next)",
    );
    assert_ne!(s, MIXED);
    let p = proof(&s);
    assert_eq!(classify(&p).unwrap(), R::ComposedMixed);
    assert!(
        matches!(validate(&p), Err(OwnO0Error::RouteRejected(e)) if e.starts_with("composed mutation graph: "))
    );
}

#[test]
fn original_profile_model_single_ordinary_uses_own_linked_source_for_all_histories() {
    const SIGNED: &str = include_str!("../../../examples/closed-typed-sequence/signed-scalar.rb");
    const RECORDS: &str =
        include_str!("../../../examples/closed-typed-sequence/distinct-records.rb");
    // Same success status in both nonzero programs, different nominal layouts,
    // owner histories, and allocation denial outcomes. No composed substitute.
    let records = RECORDS.replace("149", "73");
    for (s, k, counts, status, statuses) in [
        (SINGLE, 0, (1, 0, 0), 157, BTreeSet::from([157])),
        (SIGNED, 2, (4, 1, 2), 73, BTreeSet::from([13, 29, 73])),
        (&records, 2, (4, 1, 2), 73, BTreeSet::from([31, 37, 73])),
    ] {
        let p = proof(s);
        assert_eq!(classify(&p).unwrap(), R::SingleOrdinary);
        let model = validate(&p).unwrap();
        assert_eq!(model.route(), R::SingleOrdinary);
        assert_eq!(model.max_growth_responses(), k);
        assert_eq!(model.history_counts(), counts);
        assert_eq!(model.modeled_normal_status(), status);
        assert_eq!(model.checked_full_statuses(), &statuses);
        model.check_proof_identity(&p, R::SingleOrdinary).unwrap();
        assert!(matches!(
            model.check_proof_identity(&proof(s), R::SingleOrdinary),
            Err(OwnO0Error::BindingRejected(_))
        ));
        assert!(matches!(
            model.check_proof_identity(&p, R::ComposedOrdinary),
            Err(OwnO0Error::BindingRejected(_))
        ));
    }
}

#[test]
fn original_profile_model_keeps_selected_single_machine_failure_without_retry() {
    let source = include_str!("../../../examples/closed-typed-sequence/signed-scalar.rb");
    let changed = source.replace(
        "let ready:bool=vec_try_reserve(&mut values,1);",
        "let target:u64=1;let ready:bool=vec_try_reserve(&mut values,target);",
    );
    assert_ne!(source, changed);
    let p = proof(&changed);
    assert_eq!(classify(&p).unwrap(), R::SingleOrdinary);
    assert!(
        matches!(validate(&p), Err(OwnO0Error::RouteRejected(e)) if e.starts_with("single typed machine preparation: "))
    );
}
