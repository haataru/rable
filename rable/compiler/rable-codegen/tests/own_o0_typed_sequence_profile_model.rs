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
    let p = proof(BOTH);
    assert_eq!(classify(&p).unwrap(), R::SingleMixed);
    let summary = validate(&p).unwrap();
    assert_eq!(summary.route(), R::SingleMixed);
    assert_eq!(summary.modeled_normal_status(), 41);
    assert_eq!(summary.history_counts(), (2, 0, 1));
    summary.check_proof_identity(&p, R::SingleMixed).unwrap();
    assert!(matches!(
        summary.check_proof_identity(&p, R::ComposedMixed),
        Err(OwnO0Error::BindingRejected(_))
    ));
    // Dormant stored-site mutation selects Mixed even when not executed;
    // the original graph rejects its oversized reserve, never routes to Pop.
    let p = proof(&dormant);
    assert_eq!(classify(&p).unwrap(), R::SingleMixed);
    assert!(
        matches!(validate(&p), Err(OwnO0Error::RouteRejected(e)) if e.starts_with("typed Mixed byte graph: "))
    );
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

#[test]
fn original_profile_model_single_pop_replace_same_result_distinct_old_payload_and_source() {
    // Replace the returned old code in the original nominal source so success
    // agrees with Pop despite a different layout, mutation, and old payload.
    let same_status = REPLACE.replace("137", "93");
    for (s, route, status) in [
        (POP, R::SinglePop, 93),
        (REPLACE, R::SingleReplace, 137),
        (&same_status, R::SingleReplace, 93),
    ] {
        let p = proof(s);
        assert_eq!(classify(&p).unwrap(), route);
        let report = validate(&p).unwrap();
        assert_eq!(report.route(), route);
        assert_eq!(report.max_growth_responses(), 1);
        assert_eq!(report.history_counts(), (2, 0, 1));
        assert_eq!(report.modeled_normal_status(), status);
        assert_eq!(
            report.checked_full_statuses(),
            &BTreeSet::from([17, status])
        );
        report.check_proof_identity(&p, route).unwrap();
        assert!(matches!(
            report.check_proof_identity(&proof(s), route),
            Err(OwnO0Error::BindingRejected(_))
        ));
        let other = if route == R::SinglePop {
            R::SingleReplace
        } else {
            R::SinglePop
        };
        assert!(matches!(
            report.check_proof_identity(&p, other),
            Err(OwnO0Error::BindingRejected(_))
        ));
    }
}

#[test]
fn original_profile_model_selected_single_mutation_graph_refuses_dynamic_sites_before_link() {
    let pop = POP.replace(
        "let ready:bool=vec_try_reserve(&mut codes,1);",
        "let target:u64=1;let ready:bool=vec_try_reserve(&mut codes,target);",
    );
    let replace = REPLACE.replace(
        "match vec_try_replace(&mut rows,0,next)",
        "let index:u64=0;match vec_try_replace(&mut rows,index,next)",
    );
    assert_ne!(pop, POP);
    assert_ne!(replace, REPLACE);
    for (s, route, expected) in [
        (&pop, R::SinglePop, "typed Pop byte graph: "),
        (&replace, R::SingleReplace, "typed Replace byte graph: "),
    ] {
        let p = proof(s);
        assert_eq!(classify(&p).unwrap(), route);
        assert!(
            matches!(validate(&p),Err(OwnO0Error::RouteRejected(e)) if e.starts_with(expected))
        );
    }
}

#[test]
fn original_profile_model_single_mixed_different_old_payload_same_result_and_exact_proof() {
    // Different old Replace payload but same final Pop result. The actual
    // held image must be checked against each source independently.
    let changed = BOTH.replace(
        "vec_try_push(&mut codes,93)",
        "vec_try_push(&mut codes,173)",
    );
    assert_ne!(changed, BOTH);
    let original = proof(BOTH);
    let distinct = proof(&changed);
    for p in [&original, &distinct] {
        assert_eq!(classify(p).unwrap(), R::SingleMixed);
        let report = validate(p).unwrap();
        assert_eq!(report.route(), R::SingleMixed);
        assert_eq!(report.max_growth_responses(), 1);
        assert_eq!(report.history_counts(), (2, 0, 1));
        assert_eq!(report.modeled_normal_status(), 41);
        assert_eq!(report.checked_full_statuses(), &BTreeSet::from([17, 41]));
        report.check_proof_identity(p, R::SingleMixed).unwrap();
        let other = if std::ptr::eq(p, &original) {
            &distinct
        } else {
            &original
        };
        assert!(matches!(
            report.check_proof_identity(other, R::SingleMixed),
            Err(OwnO0Error::BindingRejected(_))
        ));
        for route in [
            R::SingleOrdinary,
            R::SinglePop,
            R::SingleReplace,
            R::ComposedOrdinary,
            R::ComposedMixed,
        ] {
            assert!(matches!(
                report.check_proof_identity(p, route),
                Err(OwnO0Error::BindingRejected(_))
            ));
        }
    }
}

#[test]
fn original_profile_model_selected_single_mixed_dynamic_sites_fail_before_link() {
    let index = BOTH.replace(
        "match vec_try_replace(&mut codes,0,41)",
        "let index:u64=0;match vec_try_replace(&mut codes,index,41)",
    );
    let reserve = BOTH.replace(
        "let ready:bool=vec_try_reserve(&mut codes,1);",
        "let target:u64=1;let ready:bool=vec_try_reserve(&mut codes,target);",
    );
    for s in [&index, &reserve] {
        assert_ne!(s, BOTH);
        let p = proof(s);
        assert_eq!(classify(&p).unwrap(), R::SingleMixed);
        assert!(
            matches!(validate(&p), Err(OwnO0Error::RouteRejected(e)) if e.starts_with("typed Mixed byte graph: "))
        );
    }
}
