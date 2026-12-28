use rable_logic::{
    canonical_pure::verify_canonical_pure,
    canonical_resource::{CanonicalResourceError, verify_canonical_resource},
};
use rable_mir::canonical_program::lower_source;
use rable_semantics::{
    byte_vec::Value,
    resource_reference::{Completion, Fault, Incomplete, ReserveResponse as R},
};
const SOURCE: &str =
    include_str!("../../rable-semantics/tests/fixtures/canonical_resource_history.rb");

#[test]
fn exact_closed_response_tree_and_pure_owner_composition() {
    let source = lower_source(SOURCE).unwrap();
    let pure = verify_canonical_pure(&source).unwrap();
    let proof = verify_canonical_resource(&pure).unwrap();
    assert!(std::ptr::eq(proof.pure(), &pure));
    assert!(std::ptr::eq(proof.graph(), &source));
    assert_eq!(proof.complete_histories(), 3);
    assert_eq!(proof.shorter_histories(), 2);
    assert_eq!(proof.histories().len(), 5);
    for (responses, expected) in [
        (
            vec![],
            Completion::Incomplete(Incomplete::MissingReserveResponse),
        ),
        (
            vec![R::Available],
            Completion::Incomplete(Incomplete::MissingReserveResponse),
        ),
        (
            vec![R::Available, R::Available],
            Completion::Returned(Value::U64(73)),
        ),
        (
            vec![R::Available, R::Denied],
            Completion::Returned(Value::U64(0)),
        ),
        (vec![R::Denied], Completion::Returned(Value::U64(0))),
    ] {
        let history = proof
            .histories()
            .iter()
            .find(|h| h.responses() == responses)
            .unwrap();
        let observation = history.observation();
        assert_eq!(observation.resource.report.completion, expected);
        if expected == Completion::Returned(Value::U64(73)) {
            let [call] = observation.ordinary_calls.as_slice() else {
                panic!("ordinary call absent")
            };
            assert_eq!(call.arguments, [Value::U64(1)]);
            assert_eq!(call.result, Value::U64(73));
            assert_eq!(call.live.len(), 2);
            assert_eq!(call.live[0].bytes, [42]);
            assert_eq!(call.live[1].capacity, 2);
            assert!(call.ordinary_fuel_used > 0);
        } else {
            assert!(observation.ordinary_calls.is_empty());
        }
    }
}
#[test]
fn false_reachable_resource_postcondition_refuses_finite_proof() {
    let wrong = SOURCE.replace(
        "fn main()->u64 effects [Alloc] ensures {result==0||result==73}",
        "fn main()->u64 effects [Alloc] ensures {result==0}",
    );
    assert_ne!(wrong, SOURCE);
    let source = lower_source(&wrong).unwrap();
    let pure = verify_canonical_pure(&source).unwrap();
    assert!(matches!(
        verify_canonical_resource(&pure),
        Err(CanonicalResourceError::Fault {responses, completion: Completion::Fault(Fault::Postcondition)})
        if responses == [R::Available, R::Available]
    ));
}
#[test]
fn response_tree_bound_fails_closed_before_truncating_choices() {
    // All-available reaches nine strictly growing allocations before the
    // ordinary call. A bounded proof must reject, not discard that branch.
    let mut source = String::from(
        "#[verified] #[total] fn score(n:u64)->u64 ensures {result==n} {return n;} #[verified] fn main()->u64 effects [Alloc] ensures {result==0} {let mut v:Vec<u8> = vec_empty::<u8>();",
    );
    for i in 1..=9 {
        source.push_str(&format!("let ok{i}:bool=vec_try_reserve(&mut v,{i});"));
    }
    source.push_str("let result_code:u64=score(0); vec_drop(v); return result_code;}");
    let graph = lower_source(&source).unwrap();
    let pure = verify_canonical_pure(&graph).unwrap();
    assert!(matches!(
        verify_canonical_resource(&pure),
        Err(CanonicalResourceError::ResourceLimit)
    ));
}
