use rable_logic::{CanonicalTypedSequenceError, verify_canonical_typed_sequence};
use rable_mir::{canonical_program::sequence::lower_typed_source, owned_sequence::Value};
use rable_semantics::{
    owned_sequence_reference::ModuleCompletion, resource_reference::ReserveResponse as R,
};
const RECORD: &str = include_str!("../../rable-semantics/tests/fixtures/canonical_typed_record.rb");
const TEXT: &str = include_str!("../../rable-semantics/tests/fixtures/canonical_typed_text.rb");
const LOANS: &str = include_str!("../../rable-semantics/tests/fixtures/canonical_typed_loans.rb");
#[test]
fn exact_typed_record_text_and_loan_proofs_match_independent_full_and_short_histories() {
    for (source, result) in [
        (RECORD, Value::U64(73)),
        (TEXT, Value::U8(42)),
        (LOANS, Value::U8(42)),
    ] {
        let graph = lower_typed_source(source).unwrap();
        let proof = verify_canonical_typed_sequence(&graph).unwrap();
        assert!(std::ptr::eq(proof.graph(), &graph));
        assert_eq!(proof.ordinary_proof().program(), graph.pure_program());
        assert_eq!(proof.histories().len(), 3);
        let full = proof
            .histories()
            .iter()
            .find(|h| h.responses() == [R::Available])
            .unwrap();
        assert_eq!(
            full.reference().resource.completion,
            ModuleCompletion::Returned(Some(result))
        );
        assert!(full.reference().resource.live.is_empty());
        assert!(!full.proof_events().is_empty());
        assert!(
            full.reference()
                .ordinary_calls
                .iter()
                .all(|c| c.used_fuel > 0 && c.live.len() == 2)
        );
        let short = proof
            .histories()
            .iter()
            .find(|h| h.responses().is_empty())
            .unwrap();
        assert!(short.reference().missing_reserve.is_some());
        assert!(proof.proof_work() > 0);
    }
}
#[test]
fn typed_canonical_two_growth_tree_retains_pure_call_in_intermediate_short_history() {
    let source=LOANS.replace("let readings:Vec<Reading>=vec_empty::<Reading>();","let mut readings:Vec<Reading>=vec_empty::<Reading>();")
 .replace("let answer:u8=inspect(&readings,&mut limits);","let ready:bool=vec_try_reserve(&mut readings,1);if ready{}else{vec_drop(readings);vec_drop(limits);return 99;} let answer:u8=inspect(&readings,&mut limits);");
    let graph = lower_typed_source(&source).unwrap();
    let proof = verify_canonical_typed_sequence(&graph).unwrap();
    assert_eq!(proof.histories().len(), 5);
    for schedule in [
        vec![],
        vec![R::Denied],
        vec![R::Available],
        vec![R::Available, R::Denied],
        vec![R::Available, R::Available],
    ] {
        assert!(proof.histories().iter().any(|h| h.responses() == schedule));
    }
    let short = proof
        .histories()
        .iter()
        .find(|h| h.responses() == [R::Available])
        .unwrap();
    assert_eq!(short.reference().ordinary_calls.len(), 1);
    let boundary = short.reference().missing_reserve.as_ref().unwrap();
    assert_eq!(boundary.live, short.reference().ordinary_calls[0].live);
    assert_eq!(boundary.site.activation, 1);
}
#[test]
fn false_pure_and_resource_contracts_cannot_issue_typed_canonical_proof() {
    let ordinary = RECORD.replace(
        "fn score(n:u64)->u64 ensures{result==0||result==73}",
        "fn score(n:u64)->u64 ensures{result==5}",
    );
    assert_ne!(ordinary, RECORD);
    let graph = lower_typed_source(&ordinary).unwrap();
    assert!(matches!(
        verify_canonical_typed_sequence(&graph),
        Err(CanonicalTypedSequenceError::OrdinaryProof(_))
    ));
    let resource = LOANS.replace(
        "fn main()->u8 effects [Alloc] ensures{result==42||result==99}",
        "fn main()->u8 effects [Alloc] ensures{result==7}",
    );
    assert_ne!(resource, LOANS);
    let graph = lower_typed_source(&resource).unwrap();
    assert!(matches!(
        verify_canonical_typed_sequence(&graph),
        Err(CanonicalTypedSequenceError::Replay(_))
    ));
}
