use rable_logic::{OwnedSequenceProofError, verify_owned_sequence};
use rable_mir::owned_sequence::{self as ir, Value};
use rable_semantics::owned_sequence_reference as model;
use rable_semantics::resource_reference::ReserveResponse as R;
const SAMPLE: &str = include_str!("../../rable-mir/tests/fixtures/owned_sequence_sample.rb");
fn lower(s: &str) -> (ir::SequenceProgram, Vec<Option<Value>>) {
    ir::lower_source(&rable_syntax::parse(s).unwrap()).unwrap()
}
#[test]
fn exact_source_proof_and_independent_reference_agree_for_both_responses() {
    let (p, allowed) = lower(SAMPLE);
    let proof = verify_owned_sequence(&p, &allowed).unwrap();
    assert_eq!(proof.program(), &p);
    assert_eq!(proof.allowed_returns(), &allowed);
    assert_eq!(proof.observed_returns().len(), 2);
    for (response, expected) in [(R::Available, &allowed[0]), (R::Denied, &allowed[1])] {
        let report = model::run(&p, &[response], 65_536).unwrap();
        assert_eq!(
            report.completion,
            model::Completion::Returned(expected.clone())
        );
        assert!(report.live.is_empty());
        assert_eq!(report.reserves_consumed, 1);
    }
}
#[test]
fn false_declared_return_and_unproved_capacity_or_index_reject() {
    let changed = SAMPLE.replace(
        "new Sample<u16>{reading:7,tick:9}",
        "new Sample<u16>{reading:8,tick:9}",
    );
    let (p, allowed) = lower(&changed);
    assert!(matches!(
        verify_owned_sequence(&p, &allowed),
        Err(OwnedSequenceProofError::UnexpectedReturn { .. })
    ));
    let (p, allowed) =
        lower(&SAMPLE.replace("vec_try_reserve(&mut v,1)", "vec_try_reserve(&mut v,33)"));
    assert!(matches!(
        verify_owned_sequence(&p, &allowed),
        Err(OwnedSequenceProofError::OutsideProfile { .. })
    ));
    let (p, allowed) = lower(&SAMPLE.replace("vec_at(&w,0)", "vec_at(&w,1)"));
    assert!(matches!(
        verify_owned_sequence(&p, &allowed),
        Err(OwnedSequenceProofError::OutOfBounds { .. })
    ));
}
