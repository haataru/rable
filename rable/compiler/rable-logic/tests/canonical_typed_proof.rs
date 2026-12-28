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

const APPEND: &str = include_str!("../../rable-semantics/tests/fixtures/canonical_typed_append.rb");
#[test]
fn canonical_append_checks_growth_and_no_growth_with_live_peer_loan() {
    for (source, rows, available) in [
        (
            APPEND.to_owned(),
            7,
            vec![R::Available, R::Available, R::Available],
        ),
        (
            APPEND.replace("vec_try_reserve(&mut a,2)", "vec_try_reserve(&mut a,5)"),
            5,
            vec![R::Available, R::Available],
        ),
    ] {
        let graph = lower_typed_source(&source).unwrap();
        let proof = verify_canonical_typed_sequence(&graph).unwrap();
        assert_eq!(proof.histories().len(), rows);
        let complete = proof
            .histories()
            .iter()
            .find(|h| h.responses() == available)
            .unwrap();
        assert_eq!(
            complete.reference().resource.completion,
            ModuleCompletion::Returned(Some(Value::U8(42)))
        );
        let short = proof
            .histories()
            .iter()
            .find(|h| h.responses() == [R::Available, R::Available])
            .unwrap();
        if rows == 7 {
            let boundary = short.reference().missing_reserve.as_ref().unwrap();
            assert!(boundary.append_source.is_some());
            assert_eq!(boundary.target, 5);
            assert_eq!(boundary.live.len(), 4);
            let denial = proof
                .histories()
                .iter()
                .find(|h| h.responses() == [R::Available, R::Available, R::Denied])
                .unwrap();
            assert_eq!(
                denial.reference().resource.completion,
                ModuleCompletion::Returned(Some(Value::U8(22)))
            );
            assert_eq!(denial.reference().ordinary_calls[1].live, boundary.live);
        } else {
            assert!(short.reference().missing_reserve.is_none());
        }
    }
}

#[test]
fn short_growth_after_completed_no_growth_append_keeps_both_observations_distinct() {
    let source = APPEND.replace("vec_try_reserve(&mut a,2)", "vec_try_reserve(&mut a,5)")
        .replace("let after:u64=string_byte_len(&dst);",
                 "let prior:u64=string_byte_len(&dst);let observed:u8=score(prior);let again:bool=string_try_append(&mut dst,&b);let after:u64=string_byte_len(&dst);");
    let graph = lower_typed_source(&source).unwrap();
    let proof = verify_canonical_typed_sequence(&graph).unwrap();
    assert_eq!(proof.histories().len(), 7);
    let prefix = proof
        .histories()
        .iter()
        .find(|h| h.responses() == [R::Available, R::Available])
        .unwrap();
    let boundary = prefix.reference().missing_reserve.as_ref().unwrap();
    assert_eq!((boundary.completed_appends, boundary.target), (1, 8));
    let dst = boundary
        .live
        .iter()
        .find(|o| o.activation == boundary.site.activation && o.local == boundary.owner)
        .unwrap();
    assert_eq!(dst.initialized, [194, 128, 226, 130, 172].map(Value::U8));
    assert_eq!(prefix.reference().ordinary_calls.len(), 2);
}

#[test]
fn append_over_text_capacity_is_exact_refusal_without_extra_reply() {
    use rable_semantics::owned_sequence_reference::{Event, ModuleEvent};
    let operations = (0..21)
        .map(|i| format!("let appended{i}:bool=string_try_append(&mut dst,&b);"))
        .collect::<Vec<_>>()
        .join("\n");
    let source = APPEND
        .replace("vec_try_reserve(&mut a,2)", "vec_try_reserve(&mut a,64)")
        .replace(
            "let appended:bool=string_try_append(&mut dst,&b);",
            &operations,
        );
    let graph = lower_typed_source(&source).unwrap();
    let proof = verify_canonical_typed_sequence(&graph).unwrap();
    assert_eq!(proof.histories().len(), 5);
    let row = proof
        .histories()
        .iter()
        .find(|h| h.responses() == [R::Available, R::Available])
        .unwrap();
    let events = row
        .reference()
        .resource
        .steps
        .iter()
        .filter_map(|s| match &s.event {
            ModuleEvent::Operation(e @ Event::TextAppend { .. }) => Some(e),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(events.len(), 21);
    let Event::TextAppend {
        before,
        after,
        response,
        success,
        ..
    } = events.last().unwrap()
    else {
        unreachable!()
    };
    assert_eq!(before.initialized.len(), 62);
    assert_eq!(before, after);
    assert_eq!((*response, *success), (None, false));
}

#[test]
fn invalid_source_utf8_retains_original_vec_and_never_reaches_append() {
    use rable_semantics::owned_sequence_reference::{Event, ModuleEvent, TextConversionKind};
    let source = APPEND.replace("vec_try_push(&mut b,226)", "vec_try_push(&mut b,255)");
    let graph = lower_typed_source(&source).unwrap();
    let proof = verify_canonical_typed_sequence(&graph).unwrap();
    assert_eq!(proof.histories().len(), 5);
    let row = proof
        .histories()
        .iter()
        .find(|h| h.responses() == [R::Available, R::Available])
        .unwrap();
    assert_eq!(
        row.reference().resource.completion,
        ModuleCompletion::Returned(Some(Value::U8(99)))
    );
    assert!(row.reference().ordinary_calls.is_empty());
    assert!(
        !row.reference()
            .resource
            .steps
            .iter()
            .any(|s| matches!(s.event, ModuleEvent::Operation(Event::TextAppend { .. })))
    );
    let event = row
        .reference()
        .resource
        .steps
        .iter()
        .find_map(|s| match &s.event {
            ModuleEvent::Operation(Event::TextConversion {
                before,
                after,
                kind: TextConversionKind::Utf8Err,
                ..
            }) => Some((before, after)),
            _ => None,
        })
        .unwrap();
    assert_eq!(event.0.id, event.1.id);
    assert_eq!(event.0.initialized, [255, 130, 172].map(Value::U8));
    assert_eq!(event.0.initialized, event.1.initialized);
    assert_eq!(event.0.capacity, event.1.capacity);
}

#[test]
fn append_growth_preserves_populated_peer_and_scoped_loan_on_allocation_denial() {
    let source = APPEND.replace("let peer:Vec<u64>", "let mut peer:Vec<u64>")
        .replace("let loan:Vec<u16>", "let mut loan:Vec<u16>")
        .replace("let a0:bool=", concat!(
            "let peer_ready:bool=vec_try_reserve(&mut peer,1);",
            "if peer_ready{}else{vec_drop(a);vec_drop(b);vec_drop(peer);vec_drop(loan);return 20;}",
            "let loan_ready:bool=vec_try_reserve(&mut loan,1);",
            "if loan_ready{}else{vec_drop(a);vec_drop(b);vec_drop(peer);vec_drop(loan);return 21;}",
            "let peer_added:bool=vec_try_push(&mut peer,77);",
            "let loan_added:bool=vec_try_push(&mut loan,317);",
            "let a0:bool="));
    let graph = lower_typed_source(&source).unwrap();
    let proof = verify_canonical_typed_sequence(&graph).unwrap();
    assert_eq!(proof.histories().len(), 11);
    let prefix = proof
        .histories()
        .iter()
        .find(|h| h.responses() == [R::Available; 4])
        .unwrap();
    let boundary = prefix.reference().missing_reserve.as_ref().unwrap();
    assert_eq!(boundary.live.len(), 4);
    assert!(
        boundary
            .live
            .iter()
            .any(|o| o.activation == 0 && o.initialized == [Value::U64(77)])
    );
    assert!(
        boundary
            .live
            .iter()
            .any(|o| o.activation == 1 && o.initialized == [Value::U16(317)])
    );
    let denied = proof
        .histories()
        .iter()
        .find(|h| {
            h.responses()
                == [
                    R::Available,
                    R::Available,
                    R::Available,
                    R::Available,
                    R::Denied,
                ]
        })
        .unwrap();
    assert_eq!(denied.reference().ordinary_calls[1].live, boundary.live);
    let allowed = proof
        .histories()
        .iter()
        .find(|h| h.responses() == [R::Available; 5])
        .unwrap();
    for row in boundary
        .live
        .iter()
        .filter(|o| o.initialized == [Value::U64(77)] || o.initialized == [Value::U16(317)])
    {
        assert!(allowed.reference().ordinary_calls[1].live.contains(row));
    }
}
