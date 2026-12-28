use rable_logic::{
    canonical_pure::verify_canonical_pure,
    canonical_resource::{CanonicalResourceError, verify_canonical_resource},
};
use rable_mir::canonical_program::lower_source;
use rable_semantics::{
    byte_vec::Value,
    resource_reference::{
        Argument, Completion, Event, Fault, Incomplete, ReserveResponse as R, ReturnValue,
    },
};
const SOURCE: &str =
    include_str!("../../rable-semantics/tests/fixtures/canonical_resource_nested.rb");

#[test]
fn nested_take_return_peer_and_multiple_ordinary_calls_cover_every_history() {
    let graph = lower_source(SOURCE).unwrap();
    let pure = verify_canonical_pure(&graph).unwrap();
    let proof = verify_canonical_resource(&pure).unwrap();
    assert_eq!(
        (proof.complete_histories(), proof.shorter_histories()),
        (4, 3)
    );
    assert_eq!(proof.histories().len(), 7);
    for (answers, expected) in [
        (
            vec![],
            Completion::Incomplete(Incomplete::MissingReserveResponse),
        ),
        (vec![R::Denied], Completion::Returned(Value::U64(0))),
        (
            vec![R::Available],
            Completion::Incomplete(Incomplete::MissingReserveResponse),
        ),
        (
            vec![R::Available, R::Denied],
            Completion::Returned(Value::U64(0)),
        ),
        (
            vec![R::Available, R::Available],
            Completion::Incomplete(Incomplete::MissingReserveResponse),
        ),
        (
            vec![R::Available, R::Available, R::Denied],
            Completion::Returned(Value::U64(73)),
        ),
        (
            vec![R::Available, R::Available, R::Available],
            Completion::Returned(Value::U64(73)),
        ),
    ] {
        let history = proof
            .histories()
            .iter()
            .find(|h| h.responses() == answers)
            .unwrap();
        let actual = history.observation();
        assert_eq!(actual.resource.report.completion, expected);
        if answers.len() < 2 || answers.get(1) == Some(&R::Denied) {
            assert!(actual.ordinary_calls.is_empty());
            continue;
        }
        let first = &actual.ordinary_calls[0];
        assert_eq!((first.site.caller, first.site.callee), (1, 0));
        assert_eq!(first.activation, 1);
        assert_eq!(first.arguments, [Value::U64(1)]);
        assert_eq!(first.result, Value::U64(73));
        assert_eq!(first.live.len(), 2);
        let identity = first.live[0].id;
        assert_eq!(first.live[0].bytes, [42]);
        assert_eq!(first.live[1].bytes, [11]);
        let peer = first.live[1].clone();
        assert_ne!(identity, peer.id);
        let entry = actual
            .resource
            .report
            .events
            .iter()
            .find_map(|e| match e {
                Event::Enter {
                    activation: 1,
                    function: 1,
                    arguments,
                } => Some(arguments),
                _ => None,
            })
            .unwrap();
        assert!(matches!(entry.as_slice(),[Argument::Take(s)] if s.id==identity));
        if answers.len() == 2 {
            assert_eq!(actual.ordinary_calls.len(), 1);
            let stop = actual.missing_reserve.as_ref().unwrap();
            assert_eq!((stop.function, stop.activation, stop.target), (1, 1, 2));
            assert_eq!(stop.before.id, identity);
            assert_eq!(stop.before.bytes, [42]);
            assert_eq!(actual.resource.report.live[1], peer);
            continue;
        }
        assert_eq!(actual.ordinary_calls.len(), 3);
        let [first, second, third] = actual.ordinary_calls.as_slice() else {
            unreachable!()
        };
        assert_eq!(
            (second.site.caller, second.site.callee, second.activation),
            (1, 2, 1)
        );
        assert_eq!(
            (third.site.caller, third.site.callee, third.activation),
            (4, 0, 0)
        );
        let grown = answers[2] == R::Available;
        assert_eq!(second.arguments, [Value::Bool(grown)]);
        assert_eq!(second.result, Value::Bool(!grown));
        assert_eq!(third.result, Value::U64(73));
        assert_ne!(first.site, second.site);
        assert_ne!(first.site, third.site);
        for call in [second, third] {
            assert_eq!(call.live[0].id, identity);
            assert_eq!(call.live[0].capacity, if grown { 2 } else { 1 });
            assert_eq!(call.live[0].bytes, [42]);
            assert_eq!(call.live[1], peer);
        }
        assert!(actual.resource.report.events.iter().any(|e| matches!(e,Event::Return{activation:1,function:1,result:ReturnValue::Owner(s),..} if s.id==identity)));
        assert!(actual.resource.report.events.iter().any(|e| matches!(e,Event::Enter{activation:2,function:3,arguments} if matches!(arguments.as_slice(),[Argument::Borrow(_,s)] if s.id==identity))));
        assert!(actual.resource.report.live.is_empty());
    }
}

#[test]
fn actual_nested_owner_contract_failure_is_not_hidden_by_ordinary_proof() {
    let wrong = SOURCE.replace(
        "proof_cap(result)>=proof_cap(old(v))",
        "proof_cap(result)==proof_cap(old(v))",
    );
    assert_ne!(wrong, SOURCE);
    let graph = lower_source(&wrong).unwrap();
    let pure = verify_canonical_pure(&graph).unwrap();
    assert!(matches!(
        verify_canonical_resource(&pure),
        Err(CanonicalResourceError::Fault{responses,completion:Completion::Fault(Fault::Postcondition)})
        if responses==[R::Available,R::Available,R::Available]
    ));
}
