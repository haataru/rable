use rable_mir::canonical_program::{CallKind, lower_source};
use rable_semantics::{
    byte_vec::Value,
    resource_reference::{
        Completion, Fault, Incomplete, PureCallFailure, ReserveResponse as R,
        run_canonical_detailed,
    },
};

const SOURCE: &str = include_str!("fixtures/canonical_resource_history.rb");

#[test]
fn actual_scalar_boundary_retains_two_owners_and_exact_missing_sites() {
    let graph = lower_source(SOURCE).unwrap();
    let observe = |responses: &[R]| {
        run_canonical_detailed(&graph, responses, 65_536, |site, args, fuel| {
            assert_eq!(site.kind, CallKind::ResourceToPure);
            assert_eq!(site.caller, graph.entry_id());
            assert_eq!(site.callee, 0);
            assert_eq!(args, &[Value::U64(1)]);
            assert!(fuel >= 3);
            Ok((Value::U64(73), 3))
        })
        .unwrap()
    };
    for (responses, expected) in [
        (vec![R::Denied], 0),
        (vec![R::Available, R::Denied], 0),
        (vec![R::Available, R::Available], 73),
    ] {
        let actual = observe(&responses);
        assert_eq!(
            actual.resource.report.completion,
            Completion::Returned(Value::U64(expected))
        );
        assert_eq!(actual.resource.report.reserves_consumed, responses.len());
        assert!(actual.resource.report.live.is_empty());
        assert!(actual.missing_reserve.is_none());
        if expected == 73 {
            let [call] = actual.ordinary_calls.as_slice() else {
                panic!("missing actual call")
            };
            assert_eq!(call.arguments, [Value::U64(1)]);
            assert_eq!(call.result, Value::U64(73));
            assert_eq!(call.ordinary_fuel_used, 3);
            assert_eq!(call.live.len(), 2);
            assert_ne!(call.live[0].id, call.live[1].id);
            assert_eq!(call.live[0].bytes, [42]);
            assert_eq!(call.live[0].capacity, 1);
            assert_eq!(call.live[1].capacity, 2);
            assert!(call.live[1].bytes.is_empty());
        } else {
            assert!(actual.ordinary_calls.is_empty());
        }
    }
    let missing0 = observe(&[]);
    let missing1 = observe(&[R::Available]);
    for (actual, consumed, target) in [(&missing0, 0, 1), (&missing1, 1, 2)] {
        assert_eq!(
            actual.resource.report.completion,
            Completion::Incomplete(Incomplete::MissingReserveResponse)
        );
        assert_eq!(actual.resource.report.reserves_consumed, consumed);
        assert_eq!(actual.resource.report.live.len(), 2);
        assert!(actual.ordinary_calls.is_empty());
        let missing = actual.missing_reserve.as_ref().unwrap();
        assert_eq!(missing.function, graph.entry_id());
        assert_eq!(missing.target, target);
        assert_eq!(missing.before.capacity, 0);
        assert!(actual.resource.report.live.contains(&missing.before));
    }
    assert_ne!(
        missing0.missing_reserve.as_ref().unwrap().owner,
        missing1.missing_reserve.as_ref().unwrap().owner
    );
}
#[test]
fn callback_contract_is_observational_and_cannot_forge_missing_or_zero_fuel() {
    let graph = lower_source(SOURCE).unwrap();
    let responses = [R::Available, R::Available];
    for got in [
        Ok((Value::U64(73), 0)),
        Ok((Value::Bool(true), 1)),
        Ok((Value::Unit, 1)),
        Ok((Value::U64(73), 65_537)),
        Err(PureCallFailure::Rejected),
    ] {
        let actual = run_canonical_detailed(&graph, &responses, 65_536, |_, _, _| got).unwrap();
        assert_eq!(
            actual.resource.report.completion,
            Completion::Fault(Fault::Type)
        );
        assert!(actual.missing_reserve.is_none());
        assert!(actual.ordinary_calls.is_empty());
    }
    let actual = run_canonical_detailed(&graph, &responses, 65_536, |_, _, _| {
        Err(PureCallFailure::Fuel)
    })
    .unwrap();
    assert_eq!(
        actual.resource.report.completion,
        Completion::Incomplete(Incomplete::Fuel)
    );
    assert!(actual.missing_reserve.is_none());
    // A caller-supplied scalar result is NOT a proof; the resource
    // postcondition rejects this fabricated arithmetic answer.
    let actual =
        run_canonical_detailed(&graph, &responses, 65_536, |_, _, _| Ok((Value::U64(5), 1)))
            .unwrap();
    assert_eq!(
        actual.resource.report.completion,
        Completion::Fault(Fault::Postcondition)
    );
}
