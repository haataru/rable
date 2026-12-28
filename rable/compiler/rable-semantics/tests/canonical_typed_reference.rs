use rable_mir::canonical_program::sequence::lower_typed_source;
use rable_mir::owned_sequence::Value;
use rable_semantics::{
    owned_sequence_reference::{Incomplete, ModuleCompletion, run_canonical_module},
    resource_reference::ReserveResponse as R,
};
const RECORD: &str = include_str!("fixtures/canonical_typed_record.rb");
const TEXT: &str = include_str!("fixtures/canonical_typed_text.rb");
const LOANS: &str = include_str!("fixtures/canonical_typed_loans.rb");
#[test]
fn actual_typed_record_and_text_histories_preserve_peer_and_typed_scalar_calls() {
    for (source, expected) in [(RECORD, Value::U64(73)), (TEXT, Value::U8(42))] {
        let graph = lower_typed_source(source).unwrap();
        let full = run_canonical_module(&graph, &[R::Available], 65_536).unwrap();
        assert_eq!(
            full.resource.completion,
            ModuleCompletion::Returned(Some(expected))
        );
        assert!(full.resource.live.is_empty());
        assert!(!full.ordinary_calls.is_empty());
        assert!(
            full.ordinary_calls
                .iter()
                .all(|c| c.used_fuel > 0 && c.live.len() == 2)
        );
        assert!(
            full.ordinary_calls
                .windows(2)
                .all(|c| c[0].resource_events <= c[1].resource_events)
        );
        let missing = run_canonical_module(&graph, &[], 65_536).unwrap();
        assert_eq!(
            missing.resource.completion,
            ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
        );
        assert_eq!(missing.missing_reserve.as_ref().unwrap().live.len(), 2);
        assert!(missing.ordinary_calls.is_empty());
        let denied = run_canonical_module(&graph, &[R::Denied], 65_536).unwrap();
        assert!(matches!(
            denied.resource.completion,
            ModuleCompletion::Returned(_)
        ));
        assert!(denied.ordinary_calls.is_empty() && denied.resource.live.is_empty());
    }
}
#[test]
fn loaned_owner_snapshot_and_pure_result_precede_short_reserve_boundary() {
    let graph = lower_typed_source(LOANS).unwrap();
    let missing = run_canonical_module(&graph, &[], 65_536).unwrap();
    assert_eq!(
        missing.resource.completion,
        ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
    );
    let call = &missing.ordinary_calls[0];
    assert_eq!(
        (call.site.caller, call.site.callee, call.activation),
        (0, 1, 1)
    );
    assert_eq!(call.result.value, Value::U8(42));
    assert_eq!(call.live.len(), 2);
    assert!(
        call.live
            .iter()
            .all(|o| o.function == 0 && o.activation == 1)
    );
    assert_ne!(call.live[0].shape, call.live[1].shape);
    let boundary = missing.missing_reserve.as_ref().unwrap();
    assert_eq!(boundary.live, call.live);
    assert_eq!(
        (
            boundary.site.function,
            boundary.site.activation,
            boundary.target
        ),
        (0, 1, 1)
    );
    for response in [R::Available, R::Denied] {
        let full = run_canonical_module(&graph, &[response], 65_536).unwrap();
        assert_eq!(
            full.resource.completion,
            ModuleCompletion::Returned(Some(Value::U8(42)))
        );
        assert_eq!(full.ordinary_calls, missing.ordinary_calls);
        assert!(full.resource.live.is_empty());
    }
}

const APPEND: &str = include_str!("fixtures/canonical_typed_append.rb");
#[test]
fn append_growth_short_boundary_and_deny_preserve_exact_words_and_loan() {
    use rable_semantics::owned_sequence_reference::{Event, ModuleEvent};
    let graph = lower_typed_source(APPEND).unwrap();
    let short = run_canonical_module(&graph, &[R::Available, R::Available], 65_536).unwrap();
    assert_eq!(
        short.resource.completion,
        ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
    );
    let missing = short.missing_reserve.as_ref().unwrap();
    assert_eq!(
        (
            missing.site.activation,
            missing.target,
            missing.completed_appends
        ),
        (1, 5, 0)
    );
    assert_ne!(missing.append_source, Some(missing.owner));
    assert_eq!(missing.live.len(), 4);
    let dst = missing
        .live
        .iter()
        .find(|o| o.activation == 1 && o.local == missing.owner)
        .unwrap();
    let src = missing
        .live
        .iter()
        .find(|o| o.activation == 1 && Some(o.local) == missing.append_source)
        .unwrap();
    assert_eq!(
        (dst.capacity, dst.initialized.as_slice()),
        (2, &[Value::U8(194), Value::U8(128)][..])
    );
    assert_eq!(
        (src.capacity, src.initialized.as_slice()),
        (3, &[Value::U8(226), Value::U8(130), Value::U8(172)][..])
    );
    assert_ne!(dst.identity, src.identity);
    assert_eq!(short.ordinary_calls.len(), 1);
    assert_eq!(short.ordinary_calls[0].live, missing.live);
    for (response, code, len) in [(R::Available, 42, 5), (R::Denied, 22, 2)] {
        let full =
            run_canonical_module(&graph, &[R::Available, R::Available, response], 65_536).unwrap();
        assert_eq!(
            full.resource.completion,
            ModuleCompletion::Returned(Some(Value::U8(code)))
        );
        assert!(full.resource.live.is_empty());
        assert_eq!(full.ordinary_calls.len(), 2);
        let post = &full.ordinary_calls[1].live;
        assert_eq!(post.len(), missing.live.len());
        for (old, new) in missing.live.iter().zip(post) {
            if old.identity == dst.identity && response == R::Available {
                let mut expected = old.clone();
                expected.initialized.extend(src.initialized.clone());
                expected.capacity = 5;
                assert_eq!(*new, expected);
            } else {
                assert_eq!(old, new);
            }
        }
        assert_eq!(full.ordinary_calls[1].arguments[0].value, Value::U64(len));
        assert_eq!(
            full.resource
                .steps
                .iter()
                .filter(|s| matches!(s.event, ModuleEvent::Operation(Event::TextAppend { .. })))
                .count(),
            1
        );
        assert!(
            full.resource
                .steps
                .iter()
                .any(|s| matches!(s.event, ModuleEvent::LoanEnd { .. }))
        );
    }
}

#[test]
fn append_without_growth_consumes_no_allocator_choice() {
    let source = APPEND.replace("vec_try_reserve(&mut a,2)", "vec_try_reserve(&mut a,5)");
    let graph = lower_typed_source(&source).unwrap();
    let full = run_canonical_module(&graph, &[R::Available, R::Available], 65_536).unwrap();
    assert_eq!(
        full.resource.completion,
        ModuleCompletion::Returned(Some(Value::U8(42)))
    );
    assert!(full.missing_reserve.is_none());
    assert_eq!(full.resource.reserves_consumed, 2);
}
