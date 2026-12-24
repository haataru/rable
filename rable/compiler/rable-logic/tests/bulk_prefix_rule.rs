use Expr::{Constant as C, Value as V};
use Symbol::{Cap, Count, Len, Limit, Requested, Requests};
use rable_logic::bulk_prefix_rule::*;

#[test]
fn exact_remaining_request_and_unknown_partial_count_prove_all_transitions() {
    let rule = bounded_bulk_read();
    assert_eq!(check_rule(&rule), Ok(()));
    assert_eq!(rule.responses[0].actual, V(Count));
    assert_eq!(rule.responses[0].after.len, Expr::Add(Len, Count));
    assert_eq!(
        rule.responses[0].after.initialized,
        Prefix::AppendFreshBlock { length: V(Count) }
    );
    assert_eq!(
        rule.responses[0].after.successful_bytes,
        rule.responses[0].after.initialized
    );
    assert_eq!(rule.responses[1].after.initialized, Prefix::Prior);
    assert_eq!(rule.responses[2].after.initialized, Prefix::Prior);
    // Capacity equals N at the cutpoint. An equivalent checked expression
    // must work by replayed equality, not just textual matching.
    let mut equivalent = rule;
    equivalent.requested = Expr::Sub(Cap, Len);
    assert_eq!(check_rule(&equivalent), Ok(()));
}

#[test]
fn guard_and_request_cannot_overshoot_or_depend_on_future_host_response() {
    let mut bad = bounded_bulk_read();
    bad.guard = Guard::Le(V(Len), V(Limit));
    assert_eq!(check_rule(&bad), Err(Failure::Refuted(Stage::Guard)));
    let mut bad = bounded_bulk_read();
    bad.guard = Guard::Lt(V(Requests), V(Limit));
    // Partial read can fill total while the number of requests is smaller.
    assert_eq!(check_rule(&bad), Err(Failure::Refuted(Stage::Guard)));
    let mut bad = bounded_bulk_read();
    bad.requested = C(0);
    assert_eq!(check_rule(&bad), Err(Failure::Refuted(Stage::Request)));
    let mut bad = bounded_bulk_read();
    bad.requested = V(Limit);
    assert_eq!(check_rule(&bad), Err(Failure::Refuted(Stage::Request)));
    let mut bad = bounded_bulk_read();
    bad.requested = V(Count);
    assert_eq!(
        check_rule(&bad),
        Err(Failure::WrongRelation(Stage::Request))
    );
    let mut bad = bounded_bulk_read();
    bad.guard = Guard::Lt(V(Len), V(Requested));
    assert_eq!(check_rule(&bad), Err(Failure::WrongRelation(Stage::Guard)));
}

#[test]
fn full_requested_count_is_not_the_actual_partial_count() {
    let mut bad = bounded_bulk_read();
    bad.responses[0].actual = V(Requested);
    assert_eq!(check_rule(&bad), Err(Failure::Refuted(Stage::Data)));
    let mut bad = bounded_bulk_read();
    bad.responses[0].after.len = Expr::Add(Len, Requested);
    assert_eq!(check_rule(&bad), Err(Failure::Refuted(Stage::Data)));
    let mut bad = bounded_bulk_read();
    bad.responses[0].after.initialized = Prefix::AppendFreshBlock {
        length: V(Requested),
    };
    assert_eq!(check_rule(&bad), Err(Failure::WrongRelation(Stage::Data)));
    let mut bad = bounded_bulk_read();
    bad.responses[0].after.successful_bytes = Prefix::AppendLiteralByte(0);
    assert_eq!(check_rule(&bad), Err(Failure::WrongRelation(Stage::Data)));
}

#[test]
fn each_data_read_advances_request_counter_once_without_capacity_change() {
    let mut bad = bounded_bulk_read();
    bad.responses[0].after.requests = Expr::Add(Requests, Count);
    assert_eq!(check_rule(&bad), Err(Failure::Refuted(Stage::Data)));
    let mut bad = bounded_bulk_read();
    bad.responses[0].after.requests = V(Requests);
    assert_eq!(check_rule(&bad), Err(Failure::Refuted(Stage::Data)));
    let mut bad = bounded_bulk_read();
    bad.responses[0].after.len = V(Len);
    assert_eq!(check_rule(&bad), Err(Failure::Refuted(Stage::Data)));
    let mut bad = bounded_bulk_read();
    bad.responses[0].after.cap = Expr::Inc(Cap);
    assert_eq!(check_rule(&bad), Err(Failure::Refuted(Stage::Data)));
    let mut bad = bounded_bulk_read();
    bad.responses[0].after.owner_frame = Frame::Unknown;
    assert_eq!(check_rule(&bad), Err(Failure::WrongRelation(Stage::Data)));
}

#[test]
fn terminal_responses_preserve_prefix_and_still_count_the_attempt() {
    let mut bad = bounded_bulk_read();
    bad.responses[1].actual = C(1);
    assert_eq!(check_rule(&bad), Err(Failure::Refuted(Stage::Eof)));
    let mut bad = bounded_bulk_read();
    bad.responses[1].after.initialized = Prefix::AppendLiteralByte(0);
    assert_eq!(check_rule(&bad), Err(Failure::WrongRelation(Stage::Eof)));
    let mut bad = bounded_bulk_read();
    bad.responses[1].after.requests = V(Requests);
    assert_eq!(check_rule(&bad), Err(Failure::Refuted(Stage::Eof)));
    let mut bad = bounded_bulk_read();
    bad.responses[2].status = 1;
    assert_eq!(check_rule(&bad), Err(Failure::WrongRelation(Stage::Error)));
    let mut bad = bounded_bulk_read();
    bad.responses[2].next = Next::Header;
    assert_eq!(check_rule(&bad), Err(Failure::WrongRelation(Stage::Error)));
    let mut bad = bounded_bulk_read();
    bad.responses[2].after.len = Expr::Inc(Len);
    assert_eq!(check_rule(&bad), Err(Failure::Refuted(Stage::Error)));
}

#[test]
fn exact_entry_exhaustion_and_all_responses_are_required() {
    let mut bad = bounded_bulk_read();
    bad.enter.len = C(1);
    assert_eq!(check_rule(&bad), Err(Failure::Refuted(Stage::Entry)));
    let mut bad = bounded_bulk_read();
    bad.enter.initialized = Prefix::Prior;
    assert_eq!(check_rule(&bad), Err(Failure::WrongRelation(Stage::Entry)));
    let mut bad = bounded_bulk_read();
    bad.exhausted.requests = Expr::Inc(Requests);
    assert_eq!(check_rule(&bad), Err(Failure::Refuted(Stage::Exhausted)));
    let mut bad = bounded_bulk_read();
    bad.exhausted.successful_bytes = Prefix::Empty;
    assert_eq!(
        check_rule(&bad),
        Err(Failure::WrongRelation(Stage::Exhausted))
    );
    let mut bad = bounded_bulk_read();
    bad.responses.pop();
    assert_eq!(
        check_rule(&bad),
        Err(Failure::WrongRelation(Stage::Responses))
    );
    let mut bad = bounded_bulk_read();
    bad.responses[2] = bad.responses[0];
    assert_eq!(
        check_rule(&bad),
        Err(Failure::WrongRelation(Stage::Responses))
    );
}

#[test]
fn contradictory_guard_is_not_vacuous_proof() {
    let mut bad = bounded_bulk_read();
    bad.guard = Guard::Lt(C(0), C(0));
    assert_eq!(check_rule(&bad), Err(Failure::Unknown(Stage::Guard)));
}
