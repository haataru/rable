use rable_syntax::parse_module;

#[test]
fn checked_range_loop_fixtures_are_syntactically_complete() {
    for source in [
        include_str!(
            "../../../../src/formal/lean/fixtures/checked-range-loops/endpoint_effects.rb"
        ),
        include_str!("../../../../src/formal/lean/fixtures/checked-range-loops/fill_frame.rb"),
        include_str!("../../../../src/formal/lean/fixtures/checked-range-loops/maximum_return.rb"),
        include_str!(
            "../../../../src/formal/lean/fixtures/checked-range-loops/negative/binder_loan.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/checked-range-loops/negative/binder_mutation.rb"
        ),
        include_str!("../../../../src/formal/lean/fixtures/checked-range-loops/negative/bounds.rb"),
        include_str!(
            "../../../../src/formal/lean/fixtures/checked-range-loops/negative/endpoint_order.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/checked-range-loops/negative/equal_invariant.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/checked-range-loops/negative/escaped_binder.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/checked-range-loops/negative/ordered_invariant.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/checked-range-loops/negative/outer_loan.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/checked-range-loops/negative/preservation.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/checked-range-loops/negative/signed_counter.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/checked-range-loops/negative/signed_endpoint.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/checked-range-loops/nested/constants.rb"
        ),
        include_str!("../../../../src/formal/lean/fixtures/checked-range-loops/nested/main.rb"),
        include_str!("../../../../src/formal/lean/fixtures/checked-range-loops/reversed_guard.rb"),
    ] {
        parse_module(source).unwrap_or_else(|error| panic!("{error:?}:\n{source}"));
    }
}
