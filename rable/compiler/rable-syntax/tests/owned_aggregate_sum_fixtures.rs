use rable_syntax::parse_module;

#[test]
fn owned_aggregate_sum_fixtures_are_syntactically_complete() {
    for source in [
        include_str!("../../../../src/formal/lean/fixtures/owned-aggregate-sums/abi_boundary.rb"),
        include_str!("../../../../src/formal/lean/fixtures/owned-aggregate-sums/module/main.rb"),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-aggregate-sums/module/operations.rb"
        ),
        include_str!("../../../../src/formal/lean/fixtures/owned-aggregate-sums/module/types.rb"),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-aggregate-sums/negative/abi_cap.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-aggregate-sums/negative/false_contract.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-aggregate-sums/negative/generic_payload.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-aggregate-sums/negative/inactive_record.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-aggregate-sums/negative/inactive_zero.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-aggregate-sums/negative/layout_cap.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-aggregate-sums/negative/match_mutation.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-aggregate-sums/negative/nominal.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-aggregate-sums/negative/wrong_extent.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-aggregate-sums/negative/zero_equality.rb"
        ),
        include_str!("../../../../src/formal/lean/fixtures/owned-aggregate-sums/snapshot_order.rb"),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-aggregate-sums/unreachable_match.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-aggregate-sums/unreachable_scalar_guard.rb"
        ),
        include_str!("../../../../src/formal/lean/fixtures/owned-aggregate-sums/zero_variants.rb"),
    ] {
        parse_module(source).unwrap_or_else(|error| panic!("{error:?}:\n{source}"));
    }
}
