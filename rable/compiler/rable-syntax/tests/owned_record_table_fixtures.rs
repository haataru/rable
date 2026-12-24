use rable_syntax::parse_module;

#[test]
fn owned_record_table_fixtures_are_syntactically_complete() {
    for source in [
        include_str!("../../../../src/formal/lean/fixtures/owned-record-tables/lifecycle/main.rb"),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-record-tables/lifecycle/operations.rb"
        ),
        include_str!("../../../../src/formal/lean/fixtures/owned-record-tables/lifecycle/state.rb"),
        include_str!("../../../../src/formal/lean/fixtures/owned-record-tables/negative/cap.rb"),
        include_str!("../../../../src/formal/lean/fixtures/owned-record-tables/negative/cycle.rb"),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-record-tables/negative/false_frame.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-record-tables/negative/immutable.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-record-tables/negative/nominal.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-record-tables/negative/partial_assignment.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-record-tables/negative/reference.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-record-tables/negative/relative.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-record-tables/negative/wrong_extent.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-record-tables/negative/zero_index.rb"
        ),
        include_str!("../../../../src/formal/lean/fixtures/owned-record-tables/nested_copy.rb"),
        include_str!("../../../../src/formal/lean/fixtures/owned-record-tables/top_level.rb"),
        include_str!(
            "../../../../src/formal/lean/fixtures/owned-record-tables/zero_and_exhausted.rb"
        ),
    ] {
        parse_module(source).unwrap_or_else(|error| panic!("{error:?}:\n{source}"));
    }
}
