use rable_syntax::parse_module;

#[test]
fn structured_loop_control_fixtures_are_syntactically_complete() {
    for source in [
        include_str!(
            "../../../../src/formal/lean/fixtures/structured-loop-control/actual_break.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/structured-loop-control/negative/break_false_guard.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/structured-loop-control/negative/break_false_invariant.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/structured-loop-control/negative/dead_suffix.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/structured-loop-control/negative/escaped_loan.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/structured-loop-control/negative/invariant_continue.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/structured-loop-control/negative/no_progress.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/structured-loop-control/negative/outer_loan_retained.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/structured-loop-control/negative/outside_break.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/structured-loop-control/negative/outside_continue.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/structured-loop-control/negative/return_contract.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/structured-loop-control/nested_match.rb"
        ),
        include_str!("../../../../src/formal/lean/fixtures/structured-loop-control/range_loan.rb"),
        include_str!("../../../../src/formal/lean/fixtures/structured-loop-control/upper_early.rb"),
        include_str!(
            "../../../../src/formal/lean/fixtures/structured-loop-control/while_continue.rb"
        ),
    ] {
        parse_module(source).unwrap_or_else(|error| panic!("{error:?}:\n{source}"));
    }
    assert!(
        parse_module(include_str!(
            "../../../../src/formal/lean/fixtures/structured-loop-control/negative/labelled_break.rb"
        ))
        .is_err()
    );
}
