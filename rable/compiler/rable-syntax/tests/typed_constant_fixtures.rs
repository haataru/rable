use rable_syntax::parse_module;

#[test]
fn typed_constant_fixtures_are_syntactically_complete() {
    for source in [
        include_str!("../../../../src/formal/lean/fixtures/typed-constants/module/main.rb"),
        include_str!("../../../../src/formal/lean/fixtures/typed-constants/module/config.rb"),
        include_str!("../../../../src/formal/lean/fixtures/typed-constants/scalars.rb"),
        include_str!("../../../../src/formal/lean/fixtures/typed-constants/queue.rb"),
        include_str!("../../../../src/formal/lean/fixtures/typed-constants/empty_and_generic.rb"),
        include_str!("../../../../src/formal/lean/fixtures/typed-constants/unknown.rb"),
        include_str!("../../../../src/formal/lean/fixtures/typed-constants/cycle.rb"),
        include_str!("../../../../src/formal/lean/fixtures/typed-constants/dead_cycle.rb"),
        include_str!("../../../../src/formal/lean/fixtures/typed-constants/overflow.rb"),
        include_str!("../../../../src/formal/lean/fixtures/typed-constants/negative_shift.rb"),
        include_str!("../../../../src/formal/lean/fixtures/typed-constants/shift_count.rb"),
        include_str!("../../../../src/formal/lean/fixtures/typed-constants/division_zero.rb"),
        include_str!("../../../../src/formal/lean/fixtures/typed-constants/wrong_capacity.rb"),
        include_str!("../../../../src/formal/lean/fixtures/typed-constants/oversized_capacity.rb"),
        include_str!("../../../../src/formal/lean/fixtures/typed-constants/assignment.rb"),
        include_str!("../../../../src/formal/lean/fixtures/typed-constants/borrow.rb"),
        include_str!("../../../../src/formal/lean/fixtures/typed-constants/private/config.rb"),
        include_str!("../../../../src/formal/lean/fixtures/typed-constants/private/main.rb"),
        include_str!("../../../../src/formal/lean/fixtures/typed-constants/false_contract.rb"),
    ] {
        parse_module(source).unwrap_or_else(|error| panic!("{error:?}:\n{source}"));
    }
}
