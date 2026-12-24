use rable_syntax::parse;

#[test]
fn exclusive_slice_reference_fixtures_are_syntactically_complete() {
    for source in [
        include_str!("../../../../src/formal/lean/fixtures/exclusive-slice-refs/writeback.rb"),
        include_str!("../../../../src/formal/lean/fixtures/exclusive-slice-refs/forward.rb"),
        include_str!("../../../../src/formal/lean/fixtures/exclusive-slice-refs/empty.rb"),
        include_str!("../../../../src/formal/lean/fixtures/exclusive-slice-refs/mixed_owners.rb"),
        include_str!("../../../../src/formal/lean/fixtures/exclusive-slice-refs/maximum_length.rb"),
        include_str!(
            "../../../../src/formal/lean/fixtures/exclusive-slice-refs/relative_bounds.rb"
        ),
        include_str!("../../../../src/formal/lean/fixtures/exclusive-slice-refs/stale_old.rb"),
        include_str!("../../../../src/formal/lean/fixtures/exclusive-slice-refs/oversized.rb"),
        include_str!("../../../../src/formal/lean/fixtures/exclusive-slice-refs/alias.rb"),
        include_str!(
            "../../../../src/formal/lean/fixtures/exclusive-slice-refs/implicit_shared.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/exclusive-slice-refs/reserved_mutation.rb"
        ),
    ] {
        let p = parse(source).unwrap_or_else(|e| panic!("{source}\n{e:?}"));
        assert!(p.functions.iter().any(|f| f.name == "main"));
    }
}
