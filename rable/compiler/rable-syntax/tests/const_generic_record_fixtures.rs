use rable_syntax::parse_module;

#[test]
fn const_generic_record_fixtures_are_syntactically_complete() {
    for source in [
        include_str!("../../../../src/formal/lean/fixtures/const-generic-records/abi_boundary.rb"),
        include_str!(
            "../../../../src/formal/lean/fixtures/const-generic-records/negative/abi_cap.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/const-generic-records/negative/bounds.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/const-generic-records/negative/empty_root.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/const-generic-records/negative/false_frame.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/const-generic-records/negative/layout_cap.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/const-generic-records/negative/nested_const_template.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/const-generic-records/negative/phantom_cap.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/const-generic-records/negative/phantom_mismatch.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/const-generic-records/negative/signed.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/const-generic-records/negative/unknown.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/const-generic-records/negative/unused_invalid_leaf.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/const-generic-records/negative/wrong_marker.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/const-generic-records/negative/zero_type_mismatch.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/const-generic-records/owned_response.rb"
        ),
        include_str!(
            "../../../../src/formal/lean/fixtures/const-generic-records/queue/geometry.rb"
        ),
        include_str!("../../../../src/formal/lean/fixtures/const-generic-records/queue/main.rb"),
        include_str!(
            "../../../../src/formal/lean/fixtures/const-generic-records/queue/operations.rb"
        ),
        include_str!("../../../../src/formal/lean/fixtures/const-generic-records/zero_phantom.rb"),
    ] {
        parse_module(source).unwrap_or_else(|error| panic!("{error:?}:\n{source}"));
    }
}
