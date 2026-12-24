use rable_syntax::parse;

#[test]
fn paired_bitwise_source_fixtures_parse_before_semantic_admission() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../src/formal/lean/fixtures/fixed-bitwise");
    let mut count = 0;
    for entry in std::fs::read_dir(root).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_none_or(|ext| ext != "rb") {
            continue;
        }
        let code = std::fs::read_to_string(&path).unwrap();
        parse(&code).unwrap_or_else(|e| panic!("{}: {e:?}", path.display()));
        count += 1;
    }
    assert_eq!(count, 20);
}
