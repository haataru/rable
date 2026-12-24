use rable_syntax::parse_module;

#[test]
fn canonical_mir_fixtures_parse_before_artifact_or_proof_checks() {
    fn check(path: &std::path::Path) -> usize {
        if path.is_dir() {
            return std::fs::read_dir(path)
                .unwrap()
                .map(|e| check(&e.unwrap().path()))
                .sum();
        }
        let source = std::fs::read_to_string(path).unwrap();
        parse_module(&source).unwrap_or_else(|e| panic!("{}: {e:?}", path.display()));
        1
    }
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../src/formal/lean/fixtures/canonical-mir");
    assert_eq!(check(&root), 5);
}
