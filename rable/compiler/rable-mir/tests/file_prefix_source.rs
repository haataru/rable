use rable_mir::file_prefix::{FilePrefixPlan, check, lower_file_prefix_source};

const SOURCE: &str = include_str!("fixtures/file-prefix/acquire-prefix-draft.rb.txt");
const VALIDATOR: &str = include_str!("fixtures/byte-buffer/file-validator.rb");

fn lower(s: &str) -> FilePrefixPlan {
    let source = rable_syntax::parse(s).expect("fixture must parse");
    lower_file_prefix_source(&source).expect("exact prefix AST must match")
}

fn rejects(s: &str) {
    // These are intentionally parsed source mutations, not only syntax errors.
    let source = rable_syntax::parse(s).expect("mutation must parse");
    assert!(
        lower_file_prefix_source(&source).is_err(),
        "unexpected accepted source: {s}"
    );
}

fn changed(old: &str, new: &str) {
    let source = SOURCE.replace("\r\n", "\n");
    assert!(source.contains(old), "mutation must change actual source");
    rejects(&source.replace(old, new));
}

fn with_bound(limit: u64) -> String {
    let n = limit.to_string();
    SOURCE
        .replace(
            "vec_try_reserve(&mut main_bytes, 16)",
            &format!("vec_try_reserve(&mut main_bytes, {n})"),
        )
        .replace("total < 16", &format!("total < {n}"))
        .replace("total <= 16", &format!("total <= {n}"))
        .replace(
            "proof_cap(&main_bytes) == 16",
            &format!("proof_cap(&main_bytes) == {n}"),
        )
        .replace("16 - total", &format!("{n} - total"))
        .replace("total == 16", &format!("total == {n}"))
}

#[test]
fn actual_parsed_source_matches_canonical_graph_for_each_bound() {
    for limit in 0..=16 {
        let p = lower(&with_bound(limit));
        assert_eq!(p, FilePrefixPlan::canonical(limit).unwrap());
        check(&p).unwrap();
    }
    rejects(&with_bound(17));
    let renamed = SOURCE
        .replace("reader", "handle")
        .replace("main_bytes", "buffer")
        .replace("snapshot:", "copied:")
        .replace("snapshot =", "copied =")
        .replace("Ok(snapshot)", "Ok(copied)");
    assert_eq!(lower(&renamed), lower(SOURCE));
}

#[test]
fn rejects_altered_program_shape_contracts_and_type_identity() {
    changed("struct FilePrefix {", "struct FilePrefix<T> {");
    changed("lo: u64,", "lo: i64,");
    changed("lo: u64,\n    hi: u64,", "hi: u64,\n    lo: u64,");
    changed("fn acquire_prefix()", "fn other()");
    changed("effects [Alloc, Io]", "effects [Alloc]");
    changed(
        "ensures { proof_file_prefix_outcome(result) }",
        "ensures { true }",
    );
    changed(
        "ensures { proof_file_all_resources_closed() }",
        "ensures { proof_file_prefix_outcome(result) }",
    );
    changed(
        "ensures { proof_file_prefix_outcome(result) }",
        "requires { false } ensures { proof_file_prefix_outcome(result) }",
    );
    rejects(&format!("{SOURCE}\nstruct Extra {{value:u64,}}"));
    rejects(&format!("{SOURCE}\nfn unused() -> u8 {{ return 1; }}"));

    // Even metadata which could disappear during ordinary elaboration
    // must not be silently accepted by this closed parsed-source route.
    let mut ast = rable_syntax::parse(SOURCE).unwrap();
    ast.scalar_only_generic_functions
        .insert("acquire_prefix".into());
    assert!(lower_file_prefix_source(&ast).is_err());
    let mut ast = rable_syntax::parse(SOURCE).unwrap();
    ast.functions[0].effects = vec![rable_syntax::Effect::Io; 2];
    assert!(lower_file_prefix_source(&ast).is_err());
}

#[test]
fn rejects_altered_path_and_acquisition_roles() {
    changed(
        "vec_try_push(&mut path, 105)",
        "vec_try_push(&mut path, 106)",
    );
    changed(
        "vec_try_reserve(&mut path, 9)",
        "vec_try_reserve(&mut path, 8)",
    );
    changed("file_open_readonly(&path)", "file_open_readonly(&mut path)");
    changed(
        "let mut reader: File = f;",
        "let mut reader: File = open_error;",
    );
    changed(
        "vec_try_reserve(&mut probe, 1)",
        "vec_try_reserve(&mut probe, 0)",
    );
    changed("total = total + actual;", "total = total + requested;");
    changed(
        "invariant { proof_file_matches_main_prefix(&reader, &main_bytes) }",
        "invariant { true }",
    );
    changed("decreases { 16 - total }", "decreases { total }");
    changed("if full {", "if complete {");
    changed(
        "file_read_into(&mut reader, &mut probe,",
        "file_read_into(&mut reader, &mut main_bytes,",
    );
    changed(
        "if probe_eof { complete = true; }",
        "if probe_eof { complete = false; }",
    );
}

#[test]
fn rejects_wrong_snapshot_guard_representation_or_consumer() {
    changed(
        "new FilePrefix {lo:0, hi:0, used:0}",
        "new FilePrefix {lo:1, hi:0, used:0}",
    );
    changed(
        "new FilePrefix {lo:0, hi:0, used:0}",
        "new FilePrefix {hi:0, lo:0, used:0}",
    );
    changed(
        "if complete {\n                        // Conceptual",
        "if full {\n                        // Conceptual",
    );
    changed(
        "snapshot = file_prefix_snapshot(&main_bytes);",
        "snapshot = file_prefix_snapshot(&probe);",
    );
    changed(
        "snapshot = file_prefix_snapshot(&main_bytes);",
        "snapshot = file_prefix_snapshot(&mut main_bytes);",
    );
    changed(
        "snapshot = file_prefix_snapshot(&main_bytes);",
        "snapshot.used = 0;",
    );
    changed(
        "snapshot = file_prefix_snapshot(&main_bytes);",
        "snapshot = file_prefix_snapshot(&main_bytes); consumer(snapshot);",
    );
    changed(
        "snapshot = file_prefix_snapshot(&main_bytes);",
        "snapshot = file_prefix_snapshot(&main_bytes); return Result::<FilePrefix,u8>::Ok(snapshot);",
    );
    changed(
        "return Result::<FilePrefix,u8>::Ok(snapshot);",
        "return Result::<FilePrefix,u8>::Ok(new FilePrefix {lo:0,hi:0,used:0});",
    );
}

#[test]
fn rejects_cleanup_result_substitutions_and_legacy_admission() {
    changed(
        "let closed: bool = file_close(reader);",
        "let closed: bool = false;",
    );
    changed(
        "vec_drop(probe);\n                vec_drop(main_bytes);",
        "vec_drop(main_bytes);\n                vec_drop(probe);",
    );
    changed(
        "vec_drop(probe);\n                vec_drop(main_bytes);",
        "vec_drop(probe);",
    );
    changed("if closed {", "if ready {");
    changed(
        "let ready: bool = primary == 0;",
        "let ready: bool = primary == 4;",
    );
    changed(
        "return Result::<FilePrefix,u8>::Err(primary);",
        "return Result::<FilePrefix,u8>::Err(0);",
    );
    changed(
        "return Result::<FilePrefix,u8>::Err(7);",
        "return Result::<FilePrefix,u8>::Err(2);",
    );
    changed(
        "let ready: bool = primary == 0;",
        "consumer(snapshot); let ready: bool = primary == 0;",
    );
    let ast = rable_syntax::parse(SOURCE).unwrap();
    assert!(rable_mir::lower(&ast).is_err());
    assert!(rable_mir::file_validator::lower_source(&ast).is_err());
    assert!(rable_mir::byte_buffer::lower_source_file(&ast).is_err());
    assert!(rable_mir::stream_loop::lower_source(&ast).is_err());
    assert!(rable_mir::bulk_stream_loop::lower_source(&ast).is_err());

    let old = rable_syntax::parse(VALIDATOR).unwrap();
    assert!(rable_mir::file_validator::lower_source(&old).is_ok());
    assert!(lower_file_prefix_source(&old).is_err());
}
