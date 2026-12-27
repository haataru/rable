use rable_mir::file_prefix_composite::{
    CheckedFilePrefixComposite, check_file_prefix_composite_source,
};

const ACQUIRE: &str = include_str!("fixtures/file-prefix/acquire-prefix-draft.rb.txt");
const ENTRY: &str = include_str!("fixtures/file-prefix/composite-entry-draft.rb.txt");

fn source() -> String {
    format!("{ACQUIRE}\n{ENTRY}").replace("\r\n", "\n")
}

fn checked(text: &str) -> CheckedFilePrefixComposite {
    let source = rable_syntax::parse(text).expect("fixture must parse");
    check_file_prefix_composite_source(&source).expect("expected exact checked projection")
}

fn rejects(text: &str) {
    let ast = rable_syntax::parse(text).expect("mutation must parse");
    assert!(
        check_file_prefix_composite_source(&ast).is_err(),
        "unexpected checked composite: {text}"
    );
}

fn changed(old: &str, new: &str) {
    let source = source();
    assert!(source.contains(old), "mutation must change actual source");
    rejects(&source.replace(old, new));
}

fn with_bound(limit: u64) -> String {
    let n = limit.to_string();
    source()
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
fn actual_complete_source_binds_both_partitions_same_bound_and_exact_entry() {
    for limit in 0..=16 {
        let s = with_bound(limit);
        let ast = rable_syntax::parse(&s).unwrap();
        let p = checked(&s);
        p.recheck().unwrap();
        assert_eq!(p.acquisition().plan().limit, limit);
        assert_eq!(p.continuation().limit(), limit);
        assert_eq!(p.continuation().entry_name(), "analyze");
        let entries = p.continuation().checked_entries().unwrap();
        assert_eq!(entries.helper.name, "analyze");
        assert_eq!(
            p.entry(),
            ast.functions.iter().find(|f| f.name == "main").unwrap()
        );
        assert_eq!(p.bindings().acquired(), "acquired");
        assert_eq!(p.bindings().snapshot(), "prefix");
        assert_eq!(p.bindings().error(), "code");
    }
    rejects(&with_bound(17));

    // Function order and disjoint local names cannot change checked identity.
    let renamed = source()
        .replace("let acquired:", "let operation:")
        .replace("match acquired {", "match operation {")
        .replace("Ok(prefix)", "Ok(copy)")
        .replace(
            "analyze(prefix.lo, prefix.hi, prefix.used)",
            "analyze(copy.lo, copy.hi, copy.used)",
        )
        .replace("Err(code)", "Err(failure)")
        .replace("128 + code", "128 + failure");
    let p = checked(&renamed);
    assert_eq!(p.bindings().acquired(), "operation");
    assert_eq!(p.bindings().snapshot(), "copy");
    assert_eq!(p.bindings().error(), "failure");
    let mut ast = rable_syntax::parse(&renamed).unwrap();
    ast.functions.swap(0, 2);
    check_file_prefix_composite_source(&ast)
        .unwrap()
        .recheck()
        .unwrap();
}

#[test]
fn no_extra_declarations_metadata_or_imports_are_ignored() {
    rejects(&format!("{}\nfn unused()->u8{{return 1;}}", source()));
    rejects(&format!("{}\nstruct Extra{{value:u8,}}", source()));
    rejects(&format!("{}\nenum Extra{{A(u8)}}", source()));
    for item in ["mod external;", "use crate::external::score;"] {
        assert!(rable_syntax::parse(&format!("{item}\n{}", source())).is_err());
    }
    let mut ast = rable_syntax::parse(&source()).unwrap();
    ast.scalar_only_generic_functions.insert("analyze".into());
    assert!(check_file_prefix_composite_source(&ast).is_err());
    let mut ast = rable_syntax::parse(&source()).unwrap();
    ast.functions[1] = ast.functions[0].clone();
    assert!(check_file_prefix_composite_source(&ast).is_err());
    // No effects disappear by splitting into a helper-only program.
    changed(
        "#[verified] #[total]\nfn analyze",
        "#[verified]\nfn analyze",
    );
    changed(
        "analyze(lo:u64, hi:u64, used:u64) -> u8",
        "analyze(lo:u64, hi:u64, used:u64) -> u8 effects [Io]",
    );
    changed(
        "analyze(lo:u64, hi:u64, used:u64)",
        "analyze(lo:i64, hi:u64, used:u64)",
    );
    changed("return 3;", "return acquire_prefix();");
}

#[test]
fn actual_entry_requires_exact_clauses_effects_and_dispatch() {
    changed("fn main() -> u8", "fn other_main() -> u8");
    changed("fn main() -> u8", "fn main(x:u8) -> u8");
    changed(
        "fn main() -> u8 effects [Alloc, Io]",
        "fn main() -> u8 effects [Io]",
    );
    changed(
        "ensures { proof_file_composite_outcome(result) }",
        "ensures { true }",
    );
    changed(
        "ensures { proof_file_composite_outcome(result) }",
        "requires { false } ensures { proof_file_composite_outcome(result) }",
    );
    changed(
        "ensures { proof_file_composite_outcome(result) }",
        "ensures { proof_file_prefix_outcome(result) }",
    );
    changed("let acquired:", "let mut acquired:");
    changed(
        "let acquired: Result<FilePrefix,u8> = acquire_prefix();",
        "let acquired: Result<FilePrefix,u8> = acquire_prefix(); let other: u8 = 0;",
    );
    changed(
        "let acquired: Result<FilePrefix,u8>",
        "let acquired: Result<FilePrefix,u16>",
    );
    changed("= acquire_prefix();", "= analyze(0,0,0);");
    changed("match acquired {", "match acquire_prefix() {");
    changed("match acquired {", "match other {");
    changed(
        "Result::<FilePrefix,u8>::Ok(prefix) =>",
        "Result::<FilePrefix,u8>::Err(prefix) =>",
    );
    changed("Ok(prefix)", "Ok(acquired)");
}

#[test]
fn actual_entry_uses_all_lanes_in_order_only_in_ok_and_exact_transport_tag() {
    changed(
        "analyze(prefix.lo, prefix.hi, prefix.used)",
        "analyze(prefix.hi, prefix.lo, prefix.used)",
    );
    changed(
        "analyze(prefix.lo, prefix.hi, prefix.used)",
        "analyze(prefix.lo, prefix.lo, prefix.used)",
    );
    changed(
        "analyze(prefix.lo, prefix.hi, prefix.used)",
        "analyze(prefix.lo, prefix.hi, 0)",
    );
    changed(
        "analyze(prefix.lo, prefix.hi, prefix.used)",
        "analyze(other.lo, prefix.hi, prefix.used)",
    );
    changed(
        "return analyze(prefix.lo, prefix.hi, prefix.used);",
        "let a:u8 = analyze(prefix.lo, prefix.hi, prefix.used); return a;",
    );
    changed(
        "return analyze(prefix.lo, prefix.hi, prefix.used);",
        "return 3;",
    );
    changed("return 128 + code;", "return analyze(0,0,0);");
    changed("return 128 + code;", "return 127 + code;");
    changed("return 128 + code;", "return 128 + 3;");
    changed("return 128 + code;", "return 128 - code;");
    changed("return 128 + code;", "return 128 + other;");
    changed("return 128 + code;", "return code;");
}

#[test]
fn checked_projection_is_not_the_composite_proof_or_ordinary_admission() {
    // False or inadequate helper obligations may still be perfectly well
    // typed. These must fail later symbolic verification, not be treated as
    // proof by this structural projection.
    let p = checked(&source().replace("requires { used <= 16 }", "requires { false }"));
    p.recheck().unwrap();
    let p =
        checked(&source().replace("if used == 0 { return 0; }", "if used == 0 { return 128; }"));
    p.recheck().unwrap();

    let ast = rable_syntax::parse(&source()).unwrap();
    assert!(rable_mir::lower(&ast).is_err());
    assert!(rable_mir::file_prefix::check_file_prefix_source(&ast).is_err());
}
