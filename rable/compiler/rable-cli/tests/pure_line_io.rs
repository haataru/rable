use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

const SOURCE: &str = r#"
#[verified] fn main()->u64 effects [Io] ensures { result <= 4 } {
    let mut lo:u64=0;
    let mut hi:u64=0;
    let mut used:u64=0;
    let kind:u8=io_read_line16(&mut lo,&mut hi,&mut used);
    assert(used <= 16);
    if kind == 1 { assert(used > 0); return 1; }
    if kind == 2 { assert(used == 0); return 2; }
    if kind == 3 { assert(used == 16); return 3; }
    if kind == 4 { return 4; }
    assert(kind == 0);
    return 0;
}
"#;

fn run(action: &str, path: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .arg(action)
        .arg(path)
        .args(args)
        .output()
        .unwrap()
}

fn check(source: &Path, expected: &str) -> String {
    let output = run("verify-line-stdio", source, &["--json"]);
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    assert_eq!(
        output.status.success(),
        expected == "verified",
        "{text}: {:?}",
        output.stderr
    );
    assert!(
        text.contains(&format!("\"status\":\"{expected}\"")),
        "{text}"
    );
    assert!(text.contains("\"execution_supported\":false"), "{text}");
    assert!(text.contains("\"admitted\":false"), "{text}");
    assert!(text.contains("\"transport_verified\":false"), "{text}");
    text
}

#[test]
fn all_five_completed_statuses_are_possible_and_class_constraints_are_proved() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("main.rb");
    fs::write(&source, SOURCE).unwrap();
    check(&source, "verified");
    // No status case can disappear due to a contradictory projected domain.
    for kind in 0..=4 {
        fs::write(
            &source,
            SOURCE.replace("assert(used <= 16);", &format!("assert(kind != {kind});")),
        )
        .unwrap();
        check(&source, "refuted");
    }
    fs::write(&source, SOURCE.replace("result <= 4", "result < 4")).unwrap();
    check(&source, "refuted");
    fs::write(
        &source,
        format!(
            "{SOURCE}\n#[verified] #[total] fn unrelated()->u64 ensures{{result==1}}{{return 0;}}"
        ),
    )
    .unwrap();
    check(&source, "refuted");
    // Proof does not assume zero padding or fabricate reads.
    fs::write(
        &source,
        SOURCE.replace("assert(used <= 16);", "assert(lo == 0);"),
    )
    .unwrap();
    check(&source, "refuted");
}

#[test]
fn modeled_read_cannot_be_confused_with_ordinary_source_or_a_second_effect() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("main.rb");
    for program in [
        SOURCE.replace("let mut lo:u64=0", "let mut lo:u64=1"),
        SOURCE.replace("let mut lo:u64=0", "let mut io_read_line16:u64=0"),
        SOURCE.replace("&mut lo,&mut hi", "&mut hi,&mut lo"),
        SOURCE.replace("&mut lo,&mut hi", "&mut lo,&mut lo"),
        SOURCE.replace("let kind:u8", "let mut kind:u8"),
        SOURCE.replace("#[verified]", "#[verified] #[total]"),
        SOURCE.replace("ensures { result <= 4 }", "ensures { kind <= 4 }"),
        SOURCE.replace(
            "result <= 4",
            &format!("result <= 4{}", " && true".repeat(150)),
        ),
        SOURCE.replace(
            "assert(used <= 16);",
            "let second:u8=io_read_line16(&mut lo,&mut hi,&mut used);",
        ),
        format!("#[verified] #[total] fn io_read_line16()->u8 {{return 0;}}\n{SOURCE}"),
        format!("{SOURCE}\n#[verified] #[total] fn invalid()->u64 {{return main(0,0,0,0);}}"),
    ] {
        fs::write(&source, program).unwrap();
        check(&source, "error");
    }
}

#[test]
fn imported_measurement_parser_and_transport_are_checked_without_native_admission() {
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../library/temperature_line_stdio_example.rb");
    let text = check(&source, "verified");
    for name in ["parse_line", "unpack_line_words", "status"] {
        assert!(text.contains(name), "{name}: {text}");
    }
    let dir = tempfile::tempdir().unwrap();
    let artifact = dir.path().join("program");
    for action in ["verify", "run", "validate"] {
        assert!(!run(action, &source, &[]).status.success());
    }
    for action in ["build", "build-byte-stdio"] {
        assert!(
            !run(action, &source, &["-o", artifact.to_str().unwrap()])
                .status
                .success()
        );
        assert!(!artifact.exists());
    }
}

#[test]
fn canonical_module_aliases_bind_actual_helpers_and_respect_visibility() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("main.rb");
    let helper = dir.path().join("transform.rb");
    let library = "#[verified] #[total] pub fn classify(k:u8)->u64 ensures{result==cast::<u64>(k)}{return cast::<u64>(k);}";
    fs::write(&helper, library).unwrap();
    let body = SOURCE.replace("return 0;", "return classify(kind);");
    let program = format!("mod transform;\nuse crate::transform::classify;\n{body}");
    fs::write(&source, &program).unwrap();
    let proof = check(&source, "verified");
    assert!(
        proof.contains("__rable_module_") && proof.contains("classify"),
        "{proof}"
    );
    fs::write(&helper, library.replace("pub fn", "fn")).unwrap();
    check(&source, "error");
    fs::write(&helper, library).unwrap();
    fs::write(
        &source,
        program.replace(
            "use crate::transform::classify;",
            "use crate::transform::classify as io_read_line16;",
        ),
    )
    .unwrap();
    check(&source, "error");
    // Root main's projected signature must never leak as a callable helper.
    let aliased = format!(
        "mod transform;\n{}",
        SOURCE.replace("fn main", "pub fn main")
    );
    fs::write(&source, aliased).unwrap();
    fs::write(
        &helper,
        "use crate::main as entry; #[verified] #[total] fn bad()->u64{return entry(0,0,0,0);}",
    )
    .unwrap();
    check(&source, "error");
}

#[test]
fn reference_interprets_actual_imported_measurement_parser_for_all_terminal_kinds() {
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../library/temperature_line_stdio_example.rb");
    let output = run(
        "interpret-line-stdio",
        &source,
        &[
            "3931203932:eof",
            "39312039320a7461696c:none",
            ":eof",
            "3931203932:error",
            "3132333435363738414243444546474858:none",
            "313233343536373841424344454647480a:none",
        ],
    );
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success(), "{text}: {:?}", output.stderr);
    assert!(text.contains("\"proof_verified\":true"));
    assert!(text.contains("\"admitted\":false"));
    assert!(text.contains("\"execution_supported\":false"));
    assert!(text.contains("\"transport_verified\":false"));
    for expected in [
        r#"{"kind":1,"lo":215706775865,"hi":0,"used":5,"attempts":6,"consumed":5,"unused_replies":0,"result":2}"#,
        r#"{"kind":0,"lo":215706775865,"hi":0,"used":5,"attempts":6,"consumed":6,"unused_replies":4,"result":2}"#,
        r#"{"kind":2,"lo":0,"hi":0,"used":0,"attempts":1,"consumed":0,"unused_replies":0,"result":50001}"#,
        r#"{"kind":4,"lo":215706775865,"hi":0,"used":5,"attempts":6,"consumed":5,"unused_replies":0,"result":50002}"#,
        r#"{"kind":3,"lo":4050765991979987505,"hi":5208208757389214273,"used":16,"attempts":17,"consumed":17,"unused_replies":0,"result":40004}"#,
        r#"{"kind":0,"lo":4050765991979987505,"hi":5208208757389214273,"used":16,"attempts":17,"consumed":17,"unused_replies":0,"result":40001}"#,
    ] {
        assert!(text.contains(expected), "{expected}: {text}");
    }
}

#[test]
fn reference_completion_and_proof_fail_closed_without_partial_output() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("main.rb");
    fs::write(&source, SOURCE).unwrap();
    for cases in [
        vec!["0a:none", "41:none"], // earlier completed case must not leak a partial report
        vec![":none"],
        vec!["a:eof"],
        vec!["+1:eof"],
        vec!["00:invalid"],
        vec![],
    ] {
        let output = run("interpret-line-stdio", &source, &cases);
        assert!(!output.status.success(), "{cases:?}: {:?}", output.stdout);
        assert!(output.stdout.is_empty(), "{cases:?}: {:?}", output.stdout);
    }
    fs::write(&source, SOURCE.replace("result <= 4", "result < 4")).unwrap();
    let output = run("interpret-line-stdio", &source, &["0a:none"]);
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains("not proved"));
}

#[test]
fn reference_totality_does_not_override_operational_fuel() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("main.rb");
    let slow = SOURCE.replace("assert(used <= 16);", "let mut n:u64=0; while n < 100000 invariant { n <= 100000 } decreases {100000-n} { n=n+1; }");
    fs::write(&source, slow).unwrap();
    check(&source, "verified");
    let output = run("interpret-line-stdio", &source, &["0a:none"]);
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("StepLimit"),
        "{:?}",
        output.stderr
    );
}

#[test]
fn abi_preparation_is_separate_and_requires_the_original_source_proof() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("main.rb");
    fs::write(&source, SOURCE).unwrap();
    let output = run("verify-line-abi", &source, &[]);
    assert!(output.status.success(), "{:?}", output.stderr);
    assert!(
        String::from_utf8_lossy(&output.stdout)
            .contains("No native I/O admission or object emitted")
    );
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
    fs::write(&source, SOURCE.replace("result <= 4", "result < 4")).unwrap();
    let output = run("verify-line-abi", &source, &[]);
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("source line continuation not proved")
    );
}

#[test]
fn build_line_stdio_fails_closed_before_publication() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("main.rb");
    let output = dir.path().join("elf");
    let out = output.to_str().unwrap();
    fs::write(&source, SOURCE).unwrap();
    // The public line route is separate from all previously admitted paths.
    for action in ["build", "build-byte-stdio"] {
        assert!(!run(action, &source, &["-o", out]).status.success());
        assert!(!output.exists());
    }
    // Existing output is not overwritten, even for an admissible source.
    fs::write(&output, b"keep me").unwrap();
    assert!(
        !run("build-line-stdio", &source, &["-o", out])
            .status
            .success()
    );
    assert_eq!(fs::read(&output).unwrap(), b"keep me");
    let missing = dir.path().join("missing-output");
    let missing = missing.to_str().unwrap();
    // This would pass ordinary proof-only checking but cannot prove a
    // compact exit value. No low-eight-bit truncation is permitted.
    let large = SOURCE
        .replace("result <= 4", "true")
        .replace("return 0;", "return 256;");
    fs::write(&source, large).unwrap();
    assert!(
        !run("build-line-stdio", &source, &["-o", missing])
            .status
            .success()
    );
    assert!(!Path::new(missing).exists());
    // False original contract and an out-of-profile effect also fail.
    for program in [
        SOURCE.replace("result <= 4", "result < 4"),
        SOURCE.replace("effects [Io]", "effects [Io, Alloc]"),
    ] {
        fs::write(&source, program).unwrap();
        assert!(
            !run("build-line-stdio", &source, &["-o", missing])
                .status
                .success()
        );
        assert!(!Path::new(missing).exists());
    }
    let help = Command::new(env!("CARGO_BIN_EXE_rable"))
        .args(["build-line-stdio", "--help"])
        .output()
        .unwrap();
    assert!(help.status.success());
    assert!(String::from_utf8_lossy(&help.stdout).contains("never overwrites output"));
}
