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
