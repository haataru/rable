use std::{fs, path::Path, process::Command};

fn rable() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rable"))
}

const GOOD: &str = include_str!("../../../examples/literal-stdout/main.rb");

fn verify(path: &Path) -> (Option<i32>, String) {
    let output = rable()
        .arg("verify")
        .arg(path)
        .arg("--json")
        .output()
        .unwrap();
    (
        output.status.code(),
        String::from_utf8(output.stdout).unwrap(),
    )
}

#[test]
fn literal_only_composition_reports_proved_constant_not_runtime_call() {
    let work = tempfile::tempdir().unwrap();
    let source = work.path().join("good.rb");
    fs::write(&source, GOOD).unwrap();
    let (rc, report) = verify(&source);
    assert_eq!(rc, Some(0), "{report}");
    assert!(
        report.contains("\"status\":\"verified\",\"admitted\":true"),
        "{report}"
    );
    assert!(report.contains("\"constant_fold\":{\"helper\":\"uppercase_ascii\",\"input\":97,\"result\":65,\"ordinary_literal_proof\":\"proved\",\"runtime_call\":false}"), "{report}");
}

#[test]
fn every_unproved_or_unsupported_literal_composition_refuses_emission() {
    let variants = [
        (
            GOOD.replace("return value - 32", "return value - 31"),
            "refuted",
        ),
        (
            GOOD.replace(
                "ensures { value < 97 || value > 122 || result == value - 32 }",
                "ensures { true }",
            )
            .replace(
                "ensures { (value >= 97 && value <= 122) || result == value }",
                "ensures { true }",
            ),
            "unknown",
        ),
        (
            GOOD.replace("uppercase_ascii(97)", "uppercase_ascii(96+1)"),
            "error",
        ),
        (
            GOOD.replace("uppercase_ascii(97)", "uppercase_ascii(256)"),
            "error",
        ),
        (
            GOOD.replace(
                "let output:u8 = uppercase_ascii(97);",
                "let x:u8=97; let output:u8=uppercase_ascii(x);",
            ),
            "error",
        ),
        (
            GOOD.replace(
                "let output:u8 = uppercase_ascii(97);",
                "let mut output:u8 = uppercase_ascii(97);",
            ),
            "error",
        ),
        (
            GOOD.replace(
                "fn uppercase_ascii(value:u8)",
                "fn uppercase_ascii(value:u16)",
            ),
            "error",
        ),
        (GOOD.replace("#[total]", ""), "error"),
        (
            GOOD.replace(
                "fn uppercase_ascii(value:u8) -> u8",
                "fn uppercase_ascii(value:u8) -> u8 requires { value == 97 }",
            ),
            "error",
        ),
        (
            GOOD.replace(
                "let ok:bool",
                "let second:u8=uppercase_ascii(98); let ok:bool",
            ),
            "error",
        ),
        (
            GOOD.replace(
                "let ok:bool",
                "let mut raw:u8=0; let input_status:u8=io_read_byte(&mut raw); let ok:bool",
            ),
            "error",
        ),
        (
            GOOD.replace(
                "let ok:bool",
                "let ignored:bool=io_write_byte(output); let ok:bool",
            ),
            "error",
        ),
        (GOOD.replace("effects [Io]", "effects [Io, Alloc]"), "error"),
        (GOOD.replace("uppercase_ascii", "io_write_byte"), "error"),
        (
            format!("{GOOD}\n#[verified] #[total] fn extra()->u8{{return 0;}}"),
            "error",
        ),
        (
            GOOD.replace(
                "ensures { result == 0 || result == 3 }",
                "ensures { result == 99 }",
            ),
            "refuted",
        ),
    ];
    let work = tempfile::tempdir().unwrap();
    let source = work.path().join("bad.rb");
    let target = work.path().join("unadmitted");
    for (text, expected) in variants {
        fs::write(&source, &text).unwrap();
        let (rc, report) = verify(&source);
        assert_eq!(rc, Some(1), "{text}: {report}");
        assert!(
            report.contains(&format!("\"status\":\"{expected}\",\"admitted\":false")),
            "{text}: {report}"
        );
        let failure = rable()
            .arg("build")
            .arg(&source)
            .arg("-o")
            .arg(&target)
            .output()
            .unwrap();
        assert_eq!(failure.status.code(), Some(1), "{text}: {:?}", failure);
        assert!(!target.exists(), "unexpected native artifact for {text}");
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn native_literal_stdout_and_existing_independent_model_match() {
    use std::process::Stdio;
    let work = tempfile::tempdir().unwrap();
    let source = work.path().join("good.rb");
    let executable = work.path().join("literal");
    fs::write(&source, GOOD).unwrap();
    let build = rable()
        .arg("build")
        .arg(&source)
        .arg("-o")
        .arg(&executable)
        .output()
        .unwrap();
    assert!(build.status.success(), "{:?}", build);
    let native = Command::new(&executable)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert_eq!(native.status.code(), Some(0));
    assert_eq!(native.stdout, b"A");
    let run = rable()
        .arg("run")
        .arg(&source)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert_eq!(run.status.code(), Some(0));
    assert_eq!(run.stdout, b"A");
    let validate = rable().arg("validate").arg(&source).output().unwrap();
    assert!(validate.status.success(), "{validate:?}");
    let evidence = String::from_utf8(validate.stderr).unwrap();
    assert!(
        evidence.contains("constant-folded, no runtime helper call"),
        "{evidence}"
    );
    assert!(
        evidence.contains("516 controlled native exit/output observations"),
        "{evidence}"
    );
    assert!(
        evidence.contains("516 deterministic I/O policies"),
        "{evidence}"
    );
}
