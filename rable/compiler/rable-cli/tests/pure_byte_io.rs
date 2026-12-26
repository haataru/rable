use std::fs;
use std::path::Path;
use std::process::{Command, Output};

const SOURCE: &str = include_str!("../../../examples/pure-byte-stdio/main.rb");

fn run(action: &str, path: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .arg(action)
        .arg(path)
        .args(args)
        .output()
        .unwrap()
}

fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

#[test]
fn explicit_proof_command_accepts_typed_calls_but_build_never_does() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("main.rb");
    let elf = dir.path().join("program");
    fs::write(&source, SOURCE).unwrap();
    let result = run("verify-byte-stdio", &source, &["--json"]);
    let text = stdout(&result);
    assert!(result.status.success(), "{text}: {:?}", result.stderr);
    for field in [
        "\"profile\":\"typed-pure-byte-stdio-proof-only\"",
        "\"status\":\"verified\"",
        "\"proof_verified\":true",
        "\"admitted\":false",
        "\"execution_supported\":false",
        "\"helper\":\"uppercase_ascii\"",
        "\"normal_paths\":514",
    ] {
        assert!(text.contains(field), "{field}: {text}");
    }
    for action in ["verify", "run", "validate"] {
        assert!(!run(action, &source, &[]).status.success());
    }
    let built = run("build", &source, &["-o", elf.to_str().unwrap()]);
    assert!(!built.status.success());
    assert!(!elf.exists());
    let object = dir.path().join("helper.o");
    assert!(
        !run(
            "build-scalar-object",
            &source,
            &["--entry", "uppercase_ascii", "-o", object.to_str().unwrap()]
        )
        .status
        .success()
    );
    assert!(!object.exists());
    let human = run("verify-byte-stdio", &source, &[]);
    assert!(human.status.success());
    assert!(stdout(&human).contains("No executable emitted."));
}

#[test]
fn json_distinguishes_refuted_unknown_and_outside_profile_without_admission() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("main.rb");
    for (program, status) in [
        (
            SOURCE.replace("return value - 32;", "return value;"),
            "refuted",
        ),
        (SOURCE.replace("status == 0", "status == 1"), "refuted"),
        (
            format!(
                "#[verified] #[total] fn uppercase_ascii(value:u8)->u8 ensures{{true}}{{return value;}}\n#[verified]{}",
                SOURCE.split("#[verified]").last().unwrap()
            ),
            "unknown",
        ),
        (
            SOURCE.replace("uppercase_ascii(byte);", "uppercase_ascii(0);"),
            "error",
        ),
        (format!("mod absent;\n{SOURCE}"), "error"),
    ] {
        fs::write(&source, program).unwrap();
        let result = run("verify-byte-stdio", &source, &["--json"]);
        let text = stdout(&result);
        assert!(!result.status.success());
        assert!(text.contains(&format!("\"status\":\"{status}\"")), "{text}");
        assert!(text.contains("\"admitted\":false"), "{text}");
        assert!(text.contains("\"proof_verified\":false"), "{text}");
        assert!(text.contains("\"execution_supported\":false"), "{text}");
    }
    let help = Command::new(env!("CARGO_BIN_EXE_rable"))
        .args(["verify-byte-stdio", "--help"])
        .output()
        .unwrap();
    assert!(help.status.success());
    assert!(stdout(&help).contains("no executable admission"));
}
