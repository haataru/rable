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
fn explicit_proof_command_accepts_typed_calls_but_standard_build_never_does() {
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

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn dedicated_build_publishes_one_reusable_checked_elf() {
    use std::io::Write;
    use std::process::Stdio;

    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("main.rb");
    let elf = dir.path().join("program");
    fs::write(&source, SOURCE).unwrap();
    let result = run("build-byte-stdio", &source, &["-o", elf.to_str().unwrap()]);
    let text = stdout(&result);
    assert!(
        result.status.success(),
        "{text}: {:?}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(
        text.contains("516 decoded and 516 controlled native cases"),
        "{text}"
    );
    assert!(text.contains("512 decoded actual helper calls"), "{text}");
    assert!(text.contains("514 distinct modeled observations"), "{text}");
    let original = fs::read(&elf).unwrap();
    for input in [0u8, 65, 97, 122, 123, 255] {
        let mut child = Command::new(&elf)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(&[input, 42]).unwrap();
        let result = child.wait_with_output().unwrap();
        assert_eq!(result.status.code(), Some(0));
        assert_eq!(result.stdout, [input.to_ascii_uppercase()]);
    }
    let eof = Command::new(&elf).stdin(Stdio::null()).output().unwrap();
    assert_eq!(eof.status.code(), Some(1));
    assert!(eof.stdout.is_empty());
    assert_eq!(fs::read(&elf).unwrap(), original);
    let collision = run("build-byte-stdio", &source, &["-o", elf.to_str().unwrap()]);
    assert!(!collision.status.success());
    assert_eq!(fs::read(&elf).unwrap(), original);
}

#[test]
fn dedicated_build_refuses_unproved_or_outside_profile_sources() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("main.rb");
    let elf = dir.path().join("program");
    for program in [
        SOURCE.replace("return value - 32;", "return value;"),
        SOURCE.replace("status == 0", "status == 1"),
        SOURCE.replace("uppercase_ascii(byte);", "uppercase_ascii(0);"),
        format!(
            "#[verified] #[total] fn uppercase_ascii(value:u8)->u8 ensures{{true}}{{return value;}}\n#[verified]{}",
            SOURCE.split("#[verified]").last().unwrap()
        ),
    ] {
        fs::write(&source, program).unwrap();
        let result = run("build-byte-stdio", &source, &["-o", elf.to_str().unwrap()]);
        assert!(!result.status.success());
        assert!(!elf.exists());
    }
}
