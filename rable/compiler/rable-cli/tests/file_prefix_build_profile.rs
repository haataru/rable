//! Explicit file-prefix selection tests. Negative tests do not launch a
//! generated process; the single named positive test compiles a checked
//! fixed-path program and runs only its own benign scratch fixtures.
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const SOURCE: &str = include_str!("../../../examples/closed-file-prefix/main.rb");
fn run(cwd: &Path, command: &str, source: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .current_dir(cwd)
        .arg(command)
        .arg(source)
        .args(args)
        .output()
        .unwrap()
}
fn text(o: &Output) -> String {
    format!(
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}
fn rejected(o: &Output) {
    assert!(!o.status.success(), "{}", text(o));
    assert!(o.stdout.is_empty(), "{}", text(o));
}
fn profile(cwd: &Path, source: &Path, output: &Path) -> Output {
    run(
        cwd,
        "build",
        source,
        &["--profile", "file-prefix", "-o", output.to_str().unwrap()],
    )
}

#[test]
fn file_prefix_profile_syntax_is_explicit_and_build_only() {
    let tmp = tempfile::tempdir().unwrap();
    let source = tmp.path().join("source.rb");
    let output = tmp.path().join("out");
    fs::write(&source, "@").unwrap();
    let out = output.to_str().unwrap();
    for args in [
        vec!["--profile", "file-prefix"],
        vec!["--profile=file-prefix", "-o", out],
        vec![
            "--profile",
            "file-prefix",
            "--profile",
            "resource",
            "-o",
            out,
        ],
        vec!["--profile", "file-prefix", "-o", out, "-o", out],
        vec!["--profile", "file-prefix", "-o"],
        vec!["--profile", "file-prefix", "-o", ""],
        vec![
            "--profile",
            "file-prefix",
            "-o",
            out,
            "--input",
            "input.txt",
        ],
        vec!["--profile", "file-prefix", "-o", out, "--json"],
    ] {
        let result = run(tmp.path(), "build", &source, &args);
        assert_eq!(result.status.code(), Some(2), "{args:?}: {}", text(&result));
        rejected(&result);
        assert!(!output.exists());
        assert!(!source.with_extension("").exists());
    }
    for command in [
        "verify",
        "verify-resource",
        "verify-sequence",
        "verify-sequence-module",
        "build-linear",
        "build-object",
        "run",
        "validate",
        "build-stream-report",
    ] {
        let result = run(tmp.path(), command, &source, &["--profile", "file-prefix"]);
        assert_eq!(
            result.status.code(),
            Some(2),
            "{command}: {}",
            text(&result)
        );
        rejected(&result);
        assert!(
            String::from_utf8_lossy(&result.stderr)
                .contains("--profile is supported only by build")
        );
    }
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
#[test]
fn file_prefix_profile_unsupported_host_does_not_read_or_build_source() {
    let tmp = tempfile::tempdir().unwrap();
    let source = tmp.path().join("missing.rb");
    let output = tmp.path().join("out");
    let result = profile(tmp.path(), &source, &output);
    rejected(&result);
    assert!(String::from_utf8_lossy(&result.stderr).contains("requires Linux x86-64"));
    assert!(!output.exists());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn file_prefix_profile_rejects_source_path_shape_and_wrong_build_routes() {
    let tmp = tempfile::tempdir().unwrap();
    let source = tmp.path().join("source.rb");
    let output = tmp.path().join("out");
    let wrong_path = SOURCE.replace(
        "vec_try_push(&mut path, 105)",
        "vec_try_push(&mut path, 106)",
    );
    assert_ne!(wrong_path, SOURCE);
    let wrong_args = SOURCE.replace(
        "analyze(prefix.lo, prefix.hi, prefix.used)",
        "analyze(prefix.hi, prefix.lo, prefix.used)",
    );
    assert_ne!(wrong_args, SOURCE);
    let wrong_effect = SOURCE.replace("effects [Alloc, Io]", "effects [Alloc]");
    assert_ne!(wrong_effect, SOURCE);
    let wrong_transport = SOURCE.replace("128 + code", "127 + code");
    assert_ne!(wrong_transport, SOURCE);
    for input in [
        wrong_path,
        wrong_args,
        wrong_effect,
        wrong_transport,
        format!("mod not_a_real_module;\n{SOURCE}"),
        format!("use crate::other::value;\n{SOURCE}"),
        SOURCE.replace("struct FilePrefix", "pub struct FilePrefix"),
        "#[verified] #[total] fn main()->u8 ensures{result==42}{return 42;}".to_owned(),
    ] {
        fs::write(&source, input).unwrap();
        let result = profile(tmp.path(), &source, &output);
        rejected(&result);
        assert!(
            String::from_utf8_lossy(&result.stderr).contains("file-prefix"),
            "{}",
            text(&result)
        );
        assert!(!output.exists());
    }
    // The standalone loader rejects module declarations before looking for
    // any other source file; the diagnostic is profile shape, not file open.
    fs::write(&source, format!("mod not_a_real_module;\n{SOURCE}")).unwrap();
    let result = profile(tmp.path(), &source, &output);
    assert!(
        String::from_utf8_lossy(&result.stderr).contains("requires standalone source"),
        "{}",
        text(&result)
    );
    fs::write(&source, SOURCE).unwrap();
    for args in [
        vec!["-o", output.to_str().unwrap()],
        vec!["--profile", "resource", "-o", output.to_str().unwrap()],
        vec![
            "--profile",
            "typed-sequence",
            "-o",
            output.to_str().unwrap(),
        ],
    ] {
        let result = run(tmp.path(), "build", &source, &args);
        rejected(&result);
        assert!(!output.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn file_prefix_profile_refuted_or_narrow_helper_cannot_emit() {
    let tmp = tempfile::tempdir().unwrap();
    let source = tmp.path().join("source.rb");
    let output = tmp.path().join("out");
    for rejected_source in [
        SOURCE.replace("ensures { result <= 3 }", "ensures { result == 0 }"),
        SOURCE.replace("requires { used <= 16 }", "requires { used <= 1 }"),
        SOURCE.replace("requires { used <= 16 }", "requires { lo == 0 }"),
    ] {
        assert_ne!(rejected_source, SOURCE);
        fs::write(&source, rejected_source).unwrap();
        let result = profile(tmp.path(), &source, &output);
        rejected(&result);
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(
            error.contains("ordinary proof did not complete") && error.contains("Refuted"),
            "{}",
            text(&result)
        );
        assert!(!output.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn file_prefix_profile_existing_and_broken_link_are_preserved_before_source_read() {
    let tmp = tempfile::tempdir().unwrap();
    let source = tmp.path().join("missing.rb");
    let output = tmp.path().join("out");
    fs::write(&output, b"preserve").unwrap();
    let result = profile(tmp.path(), &source, &output);
    rejected(&result);
    assert!(String::from_utf8_lossy(&result.stderr).contains("output already exists"));
    assert_eq!(fs::read(&output).unwrap(), b"preserve");
    let broken = tmp.path().join("broken");
    std::os::unix::fs::symlink(tmp.path().join("absent"), &broken).unwrap();
    let result = profile(tmp.path(), &source, &broken);
    rejected(&result);
    assert!(String::from_utf8_lossy(&result.stderr).contains("output already exists"));
    assert!(
        fs::symlink_metadata(&broken)
            .unwrap()
            .file_type()
            .is_symlink()
    );
    assert!(!tmp.path().join("absent").exists());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn file_prefix_profile_proved_but_reference_budget_exhaustion_emits_no_elf() {
    // A genuinely proved total helper can still exceed the finite reference
    // observation budget. The checked build must fail before any generated
    // child, not fall back to ordinary codegen or guess a process result.
    let (driver, rest) = SOURCE
        .split_once("#[verified] #[total]\nfn analyze")
        .unwrap();
    let (_, main) = rest.split_once("\n#[verified]\nfn main()").unwrap();
    let helper = r#"#[verified] #[total]
fn analyze(lo:u64,hi:u64,used:u64)->u8
    requires { used <= 16 }
    ensures { result == 1 }
{
    let mut i:u64=0;
    while i<100001 invariant { i<=100001 } decreases {100001-i} {i=i+1;}
    return 1;
}
"#;
    let actual = format!("{driver}{helper}\n#[verified]\nfn main(){main}");
    let parsed = rable_syntax::parse(&actual).unwrap();
    let checked =
        rable_mir::file_prefix_composite::check_file_prefix_composite_source(&parsed).unwrap();
    let proof = rable_logic::file_prefix_composite::verify_file_prefix_composite(&checked).unwrap();
    assert!(matches!(
        proof.continuation().interpret_words(0, 0, 0),
        Err(rable_logic::pure_prefix_continuation::PurePrefixReferenceError::StepLimit)
    ));
    let tmp = tempfile::tempdir().unwrap();
    let source = tmp.path().join("source.rb");
    let output = tmp.path().join("out");
    fs::write(&source, actual).unwrap();
    let result = profile(tmp.path(), &source, &output);
    rejected(&result);
    let error = String::from_utf8_lossy(&result.stderr);
    assert!(
        error.contains("file prefix continuation failed: StepLimit"),
        "{}",
        text(&result)
    );
    assert!(!output.exists());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn run_scratch(elf: &Path, content: Option<&[u8]>) -> u8 {
    use std::{
        io::Seek,
        time::{Duration, Instant},
    };
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("input.txt");
    if let Some(bytes) = content {
        fs::write(&file, bytes).unwrap();
    }
    let input = tmp.path().join("stdin");
    let output = tmp.path().join("stdout");
    let error = tmp.path().join("stderr");
    fs::write(&input, b"unused scratch input").unwrap();
    let mut stdin = fs::File::open(&input).unwrap();
    let stdout = fs::File::create(&output).unwrap();
    let stderr = fs::File::create(&error).unwrap();
    let mut child = Command::new("/usr/bin/prlimit")
        .args(["--core=0:0", "--"])
        .arg(elf)
        .env_clear()
        .env("PATH", "")
        .current_dir(tmp.path())
        .stdin(stdin.try_clone().unwrap())
        .stdout(stdout)
        .stderr(stderr)
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(5);
    let status = loop {
        let bounded = fs::metadata(&output).is_ok_and(|m| m.is_file() && m.len() == 0)
            && fs::metadata(&error).is_ok_and(|m| m.is_file() && m.len() == 0);
        match child.try_wait() {
            Ok(Some(status)) if bounded && Instant::now() < deadline => break status,
            Ok(None) if bounded && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(1))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                panic!("bounded scratch process failed or exceeded time/output");
            }
        }
    };
    assert_eq!(stdin.stream_position().unwrap(), 0);
    assert_eq!(fs::read(&input).unwrap(), b"unused scratch input");
    assert!(fs::read(&output).unwrap().is_empty());
    assert!(fs::read(&error).unwrap().is_empty());
    if let Some(bytes) = content {
        assert_eq!(fs::read(&file).unwrap(), bytes);
    } else {
        assert!(
            fs::symlink_metadata(&file).is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound)
        );
    }
    u8::try_from(status.code().expect("ordinary scratch process exit")).unwrap()
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn file_prefix_profile_builds_one_reusable_elf_and_reads_only_fixed_scratch() {
    let tmp = tempfile::tempdir().unwrap();
    let source = tmp.path().join("source.rb");
    let output = tmp.path().join("prefix-elf");
    fs::write(&source, SOURCE).unwrap();
    let compile_cwd_input = tmp.path().join("input.txt");
    fs::write(&compile_cwd_input, b"this is not a build fixture").unwrap();
    let result = profile(tmp.path(), &source, &output);
    assert!(result.status.success(), "{}", text(&result));
    assert!(result.stderr.is_empty(), "{}", text(&result));
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(
        stdout.contains("file-prefix profile")
            && stdout.contains("capacity 16 bytes")
            && stdout.contains("7 negative checks")
            && stdout.contains("6 controlled ordinary native exits [131, 0, 1, 2, 3, 132]"),
        "{}",
        stdout
    );
    assert_eq!(
        fs::read(&compile_cwd_input).unwrap(),
        b"this is not a build fixture"
    );
    let original = fs::read(&output).unwrap();
    assert_eq!(&original[..4], b"\x7fELF");
    assert_eq!(original[4], 2);
    for (bytes, expected) in [
        (None, 131),
        (Some(&b""[..]), 0),
        (Some(&b"7"[..]), 3),
        (Some(&b"0123456789abcdefg"[..]), 132),
    ] {
        assert_eq!(run_scratch(&output, bytes), expected);
        assert_eq!(fs::read(&output).unwrap(), original);
    }
    let again = profile(tmp.path(), &source, &output);
    rejected(&again);
    assert_eq!(fs::read(&output).unwrap(), original);
}
