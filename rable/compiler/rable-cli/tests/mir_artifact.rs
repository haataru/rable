use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn rable() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rable"))
}
fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(name)
}
fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}
fn emit(source: &Path, artifact: &Path) -> Output {
    rable()
        .arg("emit-mir")
        .arg(source)
        .arg("-o")
        .arg(artifact)
        .output()
        .unwrap()
}
fn check(source: &Path, artifact: &Path) -> Output {
    rable()
        .arg("check-mir")
        .arg(source)
        .arg(artifact)
        .arg("--json")
        .output()
        .unwrap()
}
fn expect_status(o: &Output, success: bool, status: &str) -> String {
    let report = text(o);
    assert_eq!(
        o.status.code(),
        Some(if success { 0 } else { 1 }),
        "{report}"
    );
    assert!(o.stderr.is_empty(), "{report}");
    assert!(
        report.contains(&format!("\"status\":\"{status}\"")),
        "{report}"
    );
    assert!(
        report.contains("\"proof_checked\":false,\"admitted\":false"),
        "{report}"
    );
    report
}
fn write(base: &Path, name: &str, text: &str) -> PathBuf {
    let path = base.join(name);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(&path, text).unwrap();
    path
}
fn copy_tree(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let kind = entry.file_type().unwrap();
        let destination = to.join(entry.file_name());
        if kind.is_dir() {
            copy_tree(&entry.path(), &destination);
        } else {
            assert!(kind.is_file());
            fs::copy(entry.path(), destination).unwrap();
        }
    }
}

#[test]
fn actual_module_project_emits_identical_bytes_across_output_and_root_paths() {
    let dir = tempfile::tempdir().unwrap();
    let real_source = fixture("modules/demo/main.rb");
    let a = dir.path().join("a.rmir");
    let b = dir.path().join("b.rmir");
    let first = emit(&real_source, &a);
    let second = emit(&real_source, &b);
    assert!(first.status.success(), "{}", text(&first));
    assert!(second.status.success(), "{}", text(&second));
    assert!(text(&first).contains("not verified"));
    let bytes = fs::read(&a).unwrap();
    assert_eq!(bytes, fs::read(&b).unwrap());
    assert_eq!(&bytes[..8], b"RABLEMIR");
    assert_eq!(&bytes[8..10], &[3, 0]);

    let relocated = dir.path().join("relocated");
    copy_tree(real_source.parent().unwrap(), &relocated);
    let relocated_root = relocated.join("main.rb");
    let c = dir.path().join("c.rmir");
    let copied = emit(&relocated_root, &c);
    assert!(copied.status.success(), "{}", text(&copied));
    assert_eq!(bytes, fs::read(&c).unwrap());

    let report = expect_status(&check(&relocated_root, &a), true, "match");
    assert!(
        report.contains(&format!(
            "\"source_bytes\":{},\"artifact_bytes\":{}",
            bytes.len(),
            bytes.len()
        )),
        "{report}"
    );
    let human = rable()
        .arg("check-mir")
        .arg(&real_source)
        .arg(&b)
        .output()
        .unwrap();
    assert!(human.status.success(), "{}", text(&human));
    assert!(text(&human).contains("not verified"));

    // Existing output bytes and checked inputs are never overwritten.
    let repeat = emit(&real_source, &a);
    assert_eq!(repeat.status.code(), Some(1), "{}", text(&repeat));
    assert_eq!(bytes, fs::read(&a).unwrap());
}

#[test]
fn changed_contract_and_dead_nested_field_are_detected_exactly() {
    let dir = tempfile::tempdir().unwrap();
    let source = write(
        dir.path(),
        "main.rb",
        "mod child; use crate::child::value; #[verified] fn main() -> i64 { return value(); }",
    );
    let original = "#[verified] #[total] pub fn value()->i64 ensures {result==42} {return 42;} struct Pair {live:i64,dead:i64} #[verified] #[total] fn unused()->Pair {return new Pair {live:1,dead:7};}";
    let child = write(dir.path(), "child.rb", original);
    let artifact = dir.path().join("before.rmir");
    let first = emit(&source, &artifact);
    assert!(first.status.success(), "{}", text(&first));
    let bytes = fs::read(&artifact).unwrap();
    expect_status(&check(&source, &artifact), true, "match");

    fs::write(&child, original.replace("result==42", "result==43")).unwrap();
    let mismatch = expect_status(&check(&source, &artifact), false, "different");
    assert!(mismatch.contains("\"stage\":\"compare\""));
    assert!(!mismatch.contains("\"first_difference\":null"));
    assert_eq!(bytes, fs::read(&artifact).unwrap());

    fs::write(&child, original.replace("dead:7", "dead:8")).unwrap();
    let mismatch = expect_status(&check(&source, &artifact), false, "different");
    assert!(!mismatch.contains("\"first_difference\":null"));
    let after = dir.path().join("after.rmir");
    let second = emit(&source, &after);
    assert!(second.status.success(), "{}", text(&second));
    assert_ne!(bytes, fs::read(&after).unwrap());
    expect_status(&check(&source, &after), true, "match");
}

#[test]
fn malformed_truncated_unknown_version_and_noncanonical_artifacts_fail() {
    let dir = tempfile::tempdir().unwrap();
    let source = fixture("answer.rb");
    let path = dir.path().join("original.rmir");
    let first = emit(&source, &path);
    assert!(first.status.success(), "{}", text(&first));
    let original = fs::read(path).unwrap();

    let mut bad_magic = original.clone();
    bad_magic[0] ^= 0xff;
    let mut wrong_version = original.clone();
    wrong_version[8..10].copy_from_slice(&u16::MAX.to_le_bytes());
    let mut huge_collection = original.clone();
    huge_collection[10..18].copy_from_slice(&u64::MAX.to_le_bytes());
    let mut trailing = original.clone();
    trailing.push(0);

    for (name, bytes) in [
        ("magic", bad_magic),
        ("version", wrong_version),
        ("count", huge_collection),
        ("trailing", trailing),
        ("header", original[..9].to_vec()),
        ("truncated", original[..original.len() - 1].to_vec()),
    ] {
        let artifact = dir.path().join(format!("{name}.rmir"));
        fs::write(&artifact, bytes).unwrap();
        let report = expect_status(&check(&source, &artifact), false, "error");
        assert!(report.contains("\"stage\":\"decode\""), "{name}: {report}");
    }
}

#[test]
fn resource_bound_and_source_errors_are_structured() {
    let dir = tempfile::tempdir().unwrap();
    let source = fixture("answer.rb");
    let oversized = dir.path().join("huge.rmir");
    let file = fs::File::create(&oversized).unwrap();
    file.set_len(16 * 1024 * 1024 + 1).unwrap();
    let report = expect_status(&check(&source, &oversized), false, "error");
    assert!(report.contains("\"stage\":\"artifact\""), "{report}");
    assert!(report.contains("16777216-byte"), "{report}");

    let directory = dir.path().join("folder.rmir");
    fs::create_dir(&directory).unwrap();
    let report = expect_status(&check(&source, &directory), false, "error");
    assert!(report.contains("not a regular file"), "{report}");

    let artifact = dir.path().join("valid.rmir");
    let built = emit(&source, &artifact);
    assert!(built.status.success(), "{}", text(&built));
    let invalid = write(dir.path(), "syntax.rb", "fn invalid() -> i64 { @ }");
    let report = expect_status(&check(&invalid, &artifact), false, "error");
    assert!(report.contains("\"stage\":\"source\""), "{report}");
    assert!(report.contains("syntax.rb"), "{report}");

    let forbidden = dir.path().join("forbidden.rmir");
    let denied = emit(&invalid, &forbidden);
    assert_eq!(denied.status.code(), Some(1), "{}", text(&denied));
    assert!(!forbidden.exists());
}

#[test]
fn identity_does_not_claim_proof_or_provide_a_native_build_path() {
    let dir = tempfile::tempdir().unwrap();
    let source = fixture("negative/off_by_one.rb");
    let artifact = dir.path().join("refuted.rmir");
    let emitted = emit(&source, &artifact);
    // Source typechecks but has a false postcondition; emitting typed MIR
    // and matching it are intentionally distinct from proof admission.
    assert!(emitted.status.success(), "{}", text(&emitted));
    expect_status(&check(&source, &artifact), true, "match");

    let verify = rable()
        .arg("verify")
        .arg(&source)
        .arg("--json")
        .output()
        .unwrap();
    assert_eq!(verify.status.code(), Some(1), "{}", text(&verify));
    assert!(text(&verify).contains("\"status\":\"refuted\",\"admitted\":false"));

    let executable = dir.path().join("denied");
    for input in [&source, &artifact] {
        let built = rable()
            .arg("build")
            .arg(input)
            .arg("-o")
            .arg(&executable)
            .output()
            .unwrap();
        assert_eq!(built.status.code(), Some(1), "{}", text(&built));
        assert!(!executable.exists());
    }
}

#[test]
fn mir_commands_require_explicit_artifact_paths_and_exact_flags() {
    let source = fixture("answer.rb");
    let dir = tempfile::tempdir().unwrap();
    let target = dir.path().join("never.rmir");
    for args in [
        vec!["emit-mir", source.to_str().unwrap()],
        vec!["emit-mir", source.to_str().unwrap(), "-o", "not-rmir.txt"],
        vec![
            "emit-mir",
            source.to_str().unwrap(),
            "-o",
            target.to_str().unwrap(),
            "extra",
        ],
        vec!["check-mir", source.to_str().unwrap()],
        vec!["check-mir", source.to_str().unwrap(), "not-rmir.txt"],
        vec![
            "check-mir",
            source.to_str().unwrap(),
            target.to_str().unwrap(),
            "--json",
            "--json",
        ],
    ] {
        let o = rable().args(args).output().unwrap();
        assert_eq!(o.status.code(), Some(2), "{}", text(&o));
        assert!(!target.exists());
    }
}
