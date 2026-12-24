use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

const SAMPLE: &str = include_str!("../../rable-mir/tests/fixtures/owned_sequence_sample.rb");
const PROFILE: &str = "\"profile\":\"closed-initialized-sequence-proof-only\"";

fn command(action: &str, path: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .arg(action)
        .arg(path)
        .args(args)
        .output()
        .unwrap()
}

fn json(path: &Path, source: &str, status: &str, verified: bool) -> String {
    fs::write(path, source).unwrap();
    let output = command("verify-sequence", path, &["--json"]);
    assert_eq!(
        output.status.code(),
        Some(if verified { 0 } else { 1 }),
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(report.contains(PROFILE), "{report}");
    assert!(
        report.contains(&format!("\"status\":\"{status}\"")),
        "{report}"
    );
    assert!(
        report.contains(&format!(
            "\"admitted\":false,\"proof_verified\":{verified},\"execution_supported\":false"
        )),
        "{report}"
    );
    assert!(output.stderr.is_empty());
    report
}

#[test]
fn explicit_proof_only_profile_checks_exact_concrete_generic_record() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("record.rb");
    let report = json(&path, SAMPLE, "verified", true);
    assert!(
        report.contains("\"normal_paths\":2,\"observed_return_count\":2"),
        "{report}"
    );
    assert!(
        report.contains("\"peak_owners\":1,\"peak_cells\":64"),
        "{report}"
    );
    assert!(report.contains("\"status\":\"proved\""), "{report}");
    let human = command("verify-sequence", &path, &[]);
    assert_eq!(human.status.code(), Some(0));
    let human = String::from_utf8(human.stdout).unwrap();
    assert!(human.contains("2 complete modeled normal paths"), "{human}");
    assert!(human.contains("No executable emitted."), "{human}");
    let executable = dir.path().join("record");
    let built = Command::new(env!("CARGO_BIN_EXE_rable"))
        .arg("build")
        .arg(&path)
        .arg("-o")
        .arg(&executable)
        .output()
        .unwrap();
    assert!(!built.status.success() && !executable.exists());
    assert!(!command("run", &path, &[]).status.success());
    assert!(!command("validate", &path, &[]).status.success());
}

#[test]
fn false_modeled_return_and_invalid_index_are_distinct_from_unknown() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("counterexample.rb");
    // Omit exactly the denial result without changing the body.
    let omitted = SAMPLE.replace(" ||\n    result == new Sample<u16>{tick:0,reading:0}", "");
    assert_ne!(omitted, SAMPLE);
    let report = json(&path, &omitted, "refuted", false);
    assert!(report.contains("UnexpectedReturn"), "{report}");
    assert!(report.contains("normal_paths\":null"), "{report}");
    let bad_index = SAMPLE.replace("vec_at(&w,0)", "vec_at(&w,1)");
    let report = json(&path, &bad_index, "refuted", false);
    assert!(report.contains("OutOfBounds"), "{report}");
    let unsupported = SAMPLE.replace("vec_try_reserve(&mut v,1)", "vec_try_reserve(&mut v,33)");
    let report = json(&path, &unsupported, "unknown", false);
    assert!(report.contains("OutsideProfile"), "{report}");
}

#[test]
fn resource_exhaustion_and_unsupported_source_never_verify() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("limit.rb");
    let mut budget = String::from(
        "#[verified] fn main()->bool effects [Alloc] ensures {result==true} {let mut v:Vec<u8>=vec_empty::<u8>();",
    );
    for n in 1..=16 {
        budget.push_str(&format!("let ok{n}:bool=vec_try_reserve(&mut v,{n});"));
    }
    budget.push_str("vec_drop(v);return true;}");
    let report = json(&path, &budget, "unknown", false);
    assert!(report.contains("ResourceLimit"), "{report}");
    let report = json(&path, &SAMPLE.replace("vec_drop(w);", ""), "error", false);
    assert!(report.contains("\"diagnostics\":[{"), "{report}");
    assert!(report.contains("OutstandingOwner"), "{report}");
    assert!(report.contains("\"findings\":[]"), "{report}");
    let report = json(&path, "fn main()->u8 {return 1;}", "error", false);
    assert!(report.contains("\"diagnostics\":[{"), "{report}");
    // There is no implicit proof-only fallback for a valid pure function,
    // and no generic profile admission hidden inside its ordinary route.
    fs::write(&path, SAMPLE).unwrap();
    let ordinary = command("verify", &path, &["--json"]);
    assert!(!ordinary.status.success());
    assert!(
        !String::from_utf8(ordinary.stdout)
            .unwrap()
            .contains(PROFILE)
    );
}

#[test]
fn json_frontend_failure_and_usage_are_fail_closed() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("syntax.rb");
    let report = json(&path, "fn", "error", false);
    assert!(report.contains("\"diagnostics\":[{"), "{report}");
    assert!(report.contains("\"location\":{"), "{report}");
    let missing = command(
        "verify-sequence",
        &dir.path().join("absent.rb"),
        &["--json"],
    );
    assert_eq!(missing.status.code(), Some(1));
    let report = String::from_utf8(missing.stdout).unwrap();
    assert!(
        report.contains(PROFILE) && report.contains("\"proof_verified\":false"),
        "{report}"
    );
    let duplicate = command("verify-sequence", &path, &["--json", "--json"]);
    assert_eq!(duplicate.status.code(), Some(2));
    assert!(duplicate.stdout.is_empty());
    let help = Command::new(env!("CARGO_BIN_EXE_rable"))
        .arg("--help")
        .output()
        .unwrap();
    assert_eq!(help.status.code(), Some(0));
    assert!(
        String::from_utf8(help.stdout)
            .unwrap()
            .contains("verify-sequence FILE.rb [--json]")
    );
}
