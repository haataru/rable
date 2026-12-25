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

#[test]
fn immediate_option_payload_is_exact_old_t_not_replacement_or_default() {
    // The replace Some payload and the following pop Some payload are
    // different whole values of the same concrete nominal specialization.
    // A denied reserve returns the explicitly declared fallback.
    let old = r#"
struct Sample<T> { tick:u64, reading:T }
#[verified]
fn main() -> Sample<u16> effects [Alloc]
ensures {
    result == new Sample<u16>{tick:9,reading:7} ||
    result == new Sample<u16>{tick:0,reading:0}
}
{
    let mut v:Vec<Sample<u16>> = vec_empty::<Sample<u16>>();
    let ready:bool = vec_try_reserve(&mut v,1);
    if ready {} else {vec_drop(v);return new Sample<u16>{tick:0,reading:0};}
    let pushed:bool = vec_try_push(&mut v,new Sample<u16>{tick:9,reading:7});
    match vec_try_replace(&mut v,0,new Sample<u16>{tick:10,reading:8}) {
        Option::<Sample<u16>>::Some(previous) => {
            match vec_try_pop(&mut v) {
                Option::<Sample<u16>>::Some(removed) => {vec_drop(v);return previous;},
                Option::<Sample<u16>>::None => {vec_drop(v);return new Sample<u16>{tick:0,reading:0};},
            }
        },
        Option::<Sample<u16>>::None => {vec_drop(v);return new Sample<u16>{tick:0,reading:0};},
    }
}
"#;
    let new = old.replace("return previous;", "return removed;");
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("conditional.rb");
    let report = json(&path, old, "verified", true);
    assert!(
        report.contains("\"normal_paths\":2,\"observed_return_count\":2"),
        "{report}"
    );
    // Only alter the first ensures literal; the body's actual old value
    // stays the same. The two profiles must not conflate old and new.
    let wrong = old.replacen(
        "result == new Sample<u16>{tick:9,reading:7}",
        "result == new Sample<u16>{tick:10,reading:8}",
        1,
    );
    let report = json(&path, &wrong, "refuted", false);
    assert!(
        report.contains("UnexpectedReturn") && report.contains("fields: [U64(9), U16(7)]"),
        "{report}"
    );
    let report = json(&path, &new, "refuted", false);
    assert!(
        report.contains("UnexpectedReturn") && report.contains("fields: [U64(10), U16(8)]"),
        "{report}"
    );
    let new_contract = new.replacen(
        "result == new Sample<u16>{tick:9,reading:7}",
        "result == new Sample<u16>{tick:10,reading:8}",
        1,
    );
    let report = json(&path, &new_contract, "verified", true);
    assert!(
        report.contains("\"normal_paths\":2,\"observed_return_count\":2"),
        "{report}"
    );
    let incorrect_pattern = old.replace(
        "Option::<Sample<u16>>::Some(previous)",
        "Option::<Sample<i16>>::Some(previous)",
    );
    let report = json(&path, &incorrect_pattern, "error", false);
    assert!(report.contains("exact owner element type"), "{report}");
}

#[test]
fn initialized_generic_record_read_can_return_a_direct_field() {
    let source = r#"
struct Sample<T,const N:u64>{reading:T,tags:[u8;N]}
#[verified] fn main()->i16 effects [Alloc]
ensures{result==-32768||result==0}
{
 let mut v:Vec<Sample<i16,const 2>>=vec_empty::<Sample<i16,const 2>>();
 let ready:bool=vec_try_reserve(&mut v,1);
 if ready {
  let added:bool=vec_try_push(&mut v,new Sample<i16,const 2>{reading:-32768,tags:[3,255]});
  let item:Sample<i16,const 2>=vec_at(&v,0);
  vec_drop(v);
  return item.reading;
 } else {vec_drop(v);return 0;}
}
"#;
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("record-field.rb");
    let report = json(&path, source, "verified", true);
    assert!(
        report.contains("\"normal_paths\":2,\"observed_return_count\":2"),
        "{report}"
    );
    let wrong = source.replace(
        "ensures{result==-32768||result==0}",
        "ensures{result==-32767||result==0}",
    );
    let report = json(&path, &wrong, "refuted", false);
    assert!(
        report.contains("UnexpectedReturn") && report.contains("I16(-32768)"),
        "{report}"
    );
    // Only direct reads of initialized copy locals are supported. A
    // projection from a temporary primitive call is not a new expression
    // or a way to bypass the initialized-prefix check.
    let temporary = source.replace(
        "vec_drop(v);\n  return item.reading;",
        "let result_value:i16=vec_at(&v,0).reading;\n  vec_drop(v);return result_value;",
    );
    let report = json(&path, &temporary, "error", false);
    assert!(report.contains("expected direct local"), "{report}");
}
