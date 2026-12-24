use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

const SOURCE: &str = r#"
struct Sample { tick:u64, reading:i32 }
#[verified] fn echo(v:Sample)->Sample effects [] ensures{result==v}
{ return v; }

#[verified] fn save(value:Sample)->Sample effects [Alloc]
ensures{result==value}
{
 let mut v:Vec<Sample>=vec_empty::<Sample>();
 let ready:bool=vec_try_reserve(&mut v,1);
 if ready {
  let added:bool=vec_try_push(&mut v,value);
  match vec_try_pop(&mut v) {
   Option::<Sample>::Some(previous)=>{
    let actual:Sample=echo(previous);
    vec_drop(v);
    return actual;
   },
   Option::<Sample>::None=>{vec_drop(v);return value;},
  }
 } else {vec_drop(v);return value;}
}

// Well-typed but false relation. Closed main never invokes this helper.
#[verified] fn unused()->Sample effects []
ensures{result==new Sample{tick:0,reading:0}}
{ return new Sample{tick:1,reading:1}; }

#[verified] fn main()->Sample effects [Alloc]
ensures{result==new Sample{tick:7,reading:-2147483648}}
{
 let anchor:Vec<u8>=vec_empty::<u8>();
 let input:Sample=new Sample{tick:7,reading:-2147483648};
 let mut answer:Sample=save(input);
 answer=save(answer);
 vec_drop(anchor);
 return answer;
}
"#;

const PROFILE: &str = "\"profile\":\"closed-copy-call-sequence-proof-only\"";
const SCOPE: &str = "\"proof_scope\":\"closed-main-reachable-calls\"";

fn command(action: &str, path: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .arg(action)
        .arg(path)
        .args(args)
        .output()
        .unwrap()
}

fn json(path: &Path, text: &str, status: &str, verified: bool) -> String {
    fs::write(path, text).unwrap();
    let output = command("verify-sequence-module", path, &["--json"]);
    assert_eq!(
        output.status.code(),
        Some(if verified { 0 } else { 1 }),
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(
        report.contains(PROFILE) && report.contains(SCOPE),
        "{report}"
    );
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
fn explicit_closed_main_proof_reports_only_reached_helpers() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("calls.rb");
    let report = json(&path, SOURCE, "verified", true);
    assert!(
        report.contains("\"normal_paths\":4,\"observed_return_count\":1"),
        "{report}"
    );
    assert!(
        report.contains(
            "\"declaration_count\":4,\"reachable_function_count\":3,\"unreached_function_count\":1"
        ),
        "{report}"
    );
    assert!(
        report.contains("\"unreached_functions\":[\"unused\"]"),
        "{report}"
    );
    assert!(
        report.contains("\"peak_owners\":2") && report.contains("\"call_depth\":3"),
        "{report}"
    );
    let human = command("verify-sequence-module", &path, &[]);
    assert_eq!(human.status.code(), Some(0));
    let human = String::from_utf8(human.stdout).unwrap();
    assert!(
        human.contains("3/4 declarations reached") && human.contains("Static checks only: unused"),
        "{human}"
    );
    assert!(
        human.contains("not proved for arbitrary inputs")
            && human.contains("No executable emitted."),
        "{human}"
    );
    // The old single-frame route is unchanged, and never selects this
    // opt-in module proof merely because direct calls are present.
    let old = command("verify-sequence", &path, &["--json"]);
    assert_eq!(old.status.code(), Some(1));
    assert!(!String::from_utf8(old.stdout).unwrap().contains(PROFILE));
}

#[test]
fn actual_false_helper_contract_refuted_even_when_main_value_matches() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("refuted.rb");
    let wrong = SOURCE.replacen(
        "ensures{result==value}",
        "ensures{result==new Sample{tick:0,reading:0}}",
        1,
    );
    let report = json(&path, &wrong, "refuted", false);
    assert!(report.contains("\"function\":\"save\""), "{report}");
    assert!(report.contains("UnexpectedReturn"), "{report}");
    assert!(
        report.contains("fields: [U64(7), I32(-2147483648)]"),
        "{report}"
    );
    assert!(
        report.contains("\"site\":{\"function_id\":1,\"activation\":1"),
        "{report}"
    );
    assert!(
        report.contains("\"normal_paths\":null") && report.contains("\"unreached_functions\":null"),
        "{report}"
    );
    // Unreached functions are nevertheless subject to static checks.
    let malformed = SOURCE.replace(
        "ensures{result==new Sample{tick:0,reading:0}}",
        "ensures{result==new Sample{tick:0}}",
    );
    let report = json(&path, &malformed, "error", false);
    assert!(
        report.contains("\"diagnostics\":[{") && report.contains("\"findings\":[]"),
        "{report}"
    );
}

#[test]
fn outside_profile_and_global_work_exhaustion_are_unknown() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("unknown.rb");
    let too_large = SOURCE.replace("vec_try_reserve(&mut v,1)", "vec_try_reserve(&mut v,33)");
    let report = json(&path, &too_large, "unknown", false);
    assert!(report.contains("OutsideProfile"), "{report}");
    let mut budget = String::from(
        r#"
#[verified] fn helper() effects [Alloc] ensures{true}
{
 let mut v:Vec<u8>=vec_empty::<u8>();
 let ok:bool=vec_try_reserve(&mut v,1);
 vec_drop(v);
 return;
}
#[verified] fn main() effects [Alloc] ensures{true} {
"#,
    );
    for _ in 0..16 {
        budget.push_str("helper();");
    }
    budget.push_str("return;}");
    let report = json(&path, &budget, "unknown", false);
    assert!(report.contains("ResourceLimit"), "{report}");
}

#[test]
fn explicit_command_reports_frontend_diagnostics_and_usage() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("syntax.rb");
    let report = json(&path, "fn", "error", false);
    assert!(
        report.contains("\"diagnostics\":[{") && report.contains("\"location\":{"),
        "{report}"
    );
    let bad_args = command("verify-sequence-module", &path, &["--json", "--json"]);
    assert_eq!(bad_args.status.code(), Some(2));
    let help = Command::new(env!("CARGO_BIN_EXE_rable"))
        .arg("--help")
        .output()
        .unwrap();
    assert!(
        String::from_utf8(help.stdout)
            .unwrap()
            .contains("verify-sequence-module FILE.rb [--json]")
    );
}
