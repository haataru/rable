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
const OWNER_PROFILE: &str = "\"profile\":\"closed-owner-transfer-sequence-proof-only\"";

fn command(action: &str, path: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .arg(action)
        .arg(path)
        .args(args)
        .output()
        .unwrap()
}

fn json(path: &Path, text: &str, status: &str, verified: bool) -> String {
    json_profile(path, text, status, verified, PROFILE)
}

fn json_profile(path: &Path, text: &str, status: &str, verified: bool, profile: &str) -> String {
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
        report.contains(profile) && report.contains(SCOPE),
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
    assert!(
        report.contains("\"modeled_owner_call_events\":0,\"modeled_owner_return_events\":0"),
        "{report}"
    );
    assert!(report.contains("\"modeled_owner_return\":null"), "{report}");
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
    assert!(
        report.contains("\"modeled_owner_call_events\":null")
            && report.contains("\"modeled_owner_return\":null"),
        "{report}"
    );
    let declaration_line = wrong
        .lines()
        .position(|line| line.contains("fn save("))
        .unwrap()
        + 1;
    assert!(
        report.contains("\"source_declaration\":{\"name\":\"save\""),
        "{report}"
    );
    assert!(
        report.contains(&format!("\"line\":{declaration_line},")),
        "{report}"
    );
    assert!(report.contains("\"parameters\":[\"value\"]"), "{report}");
    assert!(
        report.contains("\"expression\":\"result==new Sample{tick:0,reading:0}\""),
        "{report}"
    );
    assert!(
        report.contains("\"call_chain\":[\"main\",\"save\"]"),
        "{report}"
    );
    assert!(
        report.contains("\"proof_detail\":\"sequence module proof in save: UnexpectedReturn"),
        "{report}"
    );
    let failed = command("verify-sequence-module", &path, &[]);
    assert_eq!(failed.status.code(), Some(1));
    let human = String::from_utf8(failed.stderr).unwrap();
    assert!(
        human.contains("return contract of save is false for this modeled call"),
        "{human}"
    );
    assert!(
        human.contains("ensures {result==new Sample{tick:0,reading:0}}"),
        "{human}"
    );
    assert!(human.contains("call path: main -> save"), "{human}");
    assert!(
        human.contains("actual arguments: value = {tick: 7, reading: -2147483648}"),
        "{human}"
    );
    assert!(
        human.contains("actual result: {tick: 7, reading: -2147483648}"),
        "{human}"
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

const OWNER_SOURCE: &str = r#"
struct Cell { number:u64, tag:[u8;2] }
#[verified] fn factory(item:Cell)->Vec<Cell> effects [Alloc]
ensures{proof_fresh_owner(result)}
ensures{(proof_cap(result)==0 && proof_prefix(result)==[]) ||
        (proof_cap(result)==2 && proof_prefix(result)==[item])}
{
 let mut v:Vec<Cell>=vec_empty::<Cell>();
 let ready:bool=vec_try_reserve(&mut v,2);
 if ready {let ok:bool=vec_try_push(&mut v,item);} else {}
 return v;
}
#[verified] fn append(input:Vec<Cell>,item:Cell)->Vec<Cell> effects [Alloc]
ensures{proof_same_owner(result,old(input))}
ensures{(proof_cap(result)==proof_cap(old(input)) && proof_prefix(result)==proof_prefix(old(input))) ||
        (proof_cap(result)==proof_cap(old(input)) && proof_prefix(result)==proof_append(proof_prefix(old(input)),item))}
{
 let mut v:Vec<Cell>=input;
 let ok:bool=vec_try_push(&mut v,item);
 return v;
}
#[verified] fn main()->Cell effects [Alloc]
ensures{result==new Cell{number:18446744073709551615,tag:[254,255]} ||
        result==new Cell{number:0,tag:[0,0]}}
{
 let anchor:Vec<u8>=vec_empty::<u8>();
 let first:Cell=new Cell{number:7,tag:[1,2]};
 let second:Cell=new Cell{number:18446744073709551615,tag:[254,255]};
 let seed:Vec<Cell>=factory(first);
 let mut result_owner:Vec<Cell>=append(seed,second);
 vec_drop(anchor);
 match vec_try_pop(&mut result_owner) {
   Option::<Cell>::Some(previous)=>{vec_drop(result_owner);return previous;},
   Option::<Cell>::None=>{vec_drop(result_owner);return new Cell{number:0,tag:[0,0]};},
 }
}
"#;

#[test]
fn actual_owner_source_returns_fresh_then_transferred_descriptor() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("owner.rb");
    let report = json_profile(&path, OWNER_SOURCE, "verified", true, OWNER_PROFILE);
    assert!(
        report.contains("\"normal_paths\":2,\"observed_return_count\":2"),
        "{report}"
    );
    assert!(
        report.contains(
            "\"declaration_count\":3,\"reachable_function_count\":3,\"unreached_function_count\":0"
        ),
        "{report}"
    );
    assert!(
        report.contains("\"modeled_owner_call_events\":4,\"modeled_owner_return_events\":4"),
        "{report}"
    );
    let human = command("verify-sequence-module", &path, &[]);
    assert_eq!(human.status.code(), Some(0));
    let human = String::from_utf8(human.stdout).unwrap();
    assert!(
        human.contains("4 modeled owner-bearing call events and 4 owner-valued return events"),
        "{human}"
    );
    assert!(
        human.contains("not proved for arbitrary inputs")
            && human.contains("No executable emitted."),
        "{human}"
    );
    assert_eq!(
        command("verify-sequence", &path, &["--json"]).status.code(),
        Some(1)
    );
}

#[test]
fn owner_source_wrong_old_prefix_has_actual_typed_snapshot_and_false_provenance_rejects() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("owner-refuted.rb");
    let wrong = OWNER_SOURCE.replace(
        " ||\n        (proof_cap(result)==proof_cap(old(input)) && proof_prefix(result)==proof_append(proof_prefix(old(input)),item))",
        "",
    );
    assert_ne!(wrong, OWNER_SOURCE);
    let report = json_profile(&path, &wrong, "refuted", false, OWNER_PROFILE);
    assert!(
        report.contains("\"function\":\"append\"") && report.contains("UnexpectedOwnerReturn"),
        "{report}"
    );
    assert!(
        report.contains("\"site\":{\"function_id\":1,\"activation\":2"),
        "{report}"
    );
    assert!(
        report.contains("\"modeled_owner_return\":{\"callers\":["),
        "{report}"
    );
    assert!(
        report.contains("\"mode\":\"take\",\"owner\":{\"identity\":1"),
        "{report}"
    );
    assert!(
        report.contains("\"capacity\":2,\"initialized_length\":1"),
        "{report}"
    );
    assert!(
        report.contains("\"actual\":{\"mode\":\"owner\",\"owner\":{\"identity\":1"),
        "{report}"
    );
    assert!(
        report.contains("\"capacity\":2,\"initialized_length\":2"),
        "{report}"
    );
    assert!(
        report.contains("\"kind\":\"u64\",\"value\":\"18446744073709551615\""),
        "{report}"
    );
    assert!(
        report.contains("\"source_declaration\":{\"name\":\"append\""),
        "{report}"
    );
    assert!(
        report.contains("\"parameters\":[\"input\",\"item\"]"),
        "{report}"
    );
    assert!(
        report.contains("\"call_chain\":[\"main\",\"append\"]"),
        "{report}"
    );
    assert!(
        report.contains("\"expression\":\"proof_same_owner(result,old(input))\""),
        "{report}"
    );
    let failed = command("verify-sequence-module", &path, &[]);
    assert_eq!(failed.status.code(), Some(1));
    let human = String::from_utf8(failed.stderr).unwrap();
    assert!(
        human.contains("return contract of append is false"),
        "{human}"
    );
    assert!(human.contains("input = logical owner #1 (capacity 2, length 1, initialized prefix [{number: 7, tag: [1, 2]}])"), "{human}");
    assert!(human.contains("actual result: logical owner #1 (capacity 2, length 2, initialized prefix [{number: 7, tag: [1, 2]}, {number: 18446744073709551615, tag: [254, 255]}])"), "{human}");
    // Returning an input owner while declaring it fresh violates the
    // static origin relation. Lowering rejects regardless of runtime data.
    let provenance = OWNER_SOURCE.replace(
        "ensures{proof_same_owner(result,old(input))}",
        "ensures{proof_fresh_owner(result)}",
    );
    let report = json(&path, &provenance, "error", false);
    assert!(
        report.contains("\"diagnostics\":[{") && report.contains("\"findings\":[]"),
        "{report}"
    );
}

#[test]
fn projected_some_field_captured_by_helper_and_false_contract_located() {
    let source = r#"
struct Sample<T,const N:u64>{reading:T,tags:[u8;N]}
#[verified] fn echo(v:i16)->i16 effects [] ensures{result==v}
{ return v; }
#[verified] fn main()->i16 effects [Alloc]
ensures{result==-32768||result==0}
{
 let mut v:Vec<Sample<i16,const 2>>=vec_empty::<Sample<i16,const 2>>();
 let ready:bool=vec_try_reserve(&mut v,1);
 if ready {
  let added:bool=vec_try_push(&mut v,new Sample<i16,const 2>{reading:-32768,tags:[3,255]});
  match vec_try_pop(&mut v) {
   Option::<Sample<i16,const 2>>::Some(previous)=>{
    let observed:i16=echo(previous.reading);
    vec_drop(v);return observed;
   },
   Option::<Sample<i16,const 2>>::None=>{vec_drop(v);return 0;},
  }
 } else {vec_drop(v);return 0;}
}
"#;
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("project-helper.rb");
    let report = json(&path, source, "verified", true);
    assert!(
        report.contains("\"normal_paths\":2,\"observed_return_count\":2"),
        "{report}"
    );
    assert!(
        report.contains(
            "\"declaration_count\":2,\"reachable_function_count\":2,\"unreached_function_count\":0"
        ),
        "{report}"
    );
    // The projected value passed to echo is the exact initialized
    // element field, not a fabricated zero or the record's other field.
    let wrong = source.replace("ensures{result==v}", "ensures{result==-32767}");
    let report = json(&path, &wrong, "refuted", false);
    assert!(
        report.contains("\"function\":\"echo\"")
            && report.contains("UnexpectedReturn")
            && report.contains("I16(-32768)"),
        "{report}"
    );
    assert!(
        report.contains("\"source_declaration\":{\"name\":\"echo\"")
            && report.contains("\"expression\":\"result==-32767\""),
        "{report}"
    );
    assert!(
        report.contains("\"call_chain\":[\"main\",\"echo\"]"),
        "{report}"
    );
    let failed = command("verify-sequence-module", &path, &[]);
    assert_eq!(failed.status.code(), Some(1));
    let human = String::from_utf8(failed.stderr).unwrap();
    assert!(
        human.contains("return contract of echo is false"),
        "{human}"
    );
    assert!(
        human.contains("actual arguments: v = -32768") && human.contains("actual result: -32768"),
        "{human}"
    );
    // Some payload remains lexical and cannot be projected in None.
    let misplaced = source.replace(
        "::None=>{vec_drop(v);return 0;}",
        "::None=>{vec_drop(v);return previous.reading;}",
    );
    let report = json(&path, &misplaced, "error", false);
    assert!(report.contains("unknown owned sequence local"), "{report}");
}
