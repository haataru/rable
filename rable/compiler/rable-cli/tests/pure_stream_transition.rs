use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

const SOURCE: &str = r#"
struct State {count:u8, signed:i64, full:u64, flag:bool}
struct Report {lo:u64,hi:u64,used:u64}
struct Step {next:State,report:Report,status:u8,stop:bool}
#[verified] #[total]
fn stream_init()->State ensures{true} {
    return new State{count:0,signed:-9223372036854775808,full:18446744073709551615,flag:true};
}
#[verified] #[total]
fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step
    requires{s.count<=10}
    requires{used<=16 && kind<=4}
    ensures{true}
{
    let mut count:u8=s.count;
    if count<10 {count=count+1;}
    let next=new State{count,signed:s.signed,full:s.full,flag:s.flag};
    return new Step{next,report:new Report{lo,hi,used},status:255,stop:false};
}
"#;

fn run(action: &str, source: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .arg(action)
        .arg(source)
        .args(args)
        .output()
        .unwrap()
}

fn rejected(out: Output) {
    assert!(!out.status.success(), "{:?}", out.stdout);
    assert!(out.stdout.is_empty(), "{:?}", out.stdout);
}

#[test]
fn source_initializer_and_transition_are_verified_and_interpreted_only() {
    let d = tempfile::tempdir().unwrap();
    let source = d.path().join("stream.rb");
    fs::write(&source, SOURCE).unwrap();
    let verified = run("verify-stream-transition", &source, &[]);
    assert!(verified.status.success(), "{:?}", verified.stderr);
    assert!(
        String::from_utf8_lossy(&verified.stdout).contains("No host I/O or executable admission")
    );
    let out = run(
        "interpret-stream-transition",
        &source,
        &["410a42:eof", "p1,p1"],
    );
    assert_eq!(out.status.code(), Some(0), "{:?}", out.stderr);
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(
        text.contains("\"profile\":\"bounded-stream-transition-reference-only\""),
        "{text}"
    );
    assert!(text.contains("\"proof_verified\":true,\"admitted\":false,\"execution_supported\":false,\"transport_verified\":false"),"{text}");
    assert!(text.contains("\"state\":{\"count\":2,\"signed\":-9223372036854775808,\"full\":18446744073709551615,\"flag\":true}"),"{text}");
    assert!(
        text.contains("\"stop\":\"partial_eof\",\"stop_detail\":null,\"status\":\"observed\""),
        "{text}"
    );
    assert!(text.contains("\"read_attempts\":4,\"consumed_input_bytes\":3,\"write_attempts\":2,\"delivered_hex\":\"4142\""),"{text}");
    // Status 255 is application data in this pure profile, not a process exit.
    assert_eq!(text.matches("\"status\":255").count(), 2);
    assert_eq!(text.matches("\"committed\":true").count(), 2);
    let exe = d.path().join("no-executable");
    for action in ["build", "build-line-report", "build-stream-transition"] {
        rejected(run(action, &source, &["-o", exe.to_str().unwrap()]));
        assert!(!exe.exists());
    }
}

#[test]
fn inconclusive_is_explicit_and_uncommitted_state_survives() {
    let d = tempfile::tempdir().unwrap();
    let source = d.path().join("stream.rb");
    fs::write(&source, SOURCE).unwrap();
    // First line commits, second proposes a change but a missing write does not.
    let out = run(
        "interpret-stream-transition",
        &source,
        &["410a420a:eof", "p1"],
    );
    assert_eq!(out.status.code(), Some(1));
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(
        text.contains(
            "\"stop\":\"incomplete_write\",\"stop_detail\":null,\"status\":\"inconclusive\""
        ),
        "{text}"
    );
    assert!(text.contains("\"state\":{\"count\":1"), "{text}");
    assert!(text.contains("\"delivered_hex\":\"41\""), "{text}");
    assert!(text.contains("\"unused_reads\":[\"eof\"]"), "{text}");
    assert_eq!(text.matches("\"committed\":true").count(), 1);
    assert_eq!(text.matches("\"committed\":false").count(), 1);
    let malformed = run("interpret-stream-transition", &source, &["410a:eof", "p0"]);
    assert_eq!(malformed.status.code(), Some(1));
    let text = String::from_utf8(malformed.stdout).unwrap();
    assert!(text.contains("\"stop\":\"malformed_write\",\"stop_detail\":{\"requested\":1,\"returned\":0},\"status\":\"inconclusive\""),"{text}");
    assert!(text.contains("\"unused_writes\":[\"p0\"]"), "{text}");
    let incomplete = run("interpret-stream-transition", &source, &["41:none", "none"]);
    assert_eq!(incomplete.status.code(), Some(1));
    let text = String::from_utf8(incomplete.stdout).unwrap();
    assert!(text.contains("\"stop\":\"incomplete_read\""), "{text}");
    assert!(text.contains("\"kind\":null"), "{text}");
    assert!(
        text.contains("\"proposed\":null,\"write\":null,\"committed\":false"),
        "{text}"
    );
    let failed = run(
        "interpret-stream-transition",
        &source,
        &["410a:eof", "error"],
    );
    assert_eq!(failed.status.code(), Some(0));
    let text = String::from_utf8(failed.stdout).unwrap();
    assert!(
        text.contains("\"stop\":\"write_error\",\"stop_detail\":null,\"status\":\"observed\""),
        "{text}"
    );
}

#[test]
fn invalid_proof_and_malformed_cli_input_never_emit_reference_json() {
    let d = tempfile::tempdir().unwrap();
    let source = d.path().join("stream.rb");
    fs::write(&source, SOURCE).unwrap();
    for args in [
        vec![],
        vec!["00:eof"],
        vec!["a:eof", "none"],
        vec!["00:maybe", "none"],
        vec!["00:eof", ""],
        vec!["00:eof", "p+1"],
        vec!["00:eof", "p01"],
        vec!["00:eof", "p65536"],
        vec!["00:eof", "p1,"],
        vec!["00:eof", "none,p1"],
        vec!["00:eof", "p1", "00:eof"],
    ] {
        rejected(run("interpret-stream-transition", &source, &args));
    }
    let long_read = format!("{}:eof", "00".repeat(2049));
    rejected(run(
        "interpret-stream-transition",
        &source,
        &[&long_read, "none"],
    ));
    let long_write = vec!["p1"; 2049].join(",");
    rejected(run(
        "interpret-stream-transition",
        &source,
        &[":eof", &long_write],
    ));
    let too_many = [":eof", "none"].repeat(257);
    rejected(run("interpret-stream-transition", &source, &too_many));
    for bad in [
        SOURCE.replace("count:0,", "count:11,"),
        SOURCE.replace("if count<10 {count=count+1;}", "count=11;"),
        SOURCE.replace(
            "report:new Report{lo,hi,used}",
            "report:new Report{lo,hi,used:17}",
        ),
        SOURCE.replace(
            "requires{used<=16 && kind<=4}",
            "requires{used<=16 && kind==0}",
        ),
        SOURCE.replace(
            "#[verified] #[total]\nfn stream_step",
            "#[verified]\nfn stream_step",
        ),
    ] {
        fs::write(&source, bad).unwrap();
        rejected(run("verify-stream-transition", &source, &[]));
        rejected(run(
            "interpret-stream-transition",
            &source,
            &["410a:eof", "p1"],
        ));
    }
}
