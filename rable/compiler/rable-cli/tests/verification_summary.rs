use std::path::Path;
use std::process::{Command, Output};

fn verify(file: &Path, json: bool) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_rable"));
    command.arg("verify").arg(file);
    if json {
        command.arg("--json");
    }
    command.output().unwrap()
}

fn example(name: &str) -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(name)
}

#[test]
fn human_summary_matches_recorded_findings_and_admission() {
    for (name, status, exit) in [
        ("answer.rb", "verified", 0),
        ("negative/off_by_one.rb", "refuted", 1),
        ("negative/nondecreasing.rb", "unknown", 1),
    ] {
        let path = example(name);
        let machine = verify(&path, true);
        let human = verify(&path, false);
        assert_eq!(machine.status.code(), Some(exit), "{name}");
        assert_eq!(human.status.code(), Some(exit), "{name}");
        assert!(machine.stderr.is_empty());
        let json = String::from_utf8(machine.stdout).unwrap();
        assert!(json.contains(&format!(
            "\"status\":\"{status}\",\"admitted\":{}",
            exit == 0
        )));
        assert!(!json.contains("Verification findings:"));
        let findings = json.split_once("\"findings\":[").unwrap().1;
        let counts = ["proved", "refuted", "unknown"].map(|status| {
            findings
                .matches(&format!("\"status\":\"{status}\""))
                .count()
        });
        let [proved, refuted, unknown] = counts;
        let expected = format!(
            "Verification findings: {proved} proved, {refuted} refuted, {unknown} unknown."
        );
        let body = if exit == 0 {
            assert!(human.stderr.is_empty());
            let text = String::from_utf8(human.stdout).unwrap();
            assert!(
                text.ends_with("Module admitted for checked compilation; no executable emitted.\n")
            );
            text
        } else {
            assert!(human.stdout.is_empty());
            let text = String::from_utf8(human.stderr).unwrap();
            assert!(text.ends_with(
                "Module not admitted. Unknown means not proved, not necessarily false.\n"
            ));
            assert!(text.contains(&format!(": {status}:")));
            if status == "refuted" {
                assert!(text.contains("counterexample: x=1"));
            }
            text
        };
        assert!(body.lines().any(|line| line == expected), "{name}: {body}");
    }
}

#[test]
fn front_end_errors_do_not_report_zero_proof_findings_as_success() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("bad.rb");
    std::fs::write(&path, "@").unwrap();
    let human = verify(&path, false);
    assert_eq!(human.status.code(), Some(1));
    assert!(human.stdout.is_empty());
    let text = String::from_utf8(human.stderr).unwrap();
    assert!(text.contains("bad.rb:1:1: syntax"));
    assert!(!text.contains("Verification findings:"));
    assert!(!text.contains("Module admitted"));
}
