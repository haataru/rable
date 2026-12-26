use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Output};

fn check(example: &str) -> Output {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join(example);
    Command::new(env!("CARGO_BIN_EXE_tessera"))
        .arg("check")
        .arg(path)
        .output()
        .unwrap()
}

#[test]
fn help_describes_both_input_forms_without_claiming_to_check_a_proof() {
    let mut previous = None;
    for args in [
        vec!["--help"],
        vec!["-h"],
        vec!["check", "--help"],
        vec!["check", "-h"],
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_tessera"))
            .args(args)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(0));
        assert!(out.stderr.is_empty());
        let help = String::from_utf8(out.stdout).unwrap();
        assert!(help.starts_with("Usage: tessera check FILE.rproof|FILE.rmodule [--json]\n"));
        assert!(help.contains("Exit status:"));
        assert!(help.contains("resource exhaustion"));
        if let Some(previous) = &previous {
            assert_eq!(previous, &help);
        }
        previous = Some(help);
    }
}

#[test]
fn composable_equality_requires_matching_endpoints() {
    let ok = check("nat_equality.rmodule");
    assert!(
        ok.status.success(),
        "{}",
        String::from_utf8_lossy(&ok.stderr)
    );
    assert!(String::from_utf8_lossy(&ok.stdout).contains(": natEquality (3 declarations)"));

    let invalid = check("wrong_endpoint.rmodule");
    assert_eq!(invalid.status.code(), Some(1));
    assert!(invalid.stdout.is_empty());
    let error = String::from_utf8(invalid.stderr).unwrap();
    assert!(error.contains("invalid proof term"), "{error}");
    assert!(
        error.contains("declaration wrongEndpoint (kernel check)"),
        "{error}"
    );
}

fn json_check(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_tessera"))
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("examples"))
        .arg("check")
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn json_reports_success_for_both_document_kinds() {
    for (file, expected) in [
        (
            "identity.rproof",
            r#"{"kind":"theorem","path":"identity.rproof","status":"proved","name":"identity_nat","declarations":1,"diagnostic":null}"#,
        ),
        (
            "nat_equality.rmodule",
            r#"{"kind":"module","path":"nat_equality.rmodule","status":"proved","name":"natEquality","declarations":3,"diagnostic":null}"#,
        ),
    ] {
        for args in [[file, "--json"], ["--json", file]] {
            let out = json_check(&args);
            assert_eq!(out.status.code(), Some(0));
            assert!(out.stderr.is_empty());
            assert_eq!(String::from_utf8_lossy(&out.stdout).trim_end(), expected);
        }
    }
}

#[test]
fn json_reports_unproved_documents_without_partial_counts() {
    for (file, status, diagnostic) in [
        ("wrong_refl.rproof", "invalid", "invalid proof term"),
        (
            "wrong_endpoint.rmodule",
            "invalid",
            "declaration wrongEndpoint (kernel check)",
        ),
        ("does-not-exist.rmodule", "io_error", "diagnostic"),
    ] {
        let out = json_check(&[file, "--json"]);
        assert_eq!(out.status.code(), Some(1));
        assert!(out.stderr.is_empty());
        let text = String::from_utf8_lossy(&out.stdout);
        assert_eq!(text.lines().count(), 1);
        assert!(text.contains(&format!("\"status\":\"{status}\"")), "{text}");
        assert!(
            text.contains("\"name\":null,\"declarations\":null"),
            "{text}"
        );
        assert!(text.contains(diagnostic), "{text}");
    }

    // Exceed the normal parser depth budget without making a large file.
    let temp =
        std::env::temp_dir().join(format!("tessera-json-depth-{}.rproof", std::process::id()));
    let mut file = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&temp)
        .unwrap();
    write!(
        file,
        "(theorem deep nat {}zero{})",
        "(succ ".repeat(300),
        ")".repeat(300)
    )
    .unwrap();
    drop(file);
    let out = Command::new(env!("CARGO_BIN_EXE_tessera"))
        .arg("check")
        .arg("--json")
        .arg(&temp)
        .output()
        .unwrap();
    std::fs::remove_file(temp).unwrap();
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stderr.is_empty());
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(text.contains("\"status\":\"inconclusive\""), "{text}");
    assert!(text.contains("\"declarations\":null"), "{text}");
    assert!(text.contains("byte "), "{text}");
}

#[test]
fn explicit_and_named_examples_use_their_respective_checkers() {
    let theorem = check("identity.rproof");
    assert!(theorem.status.success());
    assert!(String::from_utf8_lossy(&theorem.stdout).contains(": identity_nat"));
    let module = check("identity.rmodule");
    assert!(module.status.success());
    assert!(String::from_utf8_lossy(&module.stdout).contains(": basics (2 declarations)"));
}

#[test]
fn invalid_proof_is_not_reported_as_success() {
    let invalid = check("wrong_refl.rproof");
    assert_eq!(invalid.status.code(), Some(1));
    assert!(invalid.stdout.is_empty());
    assert!(String::from_utf8_lossy(&invalid.stderr).contains("invalid proof term"));
}

#[test]
fn invalid_paths_and_arguments_return_failure_without_accepting_anything() {
    let missing = check("missing.rproof");
    assert_eq!(missing.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&missing.stderr).contains("missing.rproof"));
    let unknown = check("identity.rb");
    assert_eq!(unknown.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&unknown.stderr).contains("expected a .rproof or .rmodule"));
    for args in [
        vec![],
        vec!["check"],
        vec!["check", "a.rproof", "b.rproof"],
        vec!["--help", "a.rproof"],
        vec!["check", "--help", "a.rproof"],
        vec!["check", "--json"],
        vec!["check", "--json", "--json"],
        vec!["check", "--json", "a.rproof", "b.rproof"],
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_tessera"))
            .args(args)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
    }
}

#[test]
fn induction_lesson_checks_the_theorem_and_rejects_the_false_step() {
    let ok = check("left_identity.rmodule");
    assert_eq!(
        ok.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&ok.stderr)
    );
    assert!(String::from_utf8_lossy(&ok.stdout).contains(": addition (5 declarations)"));

    let invalid = check("false_induction.rmodule");
    assert_eq!(invalid.status.code(), Some(1));
    assert!(invalid.stdout.is_empty());
    let error = String::from_utf8(invalid.stderr).unwrap();
    assert!(error.contains("invalid proof term"), "{error}");
    assert!(
        error.contains("declaration allZero (kernel check)"),
        "{error}"
    );
}

#[test]
fn successor_can_be_cancelled_but_predecessor_cannot() {
    let ok = check("nat_constructors.rmodule");
    assert!(
        ok.status.success(),
        "{}",
        String::from_utf8_lossy(&ok.stderr)
    );
    assert!(String::from_utf8_lossy(&ok.stdout).contains(": natConstructors (5 declarations)"));

    let invalid = check("cancelled_pred.rmodule");
    assert_eq!(invalid.status.code(), Some(1));
    assert!(invalid.stdout.is_empty());
    let error = String::from_utf8(invalid.stderr).unwrap();
    assert!(error.contains("invalid proof term"), "{error}");
    assert!(
        error.contains("declaration cancelledPred (kernel check)"),
        "{error}"
    );
}

#[test]
fn batches_can_be_regrouped_but_not_omitted() {
    let ok = check("batch_counts.rmodule");
    assert!(
        ok.status.success(),
        "{}",
        String::from_utf8_lossy(&ok.stderr)
    );
    assert!(String::from_utf8_lossy(&ok.stdout).contains(": batchCounts (3 declarations)"));

    let invalid = check("skipped_batch.rmodule");
    assert_eq!(invalid.status.code(), Some(1));
    let error = String::from_utf8_lossy(&invalid.stderr);
    assert!(error.contains("invalid proof term"), "{error}");
    assert!(
        error.contains("declaration skipMiddle (kernel check)"),
        "{error}"
    );
}

#[test]
fn equality_supports_generic_classification_but_requires_equal_inputs() {
    let ok = check("generic_equality.rmodule");
    assert!(
        ok.status.success(),
        "{}",
        String::from_utf8_lossy(&ok.stderr)
    );
    assert!(String::from_utf8_lossy(&ok.stdout).contains(": genericEquality (7 declarations)"));

    let invalid = check("false_classification.rmodule");
    assert_eq!(invalid.status.code(), Some(1));
    assert!(invalid.stdout.is_empty());
    let error = String::from_utf8(invalid.stderr).unwrap();
    assert!(error.contains("invalid proof term"), "{error}");
    assert!(
        error.contains("declaration ignoreCount (kernel check)"),
        "{error}"
    );
}
