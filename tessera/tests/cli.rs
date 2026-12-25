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
        assert!(help.starts_with("Usage: tessera check FILE.rproof|FILE.rmodule\n"));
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
