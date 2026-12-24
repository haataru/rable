use std::{path::Path, process::Command};

#[test]
fn modular_resource_contracts_are_checked_without_executable_admission() {
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/spec/resource-record-builder/future-main.rb.txt");
    let verified = Command::new(env!("CARGO_BIN_EXE_rable"))
        .arg("verify-resource")
        .arg(&source)
        .arg("--json")
        .output()
        .unwrap();
    assert!(
        verified.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&verified.stdout),
        String::from_utf8_lossy(&verified.stderr)
    );
    let report = String::from_utf8(verified.stdout).unwrap();
    assert!(report.contains("\"status\":\"verified\",\"admitted\":false,\"proof_verified\":true,\"execution_supported\":false"), "{report}");
    let temp = tempfile::tempdir().unwrap();
    let output = temp.path().join("denied");
    let built = Command::new(env!("CARGO_BIN_EXE_rable"))
        .arg("build")
        .arg(&source)
        .arg("-o")
        .arg(&output)
        .output()
        .unwrap();
    assert!(!built.status.success() && !output.exists());
}
