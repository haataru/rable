#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use std::{path::Path, process::Command};

fn fixture(file: &str) -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/shared-owned-refs")
        .join(file)
}
fn rable() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rable"))
}

#[test]
fn borrowed_nested_records_arrays_and_lexical_lifetimes_match_native_model() {
    let out = rable()
        .arg("validate")
        .arg(fixture("main.rb"))
        .output()
        .unwrap();
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(out.status.success(), "{log}");
    assert!(log.contains("MIR and native exit agree: 42"), "{log}");
    assert!(
        log.contains("MIR and decoded ELF model agree on full return (exit 42,"),
        "{log}"
    );
}
#[test]
fn false_aggregate_reference_contract_is_refuted_and_blocks_emission() {
    let out = rable()
        .arg("verify")
        .arg("--json")
        .arg(fixture("false_frame.rb"))
        .output()
        .unwrap();
    assert!(!out.status.success());
    let json = String::from_utf8(out.stdout).unwrap();
    assert!(
        json.contains("\"status\":\"refuted\"") && json.contains("\"admitted\":false"),
        "{json}"
    );
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("denied");
    assert!(
        !rable()
            .arg("build")
            .arg(fixture("false_frame.rb"))
            .arg("-o")
            .arg(&file)
            .output()
            .unwrap()
            .status
            .success()
    );
    assert!(!file.exists());
}
