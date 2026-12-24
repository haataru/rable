#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{path::Path, process::Command};
fn rable() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rable"))
}
fn fixture(name: &str) -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/scalar-reference-calls")
        .join(name)
}

#[test]
fn shared_and_mutable_scalar_calls_validate_against_the_model_and_real_process() {
    for (name, result, bits) in [
        ("main.rb", 42, "000000000000002a"),
        ("evaluation_order.rb", 43, "000000000000002b"),
        ("full_width.rb", 255, "ffffffffffffffff"),
        ("disjoint_places.rb", 128, "ffffffffffffff80"),
    ] {
        let out = rable().arg("validate").arg(fixture(name)).output().unwrap();
        let log = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(out.status.success(), "{name}: {log}");
        assert!(log.contains(&format!("bits 0x{bits}")), "{log}");
        assert!(
            log.contains(&format!("MIR and native exit agree: {result}")),
            "{log}"
        );
        assert!(
            log.contains(&format!(
                "MIR and decoded ELF model agree on full return (exit {result},"
            )),
            "{log}"
        );
    }
}

#[test]
fn false_mutable_effect_is_refuted_and_blocks_emission() {
    let dir = tempfile::tempdir().unwrap();
    let out = rable()
        .arg("verify")
        .arg("--json")
        .arg(fixture("false_frame.rb"))
        .output()
        .unwrap();
    assert!(!out.status.success());
    let report = String::from_utf8(out.stdout).unwrap();
    assert!(
        report.contains("\"status\":\"refuted\"") && report.contains("\"admitted\":false"),
        "{report}"
    );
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
