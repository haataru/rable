use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn rable() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rable"))
}
fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/bounded-vec")
        .join(name)
}
fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

#[test]
fn reusable_bounded_vec_source_contracts_verify() {
    for name in ["main.rb", "widths.rb", "zero.rb", "scope.rb"] {
        let o = rable()
            .arg("verify")
            .arg(fixture(name))
            .arg("--json")
            .output()
            .unwrap();
        assert!(o.status.success(), "{name}: {}", text(&o));
        assert!(
            text(&o).contains("\"status\":\"verified\""),
            "{name}: {}",
            text(&o)
        );
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn reusable_bounded_vec_matches_native_and_decoded_model() {
    let dir = tempfile::tempdir().unwrap();
    for name in ["main.rb", "widths.rb", "zero.rb", "scope.rb"] {
        let path = fixture(name);
        let executable = dir.path().join(name);
        let build = rable()
            .arg("build")
            .arg(&path)
            .arg("-o")
            .arg(&executable)
            .output()
            .unwrap();
        assert!(build.status.success(), "{name}: {}", text(&build));
        assert_eq!(&std::fs::read(&executable).unwrap()[..4], b"\x7fELF");
        assert_eq!(Command::new(executable).status().unwrap().code(), Some(42));
        let validation = rable().arg("validate").arg(path).output().unwrap();
        assert!(validation.status.success(), "{name}: {}", text(&validation));
        assert!(
            text(&validation).contains("0x000000000000002a"),
            "{name}: {}",
            text(&validation)
        );
        assert!(
            text(&validation).contains("MIR and native exit agree: 42"),
            "{name}: {}",
            text(&validation)
        );
    }
}

#[test]
fn invalid_bounded_vec_and_const_functions_do_not_emit_artifacts() {
    let dir = tempfile::tempdir().unwrap();
    let executable = dir.path().join("unadmitted");
    for (name, status) in [
        ("negative/inactive_peek.rb", "refuted"),
        ("negative/zero_store.rb", "refuted"),
        ("negative/false_frame.rb", "refuted"),
        ("negative/wrong_capacity.rb", "error"),
        ("negative/abi_cap.rb", "error"),
        ("negative/const_main.rb", "error"),
        ("negative/const_effect.rb", "error"),
        ("negative/shadow.rb", "error"),
    ] {
        let path = fixture(name);
        let report = rable()
            .arg("verify")
            .arg(&path)
            .arg("--json")
            .output()
            .unwrap();
        assert_eq!(report.status.code(), Some(1), "{name}: {}", text(&report));
        assert!(
            text(&report).contains(&format!("\"status\":\"{status}\",\"admitted\":false")),
            "{name}: {}",
            text(&report)
        );
        let build = rable()
            .arg("build")
            .arg(path)
            .arg("-o")
            .arg(&executable)
            .output()
            .unwrap();
        assert!(!build.status.success(), "{name}: {}", text(&build));
        assert!(!executable.exists(), "{name}: unadmitted artifact");
    }
}
