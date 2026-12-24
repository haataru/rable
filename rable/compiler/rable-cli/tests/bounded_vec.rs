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

const CASES: &[(&str, &str, i32)] = &[
    ("main.rb", "0x000000000000002a", 42),
    ("widths.rb", "0x000000000000002a", 42),
    ("zero.rb", "0x000000000000002a", 42),
    ("scope.rb", "0x000000000000002a", 42),
    ("integer_extremes.rb", "0xffffffffffffffff", 255),
    ("abi_boundary.rb", "0x000000000000002a", 42),
    ("slice_read.rb", "0x000000000000002a", 42),
];

#[test]
fn reusable_bounded_vec_source_contracts_verify() {
    for &(name, _, _) in CASES {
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
    for &(name, bits, exit) in CASES {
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
        assert_eq!(
            Command::new(executable).status().unwrap().code(),
            Some(exit)
        );
        let validation = rable().arg("validate").arg(path).output().unwrap();
        assert!(validation.status.success(), "{name}: {}", text(&validation));
        assert!(
            text(&validation).contains(bits),
            "{name}: {}",
            text(&validation)
        );
        assert!(
            text(&validation).contains(&format!("MIR and native exit agree: {exit}")),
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
        ("negative/relative_slice_const.rb", "refuted"),
        ("negative/slice_const_mismatch.rb", "error"),
        ("negative/slice_type_arg.rb", "error"),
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
