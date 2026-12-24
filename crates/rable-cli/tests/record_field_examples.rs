use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn rable() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rable"))
}
fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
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
fn exact_record_path_effects_verify() {
    for name in [
        "nested-records/storage_state/mutable_main.rb",
        "record-fields/subrecord_snapshot.rb",
    ] {
        let o = rable()
            .arg("verify")
            .arg(fixture(name))
            .arg("--json")
            .output()
            .unwrap();
        assert!(o.status.success(), "{name}: {}", text(&o));
        assert!(text(&o).contains("\"status\":\"verified\""));
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn record_field_updates_match_native_and_full_model() {
    let dir = tempfile::tempdir().unwrap();
    for (name, filename, bits, exit) in [
        (
            "nested-records/storage_state/mutable_main.rb",
            "state",
            "0x000000000000002a",
            42,
        ),
        (
            "record-fields/subrecord_snapshot.rb",
            "snapshot",
            "0xffffffffffffff80",
            128,
        ),
    ] {
        let path = fixture(name);
        let executable = dir.path().join(filename);
        let build = rable()
            .arg("build")
            .arg(&path)
            .arg("-o")
            .arg(&executable)
            .output()
            .unwrap();
        assert!(build.status.success(), "{name}: {}", text(&build));
        assert_eq!(&fs::read(&executable).unwrap()[..4], b"\x7fELF");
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
fn invalid_record_paths_loans_and_false_effects_never_build() {
    let dir = tempfile::tempdir().unwrap();
    let executable = dir.path().join("unadmitted");
    for (name, status, witness) in [
        ("immutable_root", "error", None),
        ("parameter_write", "error", None),
        ("active_loan", "error", None),
        ("wrong_leaf_type", "error", None),
        ("wrong_subrecord_nominal", "error", None),
        ("missing_field", "error", None),
        ("nonrecord_path", "error", None),
        ("stale_old", "refuted", Some(("input.inner.value", "7"))),
        ("false_frame", "refuted", Some(("input.stable", "9"))),
        ("stale_copy", "refuted", None),
    ] {
        let path = fixture(&format!("record-fields/negative/{name}.rb"));
        let verify = rable()
            .arg("verify")
            .arg(&path)
            .arg("--json")
            .output()
            .unwrap();
        let report = text(&verify);
        assert_eq!(verify.status.code(), Some(1), "{name}: {report}");
        assert!(
            report.contains(&format!("\"status\":\"{status}\",\"admitted\":false")),
            "{name}: {report}"
        );
        if let Some((binding, value)) = witness {
            assert!(
                report.contains(&format!("{{\"name\":\"{binding}\",\"value\":\"{value}\"}}")),
                "{name}: {report}"
            );
        }
        if name == "active_loan" {
            assert!(
                report.contains("record references are not supported"),
                "{report}"
            );
        }
        let build = rable()
            .arg("build")
            .arg(path)
            .arg("-o")
            .arg(&executable)
            .output()
            .unwrap();
        assert!(!build.status.success(), "{name}: {}", text(&build));
        assert!(!executable.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn mutable_metadata_state_exposes_only_checked_scalar_transport() {
    let dir = tempfile::tempdir().unwrap();
    let object = dir.path().join("state.o");
    let build = rable()
        .arg("build-scalar-object")
        .arg(fixture("nested-records/storage_state/mutable_main.rb"))
        .args(["--entry", "inspect", "-o"])
        .arg(&object)
        .output()
        .unwrap();
    assert!(build.status.success(), "{}", text(&build));
    let bytes = fs::read(&object).unwrap();
    assert_eq!(&bytes[..6], b"\x7fELF\x02\x01");
    assert_eq!(&bytes[16..20], &[1, 0, 62, 0]);
    let executable = dir.path().join("hosted");
    let link = Command::new("cc")
        .args([
            "-std=c11",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-no-pie",
            "-Wl,-z,noexecstack",
        ])
        .arg(fixture("nested-records/storage_state/hosted_mutable.c"))
        .arg(object)
        .arg("-o")
        .arg(&executable)
        .output()
        .unwrap();
    assert!(link.status.success(), "{}", text(&link));
    let run = Command::new("timeout")
        .arg("5s")
        .arg(executable)
        .output()
        .unwrap();
    assert!(run.status.success(), "{}", text(&run));
}
