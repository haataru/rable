use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn rable() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rable"))
}
fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/nested-records")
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
fn nested_metadata_snapshot_and_exact_word_budget_verify() {
    for name in ["storage_state/main.rb", "snapshot_order.rb", "word_cap.rb"] {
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
fn nested_state_private_abi_agrees_with_native_and_full_model() {
    let dir = tempfile::tempdir().unwrap();
    for (name, filename, bits, exit) in [
        ("storage_state/main.rb", "state", "0x000000000000002a", 42),
        ("snapshot_order.rb", "snapshot", "0x000000000000002a", 42),
        ("word_cap.rb", "wide", "0xffffffffffffffff", 255),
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
fn invalid_nested_layouts_nominals_and_false_postconditions_never_build() {
    let dir = tempfile::tempdir().unwrap();
    let executable = dir.path().join("unadmitted");
    for name in [
        "self_cycle",
        "mutual_cycle",
        "nominal_mismatch",
        "generic_child_mismatch",
        "wrong_nested_field",
        "false_nested_post",
        "word_cap",
        "hidden_word_cap",
        "depth_cap",
        "overwidth_record_array",
        "contained_sum",
        "contained_reference",
        "missing_nested_field",
        "duplicate_nested_field",
        "field_mutation",
    ] {
        let path = fixture(&format!("negative/{name}.rb"));
        let verify = rable()
            .arg("verify")
            .arg(&path)
            .arg("--json")
            .output()
            .unwrap();
        let report = text(&verify);
        assert_eq!(verify.status.code(), Some(1), "{name}: {report}");
        let status = if name == "false_nested_post" {
            "refuted"
        } else {
            "error"
        };
        assert!(
            report.contains(&format!("\"status\":\"{status}\",\"admitted\":false")),
            "{name}: {report}"
        );
        if name == "false_nested_post" {
            assert!(
                report.contains("{\"name\":\"r.inner.value\",\"value\":\"7\"}"),
                "{name}: {report}"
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
fn nested_state_private_helper_is_reachable_from_checked_scalar_entry() {
    let dir = tempfile::tempdir().unwrap();
    let object = dir.path().join("state.o");
    let build = rable()
        .arg("build-scalar-object")
        .arg(fixture("storage_state/main.rb"))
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
        .arg(fixture("storage_state/hosted.c"))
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
