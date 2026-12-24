use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn rable() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rable"))
}
fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/slot-table")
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
fn slot_table_first_fit_stale_and_exhaustion_contracts_verify() {
    for name in ["main.rb", "exhausted.rb", "cell_order.rb", "empty_cells.rb"] {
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
fn slot_table_and_whole_record_cell_updates_match_native_full_model() {
    let dir = tempfile::tempdir().unwrap();
    for (name, filename, bits, exit) in [
        ("main.rb", "table", "0x000000000000002a", 42),
        ("exhausted.rb", "exhausted", "0x000000000000ffff", 255),
        ("cell_order.rb", "order", "0x000000000000002a", 42),
        ("empty_cells.rb", "empty", "0x0000000000000001", 1),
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
        assert!(text(&validation).contains(&format!("MIR and native exit agree: {exit}")));
    }
}

#[test]
fn invalid_slot_layouts_stale_handles_and_false_frames_never_build() {
    let dir = tempfile::tempdir().unwrap();
    let executable = dir.path().join("unadmitted");
    for (name, status, witness) in [
        ("invalid_stale_claim.rb", "refuted", None),
        ("negative/relative_oob.rb", "refuted", Some(("index", "2"))),
        ("negative/partial_index_field.rb", "error", None),
        ("negative/nominal_element.rb", "error", None),
        ("negative/immutable_table.rb", "error", None),
        (
            "negative/generation_overflow.rb",
            "refuted",
            Some(("slot.generation", "65535")),
        ),
        (
            "negative/false_frame.rb",
            "refuted",
            Some(("input.slots[1].generation", "7")),
        ),
        ("negative/stale_copy.rb", "refuted", None),
        ("negative/record_reference.rb", "error", None),
        ("negative/cycle_through_empty_array.rb", "error", None),
        ("negative/zero_index.rb", "refuted", None),
        ("negative/record_array_equality.rb", "error", None),
        ("negative/cell_budget.rb", "error", None),
    ] {
        let path = fixture(name);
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
fn slot_table_exercises_private_state_through_checked_scalar_c_entry() {
    let dir = tempfile::tempdir().unwrap();
    let object = dir.path().join("table.o");
    let build = rable()
        .arg("build-scalar-object")
        .arg(fixture("main.rb"))
        .args(["--entry", "exercise", "-o"])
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
        .arg(fixture("hosted.c"))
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
