use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn rable() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rable"))
}
fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/owned-queue")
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
fn circular_queue_index_order_and_empty_field_verify() {
    for name in ["main.rb", "field_index_order.rb", "empty_field.rb"] {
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
fn queue_and_scalar_field_array_updates_match_real_native_and_model() {
    let dir = tempfile::tempdir().unwrap();
    for (name, filename, bits, exit) in [
        ("main.rb", "queue", "0x000000000000002a", 42),
        ("field_index_order.rb", "order", "0x000000000000002a", 42),
        ("empty_field.rb", "empty", "0x0000000000000001", 1),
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
fn queue_invariants_bounds_frames_and_invalid_field_arrays_block_build() {
    let dir = tempfile::tempdir().unwrap();
    let executable = dir.path().join("unadmitted");
    for (name, status, witness) in [
        ("invalid_head.rb", "refuted", None),
        ("invalid_len.rb", "refuted", None),
        ("negative/out_of_bounds.rb", "refuted", Some(("i", "2"))),
        (
            "negative/full_overwrite.rb",
            "refuted",
            Some(("q.data[1]", "7")),
        ),
        ("negative/zero_index.rb", "refuted", None),
        (
            "negative/stale_old.rb",
            "refuted",
            Some(("input.storage.data[1]", "7")),
        ),
        ("negative/stale_copy.rb", "refuted", None),
        ("negative/immutable_root.rb", "error", None),
        ("negative/record_loan.rb", "error", None),
        ("negative/zero_word_record.rb", "error", None),
        ("negative/wrong_capacity.rb", "error", None),
        ("negative/wrong_data_type.rb", "error", None),
        ("negative/wrong_extent.rb", "error", None),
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
fn owned_queue_is_private_to_a_checked_scalar_transport_entry() {
    let dir = tempfile::tempdir().unwrap();
    let object = dir.path().join("queue.o");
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
