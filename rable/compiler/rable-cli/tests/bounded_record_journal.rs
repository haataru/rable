use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn rable() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rable"))
}
fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/range-buffer-codec")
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
fn journal_first_fit_codec_identity_and_generation_contracts_verify() {
    for name in [
        "journal_main.rb",
        "journal_wide.rb",
        "journal_generation_limit.rb",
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
fn journal_matches_native_full_model() {
    let dir = tempfile::tempdir().unwrap();
    for (name, filename, bits, exit) in [
        ("journal_main.rb", "journal", "0x0000000000123405", 5),
        ("journal_wide.rb", "wide", "0x0000000000ffff07", 7),
        (
            "journal_generation_limit.rb",
            "generation",
            "0x000000000000ffff",
            255,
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
        assert!(text(&validation).contains(&format!("MIR and native exit agree: {exit}")));
    }
}

#[test]
fn invalid_journal_selection_frame_and_handle_claims_never_build() {
    let dir = tempfile::tempdir().unwrap();
    let executable = dir.path().join("unadmitted");
    for (name, status, witness) in [
        (
            "journal_invalid_checksum.rb",
            "refuted",
            Some(("j.slots[0].generation", "0")),
        ),
        (
            "journal_invalid_exhausted.rb",
            "refuted",
            Some(("j.slots[1].generation", "65535")),
        ),
        (
            "journal_invalid_first_fit.rb",
            "refuted",
            Some(("j.slots[0].live", "false")),
        ),
        (
            "journal_invalid_frame.rb",
            "refuted",
            Some(("j.slots[1].record.value", "7")),
        ),
        (
            "journal_invalid_full.rb",
            "refuted",
            Some(("j.slots[1].live", "true")),
        ),
        (
            "journal_invalid_identity.rb",
            "refuted",
            Some(("h.journal_id", "8")),
        ),
        (
            "journal_invalid_stale.rb",
            "refuted",
            Some(("h.generation", "1")),
        ),
        (
            "journal_invalid_uninitialized.rb",
            "refuted",
            Some(("j.slots[0].initialized", "false")),
        ),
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
fn journal_exercises_private_state_through_checked_scalar_c_entry() {
    let dir = tempfile::tempdir().unwrap();
    let object = dir.path().join("table.o");
    let build = rable()
        .arg("build-scalar-object")
        .arg(fixture("journal_main.rb"))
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
        .arg(fixture("journal_hosted.c"))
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
