use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn rable() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rable"))
}
fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/owned-arena")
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
fn arena_initializedness_identity_and_generation_contracts_verify() {
    for name in ["main.rb", "wide.rb", "generation_limit.rb"] {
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
fn arena_matches_native_full_model() {
    let dir = tempfile::tempdir().unwrap();
    for (name, filename, bits, exit) in [
        ("main.rb", "table", "0x000000000000002a", 42),
        (
            "generation_limit.rb",
            "max_generation",
            "0x000000000000ffff",
            255,
        ),
        ("wide.rb", "wide", "0x0000000000010028", 40),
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
fn invalid_arena_state_and_handle_claims_never_build() {
    let dir = tempfile::tempdir().unwrap();
    let executable = dir.path().join("unadmitted");
    for (name, status, witness) in [
        (
            "invalid_uninitialized_claim.rb",
            "refuted",
            Some(("a.slots[0].initialized", "false")),
        ),
        (
            "invalid_cross_identity.rb",
            "refuted",
            Some(("h.arena_id", "4")),
        ),
        (
            "invalid_stale_release.rb",
            "refuted",
            Some(("h.generation", "1")),
        ),
        (
            "invalid_double_release.rb",
            "refuted",
            Some(("a.slots[0].live", "false")),
        ),
        (
            "invalid_release_preserves_init.rb",
            "refuted",
            Some(("a.slots[0].initialized", "true")),
        ),
        (
            "negative/false_frame.rb",
            "refuted",
            Some(("a.slots[1].initialized", "true")),
        ),
        (
            "negative/handle_bounds.rb",
            "refuted",
            Some(("h.index", "2")),
        ),
        (
            "negative/unchecked_generation.rb",
            "refuted",
            Some(("cell.generation", "65535")),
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
fn arena_exercises_private_state_through_checked_scalar_c_entry() {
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

#[test]
fn actual_uninitialized_payload_read_fail_closed_even_if_replay_inconclusive() {
    let dir = tempfile::tempdir().unwrap();
    let executable = dir.path().join("unadmitted");
    let path = fixture("invalid_uninitialized_read.rb");
    let verify = rable()
        .args(["verify"])
        .arg(&path)
        .arg("--json")
        .output()
        .unwrap();
    let report = text(&verify);
    assert_eq!(verify.status.code(), Some(1), "{report}");
    assert!(report.contains("\"admitted\":false"), "{report}");
    // Either an independently replayed refutation or fail-closed Unknown is
    // valid here. Do not treat a solver SAT model without replay as definitive.
    assert!(
        report.contains("\"status\":\"refuted\"") || report.contains("\"status\":\"unknown\""),
        "{report}"
    );
    let build = rable()
        .args(["build"])
        .arg(path)
        .arg("-o")
        .arg(&executable)
        .output()
        .unwrap();
    assert!(!build.status.success());
    assert!(!executable.exists());
}
