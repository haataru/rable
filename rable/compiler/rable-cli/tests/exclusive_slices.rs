use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn rable() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rable"))
}
fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/exclusive-slices")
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
fn page_and_extent_contracts_verify() {
    for name in [
        "page_buffer/main.rb",
        "mixed_widths.rb",
        "boundary_extent.rb",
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
fn page_mutations_match_native_and_full_return_model() {
    let dir = tempfile::tempdir().unwrap();
    for (name, filename, bits, exit) in [
        ("page_buffer/main.rb", "page", "0x000000000000002a", 42),
        ("mixed_widths.rb", "mixed", "0xffffffffffffff80", 128),
        ("boundary_extent.rb", "boundary", "0x000000000000ffff", 255),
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
fn invalid_slice_mutation_does_not_produce_native_output() {
    let dir = tempfile::tempdir().unwrap();
    let executable = dir.path().join("denied");
    for (name, status, witnesses) in [
        (
            "relative_bounds",
            "refuted",
            &[("r.len", "2"), ("i", "2")][..],
        ),
        ("outside_owner", "refuted", &[][..]),
        ("reversed_extent", "refuted", &[][..]),
        ("length_cap", "refuted", &[][..]),
        (
            "false_frame",
            "refuted",
            &[("r.len", "2"), ("r[1]", "7")][..],
        ),
        ("weak_frame", "unknown", &[][..]),
        ("disjoint_same_owner", "error", &[][..]),
        ("shared_exclusive_alias", "error", &[][..]),
        ("forwarded_alias", "error", &[][..]),
        ("reference_escape", "error", &[][..]),
        ("mutable_to_shared", "error", &[][..]),
        ("immutable_owner", "error", &[][..]),
        ("write_through_shared", "error", &[][..]),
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
        assert!(
            report.contains(&format!("\"status\":\"{status}\",\"admitted\":false")),
            "{name}: {report}"
        );
        for (binding, value) in witnesses {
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
fn page_buffer_emits_verified_freestanding_entry() {
    let dir = tempfile::tempdir().unwrap();
    let object = dir.path().join("page_buffer.o");
    let build = rable()
        .arg("build-object")
        .arg(fixture("page_buffer/main.rb"))
        .args(["--entry", "main", "-o"])
        .arg(&object)
        .output()
        .unwrap();
    assert!(build.status.success(), "{}", text(&build));
    let bytes = fs::read(object).unwrap();
    assert_eq!(&bytes[..6], b"\x7fELF\x02\x01");
    assert_eq!(&bytes[16..20], &[1, 0, 62, 0]); // ET_REL, EM_X86_64.
}
