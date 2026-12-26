use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn rable() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rable"))
}
fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/result-library")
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
fn public_generic_library_verifies_all_modules() {
    for name in ["main.rb", "wide.rb", "nested.rb"] {
        let o = rable()
            .arg("verify")
            .arg(fixture(name))
            .arg("--json")
            .output()
            .unwrap();
        assert!(o.status.success(), "{name}: {}", text(&o));
        assert!(text(&o).contains("\"status\":\"verified\""), "{}", text(&o));
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn result_and_option_match_native_full_width_observations() {
    let dir = tempfile::tempdir().unwrap();
    for (name, bits, exit) in [
        ("main.rb", "0x000000000000002a", 42),
        ("wide.rb", "0xffffffffffffffff", 255),
        ("nested.rb", "0xffffffffffffffff", 255),
    ] {
        let exe = dir.path().join(name.trim_end_matches(".rb"));
        let build = rable()
            .arg("build")
            .arg(fixture(name))
            .arg("-o")
            .arg(&exe)
            .output()
            .unwrap();
        assert!(build.status.success(), "{name}: {}", text(&build));
        assert_eq!(&fs::read(&exe).unwrap()[..4], b"\x7fELF");
        assert_eq!(Command::new(exe).status().unwrap().code(), Some(exit));
        let validation = rable().arg("validate").arg(fixture(name)).output().unwrap();
        assert!(validation.status.success(), "{name}: {}", text(&validation));
        assert!(text(&validation).contains(bits), "{}", text(&validation));
        assert!(text(&validation).contains(&format!("MIR and native exit agree: {exit}")));
    }
}

#[test]
fn wrong_specializations_and_failed_generic_value_proofs_never_build() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("unadmitted");
    for (name, status) in [
        ("wrong_specialization.rb", "error"),
        ("wrong_pattern.rb", "error"),
        ("nested_outcome.rb", "error"),
        ("wrong_arity.rb", "error"),
        ("invalid_template.rb", "error"),
        ("private_import/main.rb", "error"),
        ("wrong_contract.rb", "refuted"),
        ("wrong_guard.rb", "refuted"),
    ] {
        let path = fixture(&format!("negative/{name}"));
        let verify = rable()
            .arg("verify")
            .arg(&path)
            .arg("--json")
            .output()
            .unwrap();
        assert_eq!(verify.status.code(), Some(1), "{name}: {}", text(&verify));
        let report = text(&verify);
        assert!(
            report.contains(&format!("\"status\":\"{status}\"")),
            "{name}: {report}"
        );
        if name == "nested_outcome.rb" {
            assert!(
                report.contains("cannot contain another enum in the bounded Copy layout"),
                "{name}: {report}"
            );
        }
        if status == "refuted" {
            assert!(
                report.contains("\"counterexample\":[{\"name\":"),
                "{name}: {report}"
            );
        }
        let build = rable()
            .arg("build")
            .arg(path)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(!build.status.success(), "{name}: {}", text(&build));
        assert!(!out.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn result_library_exports_closed_freestanding_entry() {
    let dir = tempfile::tempdir().unwrap();
    let object = dir.path().join("result_library.o");
    let build = rable()
        .arg("build-object")
        .arg(fixture("main.rb"))
        .args(["--entry", "main", "-o"])
        .arg(&object)
        .output()
        .unwrap();
    assert!(build.status.success(), "{}", text(&build));
    let bytes = fs::read(object).unwrap();
    assert_eq!(&bytes[..6], b"\x7fELF\x02\x01");
    assert_eq!(&bytes[16..20], &[1, 0, 62, 0]); // ET_REL, EM_X86_64.
}
