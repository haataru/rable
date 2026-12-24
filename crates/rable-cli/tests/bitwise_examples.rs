use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn rable() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rable"))
}
fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/bitwise")
        .join(name)
}
fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

const POSITIVES: &[(&str, &str, i32)] = &[
    ("page_flags/main.rb", "0x00000000000000ca", 202),
    ("signed8.rb", "0xffffffffffffffff", 255),
    ("signed16.rb", "0xffffffffffff8000", 0),
    ("signed32.rb", "0xfffffffffffffffe", 254),
    ("signed64.rb", "0x8000000000000000", 0),
    ("unsigned8.rb", "0x00000000000000ff", 255),
    ("unsigned16.rb", "0x000000000000ffff", 255),
    ("unsigned32.rb", "0x0000000080000000", 0),
    ("unsigned64.rb", "0xffffffffffffffff", 255),
    ("precedence_snapshot.rb", "0x000000000000000b", 11),
];

#[test]
fn bitwise_metadata_and_all_width_extremes_verify() {
    for &(name, _, _) in POSITIVES {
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
fn bitwise_words_match_native_and_full_decoded_model() {
    let dir = tempfile::tempdir().unwrap();
    for (i, &(name, bits, exit)) in POSITIVES.iter().enumerate() {
        let path = fixture(name);
        let executable = dir.path().join(format!("case-{i}"));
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
fn invalid_shifts_mismatches_and_false_word_properties_never_build() {
    let dir = tempfile::tempdir().unwrap();
    let executable = dir.path().join("unadmitted");
    for (name, status, witness) in [
        ("count_width", Some("refuted"), Some(("count", "8"))),
        (
            "huge_count",
            Some("refuted"),
            Some(("count", "18446744073709551615")),
        ),
        ("negative_count", None, None),
        ("wrong_count_type", Some("error"), None),
        ("mixed_width", Some("error"), None),
        ("mixed_signedness", Some("error"), None),
        ("bool_operand", Some("error"), None),
        ("false_bit_contract", Some("refuted"), Some(("x", "0"))),
        (
            "unrepresentable_spec_operand",
            Some("refuted"),
            Some(("x", "255")),
        ),
        ("invalid_spec_shift", Some("refuted"), None),
        ("ordinary_overflow", Some("refuted"), None),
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
        if let Some(status) = status {
            assert!(
                report.contains(&format!("\"status\":\"{status}\",\"admitted\":false")),
                "{name}: {report}"
            );
        } else {
            assert!(report.contains("\"admitted\":false"), "{name}: {report}");
        }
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
fn independent_linear_certificate_never_falls_back_to_bitvectors() {
    let dir = tempfile::tempdir().unwrap();
    let source = fixture("linear_unsupported.rb");
    let ordinary = rable().arg("verify").arg(&source).output().unwrap();
    assert!(ordinary.status.success(), "{}", text(&ordinary));
    let normal = dir.path().join("normal.o");
    let build = rable()
        .arg("build-scalar-object")
        .arg(&source)
        .args(["--entry", "entry", "-o"])
        .arg(&normal)
        .output()
        .unwrap();
    assert!(build.status.success(), "{}", text(&build));
    let rejected = dir.path().join("rejected.o");
    let linear = rable()
        .arg("build-linear-scalar-object")
        .arg(&source)
        .args(["--entry", "entry", "-o"])
        .arg(&rejected)
        .output()
        .unwrap();
    assert_eq!(linear.status.code(), Some(1), "{}", text(&linear));
    assert!(!rejected.exists());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn native_c_exhausts_all_256_canonical_metadata_words() {
    let dir = tempfile::tempdir().unwrap();
    let object = dir.path().join("flags.o");
    let build = rable()
        .arg("build-scalar-object")
        .arg(fixture("page_flags/main.rb"))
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
        .arg(fixture("page_flags/hosted.c"))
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
