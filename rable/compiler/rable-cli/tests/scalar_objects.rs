use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn rable() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rable"))
}
fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/scalar-abi")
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
fn scalar_object_commands_require_exact_entry_and_destination() {
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("not-generated.o");
    for mode in ["build-scalar-object", "build-linear-scalar-object"] {
        let path = fixture("transport.rb");
        for args in [
            vec![],
            vec!["-o", output.to_str().unwrap()],
            vec!["--entry", "signed8"],
            vec!["--entry", "foo::signed8", "-o", output.to_str().unwrap()],
            vec!["--entry", "signed8", "-o", "not-an-object"],
            vec![
                "--entry",
                "signed8",
                "--entry",
                "signed16",
                "-o",
                output.to_str().unwrap(),
            ],
        ] {
            let o = rable().arg(mode).arg(&path).args(args).output().unwrap();
            assert_eq!(o.status.code(), Some(2), "{mode}: {}", text(&o));
            assert!(!output.exists());
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn scalar_object_is_distinct_from_closed_object_and_noclobber() {
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("scalar.o");
    let path = fixture("transport.rb");
    let build = || {
        rable()
            .arg("build-scalar-object")
            .arg(&path)
            .args(["--entry", "signed8", "-o"])
            .arg(&output)
            .output()
            .unwrap()
    };
    let o = build();
    assert!(o.status.success(), "{}", text(&o));
    let bytes = fs::read(&output).unwrap();
    assert_eq!(&bytes[..6], b"\x7fELF\x02\x01");
    assert_eq!(&bytes[16..20], &[1, 0, 62, 0]);
    assert!(
        bytes
            .windows(b"rable_entry_scalar".len())
            .any(|w| w == b"rable_entry_scalar")
    );
    fs::write(&output, b"preserve").unwrap();
    assert!(!build().status.success());
    assert_eq!(fs::read(&output).unwrap(), b"preserve");
    let closed = dir.path().join("closed.o");
    let old = rable()
        .arg("build-object")
        .arg(path)
        .args(["--entry", "signed8", "-o"])
        .arg(&closed)
        .output()
        .unwrap();
    assert!(!old.status.success(), "{}", text(&old));
    assert!(!closed.exists());
}

#[test]
fn scalar_abi_never_admits_unverified_or_unsupported_entries() {
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("denied.o");
    for name in [
        "conditional_precondition",
        "missing_total",
        "missing_verified",
        "array_param",
        "reference_param",
        "aggregate_result",
        "too_many",
        "generic_entry",
        "false_contract",
    ] {
        let path = fixture(&format!("negative/{name}.rb"));
        let verify = rable().arg("verify").arg(&path).output().unwrap();
        assert_eq!(
            verify.status.success(),
            name != "false_contract",
            "{name}: {}",
            text(&verify)
        );
        let build = rable()
            .arg("build-scalar-object")
            .arg(path)
            .args(["--entry", "entry", "-o"])
            .arg(&output)
            .output()
            .unwrap();
        assert_eq!(build.status.code(), Some(1), "{name}: {}", text(&build));
        assert!(!output.exists(), "{name}");
    }

    for name in ["missing", "__rable_module_10_arithmetic_8_saturate"] {
        let build = rable()
            .arg("build-scalar-object")
            .arg(fixture("transport.rb"))
            .args(["--entry", name, "-o"])
            .arg(&output)
            .output()
            .unwrap();
        assert_eq!(build.status.code(), Some(1), "{name}: {}", text(&build));
        assert!(!output.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn scalar_linear_mode_never_uses_ordinary_fallback() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("simple.rb");
    fs::write(
        &source,
        "#[verified] #[total] fn entry(x:i64)->i64 ensures {result==x} {return x;}",
    )
    .unwrap();
    let output = dir.path().join("certified.o");
    let linear = rable()
        .arg("build-linear-scalar-object")
        .arg(source)
        .args(["--entry", "entry", "-o"])
        .arg(&output)
        .output()
        .unwrap();
    assert!(linear.status.success(), "{}", text(&linear));
    assert!(output.exists());

    let source = fixture("negative/nonlinear_linear_mode.rb");
    let ordinary_output = dir.path().join("ordinary.o");
    let ordinary = rable()
        .arg("build-scalar-object")
        .arg(&source)
        .args(["--entry", "entry", "-o"])
        .arg(&ordinary_output)
        .output()
        .unwrap();
    assert!(ordinary.status.success(), "{}", text(&ordinary));
    let forbidden = dir.path().join("forbidden.o");
    let linear = rable()
        .arg("build-linear-scalar-object")
        .arg(source)
        .args(["--entry", "entry", "-o"])
        .arg(&forbidden)
        .output()
        .unwrap();
    assert_eq!(linear.status.code(), Some(1), "{}", text(&linear));
    assert!(text(&linear).contains("nonlinear"), "{}", text(&linear));
    assert!(!forbidden.exists());
}
