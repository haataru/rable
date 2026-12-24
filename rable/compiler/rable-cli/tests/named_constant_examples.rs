use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn rable() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rable"))
}
fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/named-capacity")
        .join(name)
}
fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

// Construct a literal-equivalent copy of the exact source project. Keep the
// parameter/local shadow named CAP in metadata.rb; only its type-position
// capacity refers to the module constant. No compiler code is reused here.
fn literal_project(directory: &Path) -> PathBuf {
    fs::create_dir_all(directory).unwrap();
    for file in ["main.rb", "types.rb", "queue.rb", "metadata.rb"] {
        let source = fs::read_to_string(fixture(file)).unwrap();
        let without_config = source
            .lines()
            .filter(|line| *line != "mod config;" && !line.starts_with("use crate::config::"))
            .collect::<Vec<_>>()
            .join("\n");
        let substituted = if file == "metadata.rb" {
            without_config
                .replace("[u16; CAP]", "[u16; 4]")
                .replace("RESERVED_MASK", "159")
                .replace("STATUS", "96")
                .replace("ENABLED", "true")
        } else {
            without_config.replace("CAP", "4").replace("LAST", "3")
        };
        fs::write(directory.join(file), substituted).unwrap();
    }
    directory.join("main.rb")
}

#[test]
fn named_capacities_forward_constants_and_shadowing_verify() {
    for name in [
        "main.rb",
        "shadow_quantifier.rb",
        "zero_field.rb",
        "max_field.rb",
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
fn named_and_literal_equivalents_match_full_native_model() {
    let dir = tempfile::tempdir().unwrap();
    let literal = literal_project(&dir.path().join("literal-source"));
    for (name, path, bits, exit) in [
        ("named", fixture("main.rb"), "0x000000000000002a", 42),
        ("literal", literal, "0x000000000000002a", 42),
        (
            "shadow",
            fixture("shadow_quantifier.rb"),
            "0x0000000000000003",
            3,
        ),
        ("zero", fixture("zero_field.rb"), "0x0000000000000001", 1),
        ("max", fixture("max_field.rb"), "0x000000000000ffff", 255),
    ] {
        let executable = dir.path().join(name);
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
fn constant_errors_and_shadowed_false_claim_never_build() {
    let dir = tempfile::tempdir().unwrap();
    let executable = dir.path().join("unadmitted");
    for (name, status) in [
        ("cycle.rb", "error"),
        ("dead_cycle.rb", "error"),
        ("bad_capacity_type.rb", "error"),
        ("oversized_capacity.rb", "error"),
        ("out_of_range.rb", "error"),
        ("overflow.rb", "error"),
        ("shift_count.rb", "error"),
        ("assign_constant.rb", "error"),
        ("private/main.rb", "error"),
        ("shadowed_claim.rb", "refuted"),
    ] {
        let path = fixture(&format!("negative/{name}"));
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
fn named_and_literal_queue_scalar_entries_share_native_c_observations() {
    let dir = tempfile::tempdir().unwrap();
    let literal = literal_project(&dir.path().join("literal-source"));
    for (name, source) in [("named", fixture("main.rb")), ("literal", literal)] {
        let object = dir.path().join(format!("{name}.o"));
        let build = rable()
            .arg("build-scalar-object")
            .arg(source)
            .args(["--entry", "exercise", "-o"])
            .arg(&object)
            .output()
            .unwrap();
        assert!(build.status.success(), "{name}: {}", text(&build));
        let bytes = fs::read(&object).unwrap();
        assert_eq!(&bytes[..6], b"\x7fELF\x02\x01");
        assert_eq!(&bytes[16..20], &[1, 0, 62, 0]);
        let executable = dir.path().join(name);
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
        assert!(link.status.success(), "{name}: {}", text(&link));
        let run = Command::new("timeout")
            .arg("5s")
            .arg(executable)
            .output()
            .unwrap();
        assert!(run.status.success(), "{name}: {}", text(&run));
    }
}
