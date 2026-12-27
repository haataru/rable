//! Public file-fold builds only the compiler-owned file driver with a
//! verified ordinary source transition. These tests run only the compiler,
//! never any generated executable.
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const SOURCE: &str = include_str!("../../../examples/bounded-file-fold/main.rb");

fn run(cwd: &Path, command: &str, source: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .current_dir(cwd)
        .arg(command)
        .arg(source)
        .args(args)
        .output()
        .unwrap()
}
fn text(o: &Output) -> String {
    format!(
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}
fn profile(cwd: &Path, source: &Path, output: &Path) -> Output {
    run(
        cwd,
        "build",
        source,
        &["--profile", "file-fold", "-o", output.to_str().unwrap()],
    )
}
fn reject(o: &Output, fragment: &str) {
    assert!(!o.status.success(), "{}", text(o));
    assert!(o.stdout.is_empty(), "{}", text(o));
    assert!(
        String::from_utf8_lossy(&o.stderr).contains(fragment),
        "{}",
        text(o)
    );
}
#[test]
fn file_fold_requires_explicit_build_profile_and_output() {
    let d = tempfile::tempdir().unwrap();
    let source = d.path().join("not-read.rb");
    let out = d.path().join("not-created");
    let o = out.to_str().unwrap();
    for args in [
        vec!["--profile", "file-fold"],
        vec!["--profile=file-fold", "-o", o],
        vec!["--profile", "file-fold", "-o", ""],
        vec![
            "--profile",
            "file-fold",
            "-o",
            o,
            "--profile",
            "file-prefix",
        ],
        vec!["--profile", "file-fold", "-o", o, "--input", "input.txt"],
        vec!["--profile", "file-fold", "-o", o, "--limit", "17"],
    ] {
        let r = run(d.path(), "build", &source, &args);
        assert_eq!(r.status.code(), Some(2), "{}", text(&r));
        assert!(!out.exists());
    }
    let r = run(d.path(), "verify", &source, &["--profile", "file-fold"]);
    assert_eq!(r.status.code(), Some(2));
    reject(&r, "--profile is supported only by build");
}
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
#[test]
fn file_fold_unsupported_host_refuses_before_reading_source() {
    let d = tempfile::tempdir().unwrap();
    let source = d.path().join("missing.rb");
    let out = d.path().join("out");
    reject(&profile(d.path(), &source, &out), "requires Linux x86-64");
    assert!(!out.exists());
}
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn file_fold_profile_builds_without_generated_child_or_runtime_input_access() {
    use std::os::unix::fs::PermissionsExt;
    let d = tempfile::tempdir().unwrap();
    let source = d.path().join("fold.rb");
    let out = d.path().join("out");
    fs::write(&source, SOURCE).unwrap();
    let input = d.path().join("input.txt");
    let nonexistent = d.path().join("intentionally absent");
    std::os::unix::fs::symlink(&nonexistent, &input).unwrap();
    let r = profile(d.path(), &source, &out);
    assert!(r.status.success(), "{}", text(&r));
    let msg = String::from_utf8_lossy(&r.stdout);
    for marker in [
        "file-fold profile",
        "capacity 4096 bytes",
        "complete modeled representative cases",
        "2 negative checks",
        "finite sampled translation validation",
        "No generated process or runtime input access",
    ] {
        assert!(msg.contains(marker), "{marker}: {}", text(&r));
    }
    assert!(r.stderr.is_empty(), "{}", text(&r));
    let bytes = fs::read(&out).unwrap();
    assert!(bytes.starts_with(b"\x7fELF"));
    assert_eq!(
        fs::symlink_metadata(&out).unwrap().permissions().mode() & 0o7777,
        0o500
    );
    assert_eq!(fs::read_link(&input).unwrap(), nonexistent);
    assert!(!nonexistent.exists());
    reject(&profile(d.path(), &source, &out), "output already exists");
    assert_eq!(fs::read(&out).unwrap(), bytes);
    reject(
        &profile(d.path(), &source, &input),
        "must differ from fixed runtime input",
    );
    assert_eq!(fs::read_link(&input).unwrap(), nonexistent);
}
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn file_fold_profile_rejects_bad_source_contracts_and_directives_before_output() {
    let d = tempfile::tempdir().unwrap();
    let source = d.path().join("fold.rb");
    let out = d.path().join("out");
    // Make an ordinary well-typed but false finish postcondition.
    let bad = SOURCE.replace(
        "ensures{result<=127}\n{\n    return cast::<u8>(last.check);",
        "ensures{result==128}\n{\n    return cast::<u8>(last.check);",
    );
    assert_ne!(bad, SOURCE);
    fs::write(&source, &bad).unwrap();
    let r = profile(d.path(), &source, &out);
    reject(&r, "file-fold ordinary proof did not complete");
    assert!(String::from_utf8_lossy(&r.stderr).contains("Refuted"));
    assert!(!out.exists());
    let bad = format!("{SOURCE}\n#[verified] #[total] fn main()->u8{{return 0;}}");
    fs::write(&source, bad).unwrap();
    reject(&profile(d.path(), &source, &out), "file-fold");
    assert!(!out.exists());
    let bad = format!("mod absent;\n{SOURCE}");
    fs::write(&source, bad).unwrap();
    reject(
        &profile(d.path(), &source, &out),
        "without modules, imports or methods",
    );
    assert!(!out.exists());
    assert!(!d.path().join("absent.rb").exists());
    fs::write(&source, SOURCE).unwrap();
    let input = d.path().join("input.txt");
    fs::write(&input, SOURCE).unwrap();
    reject(&profile(d.path(), &input, &out), "standalone .rb source");
    let linked = d.path().join("linked.rb");
    std::os::unix::fs::symlink(&input, &linked).unwrap();
    reject(
        &profile(d.path(), &linked, &out),
        "source may not be a symlink",
    );
    assert_eq!(fs::read_to_string(&input).unwrap(), SOURCE);
    assert!(!out.exists());
    std::os::unix::fs::symlink(d.path().join("missing-output"), &out).unwrap();
    reject(&profile(d.path(), &source, &out), "output already exists");
    assert!(fs::symlink_metadata(&out).unwrap().file_type().is_symlink());
    assert!(!d.path().join("missing-output").exists());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const REPORT_SOURCE: &str = include_str!("../../../examples/bounded-file-report/main.rb");
fn report_profile(cwd: &Path, source: &Path, output: &Path) -> Output {
    run(
        cwd,
        "build",
        source,
        &["--profile", "file-report", "-o", output.to_str().unwrap()],
    )
}
#[test]
fn file_report_requires_explicit_build_and_output() {
    let d = tempfile::tempdir().unwrap();
    let src = d.path().join("unread.rb");
    let out = d.path().join("out");
    let o = out.to_str().unwrap();
    for args in [
        vec!["--profile", "file-report"],
        vec!["--profile=file-report", "-o", o],
        vec!["--profile", "file-report", "-o", o, "--input", "input.txt"],
        vec!["--profile", "file-report", "-o", o, "--limit", "17"],
        vec![
            "--profile",
            "file-report",
            "-o",
            o,
            "--profile",
            "file-fold",
        ],
    ] {
        let r = run(d.path(), "build", &src, &args);
        assert_eq!(r.status.code(), Some(2), "{}", text(&r));
        assert!(!out.exists());
    }
    reject(
        &run(d.path(), "verify", &src, &["--profile", "file-report"]),
        "--profile is supported only by build",
    );
}
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
#[test]
fn file_report_unsupported_host_refuses_before_reading_source() {
    let d = tempfile::tempdir().unwrap();
    reject(
        &report_profile(
            d.path(),
            &d.path().join("missing.rb"),
            &d.path().join("out"),
        ),
        "requires Linux x86-64",
    );
}
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn file_report_profile_builds_without_generated_child_or_runtime_input_access() {
    use std::os::unix::fs::PermissionsExt;
    let d = tempfile::tempdir().unwrap();
    let src = d.path().join("report.rb");
    let out = d.path().join("out");
    let input = d.path().join("input.txt");
    let missing = d.path().join("untouched");
    std::os::unix::fs::symlink(&missing, &input).unwrap();
    fs::write(&src, REPORT_SOURCE).unwrap();
    let r = report_profile(d.path(), &src, &out);
    assert!(r.status.success(), "{}", text(&r));
    let msg = String::from_utf8_lossy(&r.stdout);
    for marker in [
        "file-report profile",
        "capacity 4096 bytes",
        "26 output failure cases",
        "3 negative checks",
        "maximum sampled output 13 bytes",
        "finite sampled translation validation",
        "No generated process or runtime input access",
    ] {
        assert!(msg.contains(marker), "{marker}: {}", text(&r));
    }
    assert!(r.stderr.is_empty(), "{}", text(&r));
    let bytes = fs::read(&out).unwrap();
    assert!(bytes.starts_with(b"ELF"));
    assert_eq!(
        fs::symlink_metadata(&out).unwrap().permissions().mode() & 0o7777,
        0o500
    );
    assert_eq!(fs::read_link(&input).unwrap(), missing);
    assert!(!missing.exists());
    reject(&report_profile(d.path(), &src, &out), "already exists");
    reject(
        &report_profile(d.path(), &src, &input),
        "must differ from fixed runtime input",
    );
    assert_eq!(fs::read(&out).unwrap(), bytes);
}
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn file_report_rejects_bad_contracts_source_and_existing_paths_before_output() {
    let d = tempfile::tempdir().unwrap();
    let src = d.path().join("report.rb");
    let out = d.path().join("out");
    let bad = REPORT_SOURCE.replace("used:13", "used:17");
    assert_ne!(bad, REPORT_SOURCE);
    fs::write(&src, bad).unwrap();
    reject(
        &report_profile(d.path(), &src, &out),
        "file-report ordinary proof did not complete",
    );
    assert!(!out.exists());
    fs::write(&src, SOURCE).unwrap();
    reject(&report_profile(d.path(), &src, &out), "file-report");
    assert!(!out.exists());
    fs::write(&src, format!("mod absent;\n{REPORT_SOURCE}")).unwrap();
    reject(
        &report_profile(d.path(), &src, &out),
        "without modules, imports or methods",
    );
    assert!(!out.exists());
    fs::write(&src, REPORT_SOURCE).unwrap();
    let input = d.path().join("input.txt");
    fs::write(&input, REPORT_SOURCE).unwrap();
    reject(
        &report_profile(d.path(), &input, &out),
        "standalone .rb source",
    );
    let link = d.path().join("link.rb");
    std::os::unix::fs::symlink(&input, &link).unwrap();
    reject(
        &report_profile(d.path(), &link, &out),
        "source may not be a symlink",
    );
    let target = d.path().join("absent-output");
    std::os::unix::fs::symlink(&target, &out).unwrap();
    reject(&report_profile(d.path(), &src, &out), "already exists");
    assert_eq!(fs::read_link(&out).unwrap(), target);
    assert!(!target.exists());
}
