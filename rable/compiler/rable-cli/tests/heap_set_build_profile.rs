//! Compile-only public Set profile checks; never execute generated ELF.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use std::{
    fs,
    os::unix::fs::PermissionsExt,
    path::Path,
    process::{Command, Output},
};
const STATUS: &str = include_str!("../../rable-codegen/tests/fixtures/public_heap_set_status.rb");
const PRESENCE: &str =
    include_str!("../../rable-codegen/tests/fixtures/public_heap_set_presence.rb");
fn cli(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap()
}
fn build(dir: &Path) -> Output {
    cli(
        dir,
        &["build", "main.rb", "--profile", "heap-set", "-o", "out"],
    )
}

#[test]
fn heap_set_cli_builds_custom_typed_sources_without_execution() {
    for (source, full, short) in [
        (STATUS, 4, "1 shorter complete and 2 shorter incomplete"),
        (PRESENCE, 2, "0 shorter complete and 1 shorter incomplete"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join("main.rb"), source).unwrap();
        let result = build(dir.path());
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        let report = String::from_utf8_lossy(&result.stdout);
        assert!(report.contains("bounded heap-set profile; bool/u8/i16/u64 Copy keys"));
        assert!(report.contains("selected tier 8 slots"));
        assert!(report.contains(&format!("{full} full modeled allocation histories")));
        assert!(report.contains(short));
        assert!(report.contains("modeled ordinary exit 1"));
        assert!(report.contains("the generated ELF was not executed"));
        let target = dir.path().join("out");
        let bytes = fs::read(&target).unwrap();
        assert!(bytes.starts_with(b"\x7fELF"));
        assert_eq!(
            fs::metadata(&target).unwrap().permissions().mode() & 0o7777,
            0o500
        );
        assert!(!build(dir.path()).status.success());
        assert_eq!(fs::read(&target).unwrap(), bytes);
    }
}

#[test]
fn heap_set_cli_rejects_invalid_mixed_old_profiles_and_no_clobber() {
    let dir = tempfile::tempdir().unwrap();
    let main = dir.path().join("main.rb");
    let target = dir.path().join("out");
    for source in [
        STATUS.replace(
            "result==cast::<u64>(1) || result==cast::<u64>(2)",
            "result==cast::<u64>(1)",
        ),
        STATUS.replace("HashSet<u8>", "HashSet<i16>"),
        STATUS.replace("HashSet<u8>", "HashMap<u8,u8>"),
        STATUS.replace("&mut ids,4", "&mut ids,16"),
        STATUS.replace("set_drop(ids);", ""),
        PRESENCE.replace("return removed.removed;", "return removed.value;"),
    ] {
        fs::write(&main, source).unwrap();
        assert!(!build(dir.path()).status.success());
        assert!(!target.exists());
    }
    fs::write(&main, STATUS).unwrap();
    for args in [
        vec!["build", "main.rb", "--profile", "heap-set"],
        vec!["build", "main.rb", "-o", "out"],
        vec!["build", "main.rb", "--profile", "heap-map", "-o", "out"],
        vec!["build", "main.rb", "--profile", "resource", "-o", "out"],
        vec!["build", "main.rb", "--profile", "heap-set", "-o", "main.rb"],
        vec![
            "build",
            "main.rb",
            "--profile",
            "heap-set",
            "--profile",
            "heap-map",
            "-o",
            "out",
        ],
    ] {
        assert!(!cli(dir.path(), &args).status.success());
        assert!(!target.exists());
        assert_eq!(fs::read_to_string(&main).unwrap(), STATUS);
    }
    std::os::unix::fs::symlink("missing", &target).unwrap();
    assert!(!build(dir.path()).status.success());
    assert!(fs::symlink_metadata(&target).unwrap().is_symlink());
}
