//! Original heap-map profile with explicit own O0. Compiler invocations only;
//! the generated ELF is inspected as data and never executed.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{
    fs,
    os::unix::fs::{MetadataExt, symlink},
    path::Path,
    process::{Command, Output},
};

const COLLISION: &str =
    include_str!("../../rable-codegen/tests/fixtures/public_heap_map_collision.rb");
const WIDE4096: &str = include_str!("../../rable-codegen/tests/fixtures/public_heap_map_4096.rb");
const TYPED_STATUS: &str =
    include_str!("../../rable-codegen/tests/fixtures/public_typed_heap_map_status.rb");
const TYPED_PAYLOAD: &str =
    include_str!("../../rable-codegen/tests/fixtures/public_typed_heap_map_payload.rb");

fn cli(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap()
}
fn own(dir: &Path, source: &str, output: &str) -> Output {
    cli(
        dir,
        &[
            "build",
            source,
            "--backend",
            "own-o0",
            "--profile",
            "heap-map",
            "-o",
            output,
        ],
    )
}
fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}
fn no_staging(dir: &Path) {
    assert!(fs::read_dir(dir).unwrap().all(|e| {
        !e.unwrap()
            .file_name()
            .to_string_lossy()
            .starts_with(".rable-own-o0-")
    }));
}

#[test]
fn own_heap_map_profile_exact_paired_backend_syntax_no_launch() {
    let dir = tempfile::tempdir().unwrap();
    for args in [
        &[
            "build",
            "main.rb",
            "--backend",
            "own-o0",
            "--profile",
            "heap-map",
            "--o0-route",
            "typed-map8",
            "-o",
            "out",
        ][..],
        &[
            "build",
            "main.rb",
            "--backend",
            "own-o0",
            "--profile",
            "heap-map",
        ][..],
        &[
            "run",
            "main.rb",
            "--backend",
            "own-o0",
            "--profile",
            "heap-map",
        ][..],
        &[
            "build",
            "main.rb",
            "--backend",
            "own-o0",
            "--profile",
            "heap-map",
            "--profile",
            "heap-set",
            "-o",
            "out",
        ][..],
    ] {
        let result = cli(dir.path(), args);
        assert_eq!(result.status.code(), Some(2), "{}", stderr(&result));
        assert!(result.stdout.is_empty());
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[test]
fn own_heap_map_profile_original_source_proof_destination_rejections_no_launch() {
    let dir = tempfile::tempdir().unwrap();
    let main = dir.path().join("main.rb");
    let out = dir.path().join("out");
    for bad in [
        COLLISION.replace("result==0 || result==37", "result==0"),
        COLLISION.replace("map_drop(moved);", ""),
        COLLISION.replace(
            "map_try_reserve(&mut readings,4)",
            "map_try_reserve(&mut readings,5)",
        ),
        TYPED_STATUS.replace("MapPutResult<i16>", "MapPutResult"),
        TYPED_STATUS.replace("&mut m,2", "&mut m,16"),
        TYPED_PAYLOAD.replace("map_drop(moved);", ""),
        WIDE4096.replace("&mut table,4096", "&mut table,4095"),
        WIDE4096.replace(
            "map_drop(table);",
            "let third:MapReserveResult=map_try_reserve(&mut table,2); map_drop(table);",
        ),
        format!("mod hidden;\n{COLLISION}"),
        include_str!("../../rable-codegen/src/heap_map_gate_fixtures/set_i16_bool_collision.rb")
            .into(),
        "#[verified] fn main()->u8 ensures{true}{return 42;}".into(),
    ] {
        fs::write(&main, &bad).unwrap();
        let result = own(dir.path(), "main.rb", "out");
        assert_eq!(result.status.code(), Some(1), "{}", stderr(&result));
        assert!(!stderr(&result).contains("profile unavailable"));
        assert!(result.stdout.is_empty());
        assert!(!out.exists());
        assert_eq!(fs::read_to_string(&main).unwrap(), bad);
    }
    fs::write(
        &main,
        COLLISION.replace("result==0 || result==37", "result==0"),
    )
    .unwrap();
    let result = own(dir.path(), "main.rb", "missing/child");
    assert_eq!(result.status.code(), Some(1));
    // Canonical destination failure precedes the otherwise invalid contract.
    assert!(stderr(&result).contains("output directory:"));
    assert!(!dir.path().join("missing").exists());
    fs::write(&main, COLLISION).unwrap();
    fs::write(&out, b"keep original bytes").unwrap();
    let before = fs::symlink_metadata(&out).unwrap();
    let dangling = dir.path().join("dangling");
    symlink("absent", &dangling).unwrap();
    for output in ["out", "dangling", "main.rb"] {
        let result = own(dir.path(), "missing.rb", output);
        assert_eq!(result.status.code(), Some(1));
        assert!(stderr(&result).contains("output already exists"));
    }
    let after = fs::symlink_metadata(&out).unwrap();
    assert_eq!(
        (before.dev(), before.ino(), before.mode()),
        (after.dev(), after.ino(), after.mode())
    );
    assert_eq!(fs::read(&out).unwrap(), b"keep original bytes");
    assert_eq!(fs::read_link(&dangling).unwrap(), Path::new("absent"));
    assert_eq!(fs::read_to_string(&main).unwrap(), COLLISION);
    no_staging(dir.path());
}

#[cfg(not(feature = "own-o0-heap-map-profile-experimental"))]
#[test]
fn own_heap_map_profile_disabled_after_original_classification_no_fallback_no_launch() {
    let dir = tempfile::tempdir().unwrap();
    for source in [COLLISION, TYPED_PAYLOAD, WIDE4096] {
        fs::write(dir.path().join("main.rb"), source).unwrap();
        let result = own(dir.path(), "main.rb", "out");
        assert_eq!(result.status.code(), Some(1), "{}", stderr(&result));
        assert!(stderr(&result).contains("own O0 heap-map profile unavailable"));
        assert!(stderr(&result).contains("no backend fallback"));
        assert!(!dir.path().join("out").exists());
    }
    no_staging(dir.path());
}

#[cfg(feature = "own-o0-heap-map-profile-experimental")]
fn check_profile(
    source: &str,
    typed: bool,
    tier: usize,
    k: usize,
    normal: u8,
    short_complete: Option<usize>,
) {
    let dir = tempfile::tempdir().unwrap();
    let main = dir.path().join("main.rb");
    // A changed source, not a byte-equal fixed fixture dispatch table.
    let source = format!("{source}\n");
    fs::write(&main, &source).unwrap();
    let result = own(dir.path(), "main.rb", "out");
    assert_eq!(result.status.code(), Some(0), "{}", stderr(&result));
    assert!(result.stderr.is_empty());
    let report = String::from_utf8_lossy(&result.stdout);
    assert!(report.contains("bounded heap-map profile"));
    assert!(report.contains(&format!("selected tier {tier} slots; {} full modeled allocation histories (maximum {k} positive reserve sites)", 1usize << k)));
    assert_eq!(
        report.contains("typed bool/u8/i16/u64 Copy keys/values"),
        typed
    );
    assert_eq!(
        report.contains("sparse max 16 operations and two positive reserve sites"),
        tier == 4096
    );
    assert!(report.contains(&format!("modeled ordinary exit {normal}")));
    assert!(report.contains("the generated ELF was not executed"));
    if let Some(short) = short_complete {
        assert!(report.contains(&format!(
            ", {short} shorter complete and {} shorter incomplete histories",
            (1usize << k) - 1 - short
        )));
    }
    let out = dir.path().join("out");
    let bytes = fs::read(&out).unwrap();
    assert!(bytes.starts_with(b"\x7fELF"));
    let before = fs::symlink_metadata(&out).unwrap();
    assert_eq!(before.mode() & 0o7777, 0o500);
    let rejected = own(dir.path(), "main.rb", "out");
    assert!(!rejected.status.success());
    assert!(stderr(&rejected).contains("output already exists"));
    let after = fs::symlink_metadata(&out).unwrap();
    assert_eq!(
        (before.dev(), before.ino(), before.mode()),
        (after.dev(), after.ino(), after.mode())
    );
    assert_eq!(fs::read(&out).unwrap(), bytes);
    assert_eq!(fs::read_to_string(&main).unwrap(), source);
    #[cfg(feature = "legacy-cranelift")]
    {
        fs::rename(&out, dir.path().join("own")).unwrap();
        let legacy = cli(
            dir.path(),
            &["build", "main.rb", "--profile", "heap-map", "-o", "out"],
        );
        assert_eq!(legacy.status.code(), Some(0), "{}", stderr(&legacy));
        assert_eq!(legacy.stdout, result.stdout);
        assert_eq!(fs::symlink_metadata(&out).unwrap().mode() & 0o7777, 0o500);
    }
    no_staging(dir.path());
}

#[cfg(feature = "own-o0-heap-map-profile-experimental")]
#[test]
fn own_heap_map_profile_all_five_legacy_tiers_exact_report_and_mode_no_launch() {
    for (source, tier, k, normal, shorter) in [
        (COLLISION, 8, 1, 37, None),
        (
            include_str!("../../rable-codegen/tests/fixtures/public_heap_map_16.rb"),
            16,
            1,
            61,
            None,
        ),
        (
            include_str!("../../rable-codegen/tests/fixtures/public_heap_map_64.rb"),
            64,
            3,
            107,
            None,
        ),
        (
            include_str!("../../rable-codegen/tests/fixtures/public_heap_map_256.rb"),
            256,
            2,
            113,
            None,
        ),
        (WIDE4096, 4096, 2, 89, Some(0)),
        (
            include_str!("../../rable-codegen/src/heap_map_gate_fixtures/zero_and_noop.rb"),
            8,
            2,
            0,
            Some(1),
        ),
    ] {
        check_profile(source, false, tier, k, normal, shorter);
    }
}

#[cfg(feature = "own-o0-heap-map-profile-experimental")]
#[test]
fn own_heap_map_profile_distinct_typed_report_and_mode_no_launch() {
    check_profile(TYPED_STATUS, true, 8, 1, 1, Some(0));
    check_profile(TYPED_PAYLOAD, true, 8, 2, 91, None);
}
