//! Compile-only checks; never execute the generated ELF.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use std::{
    fs,
    os::unix::fs::PermissionsExt,
    path::Path,
    process::{Command, Output},
};

const COLLISION: &str =
    include_str!("../../rable-codegen/tests/fixtures/public_heap_map_collision.rb");
const RETRY: &str = include_str!("../../rable-codegen/tests/fixtures/public_heap_map_retry.rb");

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
        &["build", "main.rb", "--profile", "heap-map", "-o", "out"],
    )
}

#[test]
fn heap_map_cli_builds_two_custom_sources_without_execution() {
    for (source, status, histories) in [
        (COLLISION, 37, "2 full modeled allocation histories"),
        (RETRY, 11, "4 full modeled allocation histories"),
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
        assert!(report.contains("bounded heap-map profile"));
        assert!(report.contains(histories));
        assert!(report.contains(&format!("modeled ordinary exit {status}")));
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
fn heap_map_cli_refuses_unsupported_source_no_fallback_and_no_clobber() {
    let dir = tempfile::tempdir().unwrap();
    let main = dir.path().join("main.rb");
    let out = dir.path().join("out");
    for source in [
        COLLISION.replace("result==0 || result==37", "result==0"),
        COLLISION.replace("HashMap<u64,u64>", "HashMap<u64,u8>"),
        COLLISION.replace("map_drop(moved);", ""),
        COLLISION.replace("map_get(&moved,8)", "map_get(&readings,8)"),
        COLLISION.replace(
            "map_try_reserve(&mut readings,4)",
            "map_try_reserve(&mut readings,5)",
        ),
        COLLISION.replace("effects [Alloc]", "effects [Alloc, Io]"),
        format!("mod hidden;\n{COLLISION}"),
    ] {
        fs::write(&main, source).unwrap();
        assert!(!build(dir.path()).status.success());
        assert!(!out.exists());
    }
    fs::write(&main, COLLISION).unwrap();
    for args in [
        vec!["build", "main.rb", "--profile", "heap-map"],
        vec![
            "build",
            "main.rb",
            "--profile",
            "heap-map",
            "-o",
            "out",
            "--profile",
            "resource",
        ],
        vec!["build", "main.rb", "-o", "out"],
        vec![
            "build",
            "main.rb",
            "--profile",
            "typed-sequence",
            "-o",
            "out",
        ],
        vec!["build", "main.rb", "--profile", "heap-map", "-o", "main.rb"],
    ] {
        assert!(!cli(dir.path(), &args).status.success());
        assert!(!out.exists());
        assert_eq!(fs::read_to_string(&main).unwrap(), COLLISION);
    }
    std::os::unix::fs::symlink("missing", &out).unwrap();
    assert!(!build(dir.path()).status.success());
    assert!(fs::symlink_metadata(&out).unwrap().is_symlink());
}

const WIDE16: &str = include_str!("../../rable-codegen/tests/fixtures/public_heap_map_16.rb");
const WIDE64: &str = include_str!("../../rable-codegen/tests/fixtures/public_heap_map_64.rb");
const WIDE256: &str = include_str!("../../rable-codegen/tests/fixtures/public_heap_map_256.rb");
const WIDE4096: &str = include_str!("../../rable-codegen/tests/fixtures/public_heap_map_4096.rb");

#[test]
fn heap_map_cli_builds_custom_sparse4096_without_execution() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("main.rb"), WIDE4096).unwrap();
    let result = build(dir.path());
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let report = String::from_utf8_lossy(&result.stdout);
    assert!(report.contains("sparse max 16 operations and two positive reserve sites"));
    assert!(report.contains("selected tier 4096 slots; 4 full modeled allocation histories (maximum 2 positive reserve sites), 0 shorter complete and 3 shorter incomplete histories; modeled ordinary exit 89; modeled exits [0, 89]"));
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

#[test]
fn heap_map_cli_sparse4096_rejects_work_capacity_and_bad_source_without_execution() {
    use std::fmt::Write;
    let dir = tempfile::tempdir().unwrap();
    let main = dir.path().join("main.rb");
    let target = dir.path().join("out");
    let mut extra = String::new();
    for i in 0..8 {
        writeln!(extra, "let extra{i}:MapLookupResult=map_get(&table,4607);").unwrap();
    }
    extra.push_str("map_drop(table);");
    for source in [
        WIDE4096.replace("map_drop(table);", &extra),
        WIDE4096.replace(
            "map_drop(table);",
            "let third:MapReserveResult=map_try_reserve(&mut table,2); map_drop(table);",
        ),
        WIDE4096.replace("&mut table,4096", "&mut table,4095"),
        WIDE4096.replace("&mut table,4096", "&mut table,2048+2048"),
        WIDE4096.replace("HashMap<u64,u64>", "HashMap<u64,u8>"),
        WIDE4096.replace("result==0 || result==89", "result==0"),
    ] {
        fs::write(&main, source).unwrap();
        assert!(!build(dir.path()).status.success());
        assert!(!target.exists());
    }
    fs::write(&main, WIDE4096).unwrap();
    for profile in ["typed-sequence", "resource"] {
        assert!(
            !cli(
                dir.path(),
                &["build", "main.rb", "--profile", profile, "-o", "out"]
            )
            .status
            .success()
        );
        assert!(!target.exists());
    }
    std::os::unix::fs::symlink("missing", &target).unwrap();
    assert!(!build(dir.path()).status.success());
    assert!(fs::symlink_metadata(&target).unwrap().is_symlink());
}

#[test]
fn heap_map_cli_builds_custom_wider_tiers_without_execution() {
    for (source, cap, status, histories) in [
        (WIDE16, 16, 61, "2 full modeled allocation histories"),
        (WIDE64, 64, 107, "8 full modeled allocation histories"),
        (WIDE256, 256, 113, "4 full modeled allocation histories"),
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
        assert!(report.contains(&format!("selected tier {cap} slots")));
        assert!(report.contains(histories));
        assert!(report.contains(&format!("modeled ordinary exit {status}")));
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
fn heap_map_cli_wider_sources_reject_unsupported_capacity_and_no_fallback() {
    let dir = tempfile::tempdir().unwrap();
    let main = dir.path().join("main.rb");
    let target = dir.path().join("out");
    for source in [
        WIDE16.replace("result==0 || result==61", "result==0"),
        WIDE16.replace("&mut m,16", "&mut m,17"),
        WIDE16.replace("&mut m,16", "&mut m,8+8"),
        WIDE64.replace("&mut table,64", "&mut table,65"),
        WIDE64.replace("&mut table,64", "&mut table,18446744073709551615"),
        WIDE64.replace("HashMap<u64,u64>", "HashMap<u8,u64>"),
        WIDE64.replace("map_drop(table);", ""),
        WIDE256.replace("result==0 || result==113", "result==0"),
        WIDE256.replace("&mut measurements,128", "&mut measurements,129"),
        WIDE256.replace("&mut measurements,256", "&mut measurements,257"),
        WIDE256.replace("&mut measurements,256", "&mut measurements,128+128"),
        WIDE256.replace("HashMap<u64,u64>", "HashMap<u8,u64>"),
        WIDE256.replace("map_drop(result_map);", ""),
    ] {
        fs::write(&main, source).unwrap();
        assert!(!build(dir.path()).status.success());
        assert!(!target.exists());
    }
    for source in [WIDE64, WIDE256] {
        fs::write(&main, source).unwrap();
        for args in [
            vec!["build", "main.rb", "-o", "out"],
            vec![
                "build",
                "main.rb",
                "--profile",
                "typed-sequence",
                "-o",
                "out",
            ],
            vec!["build", "main.rb", "--profile", "resource", "-o", "out"],
            vec!["build", "main.rb", "--profile", "heap-map", "-o", "main.rb"],
        ] {
            assert!(!cli(dir.path(), &args).status.success());
            assert!(!target.exists());
            assert_eq!(fs::read_to_string(&main).unwrap(), source);
        }
    }
    std::os::unix::fs::symlink("missing", &target).unwrap();
    assert!(!build(dir.path()).status.success());
    assert!(fs::symlink_metadata(&target).unwrap().is_symlink());
}

const TYPED_STATUS: &str =
    include_str!("../../rable-codegen/tests/fixtures/public_typed_heap_map_status.rb");
const TYPED_PAYLOAD: &str =
    include_str!("../../rable-codegen/tests/fixtures/public_typed_heap_map_payload.rb");

#[test]
fn heap_map_cli_builds_custom_typed_sources_without_execution() {
    for (source, normal, full) in [(TYPED_STATUS, 1, 2), (TYPED_PAYLOAD, 91, 4)] {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join("main.rb"), source).unwrap();
        let result = build(dir.path());
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        let report = String::from_utf8_lossy(&result.stdout);
        assert!(report.contains("typed bool/u8/i16/u64 Copy keys/values"));
        assert!(report.contains("selected tier 8 slots"));
        assert!(report.contains(&format!("{full} full modeled allocation histories")));
        assert!(report.contains(&format!("modeled ordinary exit {normal}")));
        assert!(report.contains("the generated ELF was not executed"));
        let out = dir.path().join("out");
        let bytes = fs::read(&out).unwrap();
        assert!(bytes.starts_with(b"\x7fELF"));
        assert_eq!(
            fs::metadata(&out).unwrap().permissions().mode() & 0o7777,
            0o500
        );
        assert!(!build(dir.path()).status.success());
        assert_eq!(fs::read(&out).unwrap(), bytes);
    }
}

#[test]
fn heap_map_cli_rejects_typed_mixed_or_unsupported_sources_no_fallback() {
    let dir = tempfile::tempdir().unwrap();
    let main = dir.path().join("main.rb");
    let out = dir.path().join("out");
    for changed in [
        TYPED_STATUS.replace(
            "result==cast::<u64>(0) || result==cast::<u64>(1)",
            "result==cast::<u64>(0)",
        ),
        TYPED_STATUS.replace("MapPutResult<i16>", "MapPutResult"),
        TYPED_STATUS.replace("HashMap<bool,i16>", "HashMap<bool,u64>"),
        TYPED_STATUS.replace("&mut m,2", "&mut m,16"),
        TYPED_PAYLOAD.replace("map_drop(moved);", ""),
    ] {
        fs::write(&main, changed).unwrap();
        assert!(!build(dir.path()).status.success());
        assert!(!out.exists());
    }
    fs::write(&main, TYPED_PAYLOAD).unwrap();
    for args in [
        vec!["build", "main.rb", "-o", "out"],
        vec![
            "build",
            "main.rb",
            "--profile",
            "typed-sequence",
            "-o",
            "out",
        ],
        vec!["build", "main.rb", "--profile", "resource", "-o", "out"],
    ] {
        assert!(!cli(dir.path(), &args).status.success());
        assert!(!out.exists());
    }
    std::os::unix::fs::symlink("missing", &out).unwrap();
    assert!(!build(dir.path()).status.success());
    assert!(fs::symlink_metadata(&out).unwrap().is_symlink());
}
