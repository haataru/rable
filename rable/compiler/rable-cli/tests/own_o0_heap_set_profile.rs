//! Explicit original heap-set profile with an independently modeled own
//! producer. Invokes only the compiler and pinned tools, no generated ELF.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};
const STATUS: &str = include_str!("../../rable-codegen/tests/fixtures/public_heap_set_status.rb");
fn cli(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap()
}
fn own(dir: &Path, input: &str, output: &str) -> Output {
    cli(
        dir,
        &[
            "build",
            input,
            "--backend",
            "own-o0",
            "--profile",
            "heap-set",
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
fn heap_set_profile_backend_flags_do_not_admit_mixed_or_ordinary_route() {
    let dir = tempfile::tempdir().unwrap();
    for args in [
        &[
            "build",
            "source.rb",
            "--backend",
            "own-o0",
            "--profile",
            "heap-set",
            "--o0-route",
            "typed-set8",
            "-o",
            "out",
        ][..],
        &[
            "build",
            "source.rb",
            "--backend",
            "own-o0",
            "--profile",
            "heap-set",
        ][..],
        &["build", "source.rb", "--backend", "own-o0", "-o", "out"][..],
        &[
            "run",
            "source.rb",
            "--backend",
            "own-o0",
            "--profile",
            "heap-set",
        ][..],
    ] {
        let out = cli(dir.path(), args);
        assert_eq!(out.status.code(), Some(2), "{}", stderr(&out));
        assert!(out.stdout.is_empty());
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[cfg(not(feature = "own-o0-typed-set-experimental"))]
#[test]
fn own_heap_set_profile_without_feature_preserves_original_preflight_and_proof_before_unavailable()
{
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("source.rb"), STATUS).unwrap();
    let invalid = STATUS.replace(
        "result==cast::<u64>(1) || result==cast::<u64>(2)",
        "result==cast::<u64>(1)",
    );
    fs::write(dir.path().join("false.rb"), invalid).unwrap();
    let out = own(dir.path(), "false.rb", "out");
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    assert!(stderr(&out).contains("set proof"));
    assert!(!stderr(&out).contains("profile unavailable"));
    let out = own(dir.path(), "source.rb", "out");
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    assert!(stderr(&out).contains("own O0 heap-set profile unavailable"));
    assert!(stderr(&out).contains("no backend fallback"));
    let out = own(dir.path(), "false.rb", "missing/out");
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    assert!(stderr(&out).contains("output directory:"));
    assert!(!stderr(&out).contains("set proof"));
    assert!(!dir.path().join("out").exists());
    no_staging(dir.path());
}

#[cfg(feature = "own-o0-typed-set-experimental")]
mod enabled {
    use super::*;
    use rable_codegen::{OwnO0HeapObjectRoute, compile_experimental_own_typed_heap_set_linked};
    use rable_logic::heap_map_proof::verify_set;
    use std::os::unix::fs::{MetadataExt, symlink};
    const PRESENCE: &str =
        include_str!("../../rable-codegen/tests/fixtures/public_heap_set_presence.rb");
    const COLLISION: &str =
        include_str!("../../rable-codegen/src/heap_map_gate_fixtures/set_i16_bool_collision.rb");
    const REFILL: &str =
        include_str!("../../rable-codegen/src/heap_map_gate_fixtures/set_u8_u64_refill.rb");
    const TYPED_MAP: &str =
        include_str!("../../rable-codegen/tests/fixtures/public_typed_heap_map_status.rb");
    const WIDE_MAP: &str =
        include_str!("../../rable-codegen/tests/fixtures/public_heap_map_4096.rb");

    #[test]
    fn own_heap_set_original_profile_exact_image_report_mode_and_collision_history_parity() {
        let signed = STATUS
            .replace("HashSet<u8>", "HashSet<i16>")
            .replace("cast::<u8>(255)", "cast::<i16>(-32768)");
        let changed = signed.replace("-32768", "-32767");
        let mut images = Vec::new();
        for source in [
            signed.as_str(),
            changed.as_str(),
            PRESENCE,
            COLLISION,
            REFILL,
        ] {
            let root = tempfile::tempdir().unwrap();
            let dir = root.path().join("own");
            fs::create_dir(&dir).unwrap();
            fs::write(dir.join("source.rb"), source).unwrap();
            let proof = verify_set(source).unwrap();
            let artifact = compile_experimental_own_typed_heap_set_linked(
                &proof,
                OwnO0HeapObjectRoute::TypedSet,
            )
            .unwrap();
            let out = own(&dir, "source.rb", "out");
            assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
            assert!(out.stderr.is_empty());
            let report = artifact.report();
            let (f, c, m) = report.history_counts();
            let exits = report
                .checked_statuses()
                .iter()
                .copied()
                .collect::<Vec<_>>();
            let expected = format!(
                "built out: bounded heap-set profile; bool/u8/i16/u64 Copy keys, capacities 0/2/4/8; selected tier 8 slots; {f} full modeled allocation histories (maximum {} positive reserve sites), {c} shorter complete and {m} shorter incomplete histories; modeled ordinary exit {}; modeled exits {exits:?}\nExact finite source/reference/decoded image validation; the generated ELF was not executed during compilation. Duplicate insertion is read-only. Not arbitrary heap, generic HashSet, or OS/allocator refinement.\n",
                report.reserve_bound(),
                report.normal_status()
            );
            assert_eq!(out.stdout, expected.as_bytes());
            let path = dir.join("out");
            let meta = fs::symlink_metadata(&path).unwrap();
            assert_eq!(meta.mode() & 0o7777, 0o500);
            assert_eq!(meta.nlink(), 1);
            assert!(meta.is_file());
            let bytes = fs::read(&path).unwrap();
            assert_eq!(bytes, artifact.bytes());
            images.push(bytes.clone());
            let denied = own(&dir, "source.rb", "out");
            assert_eq!(denied.status.code(), Some(1), "{}", stderr(&denied));
            assert!(stderr(&denied).contains("output already exists"));
            assert_eq!(fs::read(&path).unwrap(), bytes);
            let now = fs::symlink_metadata(&path).unwrap();
            assert_eq!(
                (now.dev(), now.ino(), now.mode()),
                (meta.dev(), meta.ino(), meta.mode())
            );
            no_staging(&dir);
            let old = root.path().join("legacy");
            fs::create_dir(&old).unwrap();
            fs::write(old.join("source.rb"), source).unwrap();
            let legacy = cli(
                &old,
                &["build", "source.rb", "--profile", "heap-set", "-o", "out"],
            );
            if cfg!(feature = "legacy-cranelift") {
                assert_eq!(legacy.status.code(), Some(0), "{}", stderr(&legacy));
                assert_eq!(legacy.stdout, out.stdout);
                assert_eq!(
                    fs::symlink_metadata(old.join("out")).unwrap().mode() & 0o7777,
                    0o500
                );
            } else {
                assert_eq!(legacy.status.code(), Some(1), "{}", stderr(&legacy));
                assert!(
                    stderr(&legacy).contains("legacy native build --profile heap-set unavailable")
                );
                assert!(!old.join("out").exists());
            }
            no_staging(&old);
        }
        assert_ne!(images[0], images[1]);
    }

    #[test]
    fn own_heap_set_original_profile_rejects_bad_source_mode_tier_import_and_preflight_without_fallback()
     {
        let dir = tempfile::tempdir().unwrap();
        let src = dir.path().join("source.rb");
        fs::write(&src, STATUS).unwrap();
        let false_source = STATUS.replace(
            "result==cast::<u64>(1) || result==cast::<u64>(2)",
            "result==cast::<u64>(1)",
        );
        for (i, source) in [
            false_source.clone(),
            STATUS.replace("HashSet<u8>", "HashSet<i32>"),
            STATUS.replace("&mut ids,4", "&mut ids,16"),
            STATUS.replace("set_drop(ids);", ""),
            format!("mod hidden;\n{STATUS}"),
            TYPED_MAP.to_owned(),
            WIDE_MAP.to_owned(),
        ]
        .into_iter()
        .enumerate()
        {
            let input = format!("bad-{i}.rb");
            fs::write(dir.path().join(&input), source).unwrap();
            let got = own(dir.path(), &input, "out");
            assert_eq!(got.status.code(), Some(1), "{input}: {}", stderr(&got));
            assert!(got.stdout.is_empty());
            assert!(!dir.path().join("out").exists());
            if cfg!(feature = "legacy-cranelift") {
                let expected = cli(
                    dir.path(),
                    &["build", &input, "--profile", "heap-set", "-o", "out"],
                );
                assert_eq!(expected.status.code(), got.status.code());
                assert_eq!(got.stderr, expected.stderr);
                assert!(!dir.path().join("out").exists());
            }
        }
        fs::write(dir.path().join("false.rb"), false_source).unwrap();
        let out = own(dir.path(), "false.rb", "missing/out");
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
        assert!(stderr(&out).contains("output directory:"));
        assert!(!stderr(&out).contains("set proof"));
        let existing = dir.path().join("existing");
        fs::write(&existing, b"retain").unwrap();
        let old = fs::symlink_metadata(&existing).unwrap();
        let missing = dir.path().join("missing");
        let dangling = dir.path().join("dangling");
        symlink(&missing, &dangling).unwrap();
        let link_src = dir.path().join("linked.rb");
        symlink(&src, &link_src).unwrap();
        let alias = dir.path().join("alias");
        fs::hard_link(&src, &alias).unwrap();
        let source_meta = fs::symlink_metadata(&src).unwrap();
        let out = own(dir.path(), "linked.rb", "out");
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
        assert!(!dir.path().join("out").exists());
        for target in ["existing", "dangling", "source.rb", "alias"] {
            let out = own(dir.path(), "absent.rb", target);
            assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
            assert!(stderr(&out).contains("output already exists"));
        }
        let out = own(dir.path(), "source.rb", "alias");
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
        assert!(stderr(&out).contains("output already exists"));
        let now = fs::symlink_metadata(&existing).unwrap();
        assert_eq!(
            (now.dev(), now.ino(), now.mode()),
            (old.dev(), old.ino(), old.mode())
        );
        assert_eq!(fs::read(&existing).unwrap(), b"retain");
        let now = fs::symlink_metadata(&src).unwrap();
        assert_eq!(
            (now.dev(), now.ino(), now.mode(), now.nlink()),
            (
                source_meta.dev(),
                source_meta.ino(),
                source_meta.mode(),
                source_meta.nlink()
            )
        );
        assert_eq!(fs::read_to_string(&src).unwrap(), STATUS);
        assert_eq!(fs::read_to_string(&alias).unwrap(), STATUS);
        assert_eq!(fs::read_link(&dangling).unwrap(), missing);
        assert_eq!(fs::read_link(&link_src).unwrap(), src);
        assert!(!missing.exists());
        no_staging(dir.path());
    }
}
