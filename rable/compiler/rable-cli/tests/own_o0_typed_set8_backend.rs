//! Only the compiler and original compiler-owned tools are invoked. Every
//! generated image is compared as immutable bytes in a private tempdir;
//! no generated ELF is executed.
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

fn cli(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap()
}
fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}
fn own(dir: &Path, source: &str, output: &str) -> Output {
    cli(
        dir,
        &[
            "build",
            source,
            "--backend",
            "own-o0",
            "--o0-route",
            "typed-set8",
            "-o",
            output,
        ],
    )
}
#[test]
fn typed_set8_route_requires_explicit_paired_backend_and_no_legacy_profile() {
    let dir = tempfile::tempdir().unwrap();
    for args in [
        &[
            "build",
            "source.rb",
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
            "--o0-route",
            "typed-set8",
            "--profile",
            "heap-set",
            "-o",
            "out",
        ][..],
        &[
            "run",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "typed-set8",
        ][..],
    ] {
        let result = cli(dir.path(), args);
        assert_eq!(result.status.code(), Some(2), "{}", stderr(&result));
        assert!(result.stdout.is_empty());
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
    let help = cli(dir.path(), &["--help"]);
    assert!(help.status.success());
    assert_eq!(
        String::from_utf8_lossy(&help.stdout)
            .contains("With own-o0-typed-set-experimental: typed-set8"),
        cfg!(all(
            feature = "own-o0-typed-set-experimental",
            target_os = "linux",
            target_arch = "x86_64"
        ))
    );
}

#[cfg(not(all(
    feature = "own-o0-typed-set-experimental",
    target_os = "linux",
    target_arch = "x86_64"
)))]
#[test]
fn typed_set8_route_unavailable_without_its_own_feature() {
    let dir = tempfile::tempdir().unwrap();
    let out = own(dir.path(), "missing.rb", "out");
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    assert!(stderr(&out).contains("own O0 route typed-set8 unavailable"));
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[cfg(all(
    feature = "own-o0-typed-set-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
mod enabled {
    use super::*;
    use rable_codegen::{OwnO0HeapObjectRoute, compile_experimental_own_typed_heap_set_linked};
    use rable_logic::heap_map_proof::verify_set;
    use std::os::unix::fs::{MetadataExt, symlink};
    const REPEAT: &str = r#"
#[verified] fn main()->u64 effects [Alloc] ensures {result==cast::<u64>(1) || result==cast::<u64>(2)} {
    let mut ids:HashSet<i16> = set_empty();
    let first:SetReserveResult = set_try_reserve(&mut ids,4);
    let inserted:SetInsertResult = set_insert(&mut ids,cast::<i16>(-32768));
    let duplicate:SetInsertResult = set_insert(&mut ids,cast::<i16>(-32768));
    let retry:SetReserveResult = set_try_reserve(&mut ids,2);
    let check:SetContains = set_contains(&ids,cast::<i16>(-32768));
    set_drop(ids);
    return duplicate.status;
}
"#;
    const STATUS: &str =
        include_str!("../../rable-codegen/tests/fixtures/public_heap_set_status.rb");
    const PRESENCE: &str =
        include_str!("../../rable-codegen/tests/fixtures/public_heap_set_presence.rb");
    const LEGACY: &str =
        include_str!("../../rable-codegen/tests/fixtures/public_heap_map_collision.rb");
    const TYPED: &str =
        include_str!("../../rable-codegen/tests/fixtures/public_typed_heap_map_status.rb");
    const WIDE: &str = include_str!("../../rable-codegen/tests/fixtures/public_heap_map_4096.rb");
    fn no_staging(dir: &Path) {
        assert!(fs::read_dir(dir).unwrap().all(|e| {
            !e.unwrap()
                .file_name()
                .to_string_lossy()
                .starts_with(".rable-own-o0-")
        }));
    }

    #[test]
    fn typed_set8_cli_publishes_exact_set_immutable_source_bound_images_only() {
        let dir = tempfile::tempdir().unwrap();
        let mut images = Vec::new();
        for (i, text) in [REPEAT.to_owned(), REPEAT.replace("-32768", "-32767")]
            .into_iter()
            .enumerate()
        {
            let input = format!("source-{i}.rb");
            let output = format!("out-{i}");
            fs::write(dir.path().join(&input), &text).unwrap();
            let proof = verify_set(&text).unwrap();
            let expected = compile_experimental_own_typed_heap_set_linked(
                &proof,
                OwnO0HeapObjectRoute::TypedSet,
            )
            .unwrap();
            let out = own(dir.path(), &input, &output);
            assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(stdout.contains("explicit own O0 route typed-set8"));
            assert!(stdout.contains(
                "4 full, 1 shorter complete and 2 shorter incomplete modeled allocation histories"
            ));
            assert!(stdout.contains("3 read-only duplicate visits"));
            assert!(stdout.contains("modeled all-available exit 1, modeled statuses {1, 2}"));
            assert!(stdout.contains(
                "finite model-only publication, no native readiness or generated process"
            ));
            let path = dir.path().join(output);
            let bytes = fs::read(&path).unwrap();
            assert_eq!(bytes, expected.bytes());
            let meta = fs::symlink_metadata(path).unwrap();
            assert!(meta.is_file());
            assert_eq!(meta.nlink(), 1);
            assert_eq!(meta.mode() & 0o500, 0o500);
            assert_eq!(meta.mode() & 0o7022, 0);
            images.push(bytes);
        }
        assert_ne!(images[0], images[1]);
        // Independent nominal bool source, different proof and one allocation.
        fs::write(dir.path().join("bool.rb"), PRESENCE).unwrap();
        let proof = verify_set(PRESENCE).unwrap();
        let expected =
            compile_experimental_own_typed_heap_set_linked(&proof, OwnO0HeapObjectRoute::TypedSet)
                .unwrap();
        let out = own(dir.path(), "bool.rb", "bool-elf");
        assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
        assert_eq!(
            fs::read(dir.path().join("bool-elf")).unwrap(),
            expected.bytes()
        );
        assert!(
            String::from_utf8_lossy(&out.stdout)
                .contains("2 full, 0 shorter complete and 1 shorter incomplete")
        );
        no_staging(dir.path());
    }

    #[test]
    fn typed_set8_cli_rejects_bad_proof_bounds_wrong_dialect_and_profiles_without_retry_or_clobber()
    {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join("source.rb"), REPEAT).unwrap();
        let invalid = REPEAT.replace(
            "result==cast::<u64>(1) || result==cast::<u64>(2)",
            "result==cast::<u64>(1)",
        );
        fs::write(dir.path().join("false.rb"), invalid).unwrap();
        let out = own(dir.path(), "false.rb", "out");
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
        assert!(stderr(&out).contains("set proof"));
        assert!(!stderr(&out).contains("own O0 publication"));
        assert!(!dir.path().join("out").exists());
        for (name, text) in [
            ("key-kind", REPEAT.replace("HashSet<i16>", "HashSet<i32>")),
            (
                "mixed-key",
                REPEAT.replace("cast::<i16>(-32768)", "cast::<u8>(0)"),
            ),
            ("capacity", REPEAT.replace("&mut ids,4", "&mut ids,16")),
            ("leak", REPEAT.replace("set_drop(ids);", "")),
            ("module", format!("mod hidden;\n{REPEAT}")),
            (
                "invalid-return",
                REPEAT.replace("return duplicate.status;", "return duplicate.value;"),
            ),
        ] {
            let input = format!("{name}.rb");
            fs::write(dir.path().join(&input), text).unwrap();
            let out = own(dir.path(), &input, "out");
            assert_eq!(out.status.code(), Some(1), "{input}: {}", stderr(&out));
            assert!(out.stdout.is_empty());
            assert!(!dir.path().join("out").exists());
        }
        // Valid Map proofs remain distinct: no classifier retry or conversion.
        for (i, text) in [LEGACY, TYPED, WIDE].into_iter().enumerate() {
            assert!(rable_logic::heap_map_proof::verify_classified(text).is_ok());
            let input = format!("map-{i}.rb");
            fs::write(dir.path().join(&input), text).unwrap();
            let out = own(dir.path(), &input, "out");
            assert_eq!(out.status.code(), Some(1), "{input}: {}", stderr(&out));
            assert!(stderr(&out).contains("set proof"));
            assert!(out.stdout.is_empty());
            assert!(!dir.path().join("out").exists());
        }
        for (i, text) in [
            "#[verified] fn main()->u8 ensures{true}{return 42;}",
            include_str!("../../../examples/readonly-file/main.rb"),
            include_str!("../../../examples/bulk-stream/main.rb"),
            include_str!("../../../examples/bounded-stream/main.rb"),
        ]
        .into_iter()
        .enumerate()
        {
            let input = format!("other-{i}.rb");
            fs::write(dir.path().join(&input), text).unwrap();
            let out = own(dir.path(), &input, "out");
            assert_eq!(out.status.code(), Some(1), "{input}: {}", stderr(&out));
            assert!(out.stdout.is_empty());
            assert!(!dir.path().join("out").exists());
            if i >= 1 {
                assert!(
                    stderr(&out).contains("no backend fallback"),
                    "{}",
                    stderr(&out)
                );
            }
        }
        let wrong = cli(
            dir.path(),
            &[
                "build",
                "source.rb",
                "--backend",
                "own-o0",
                "--o0-route",
                "closed-width",
                "-o",
                "out",
            ],
        );
        assert_eq!(wrong.status.code(), Some(1), "{}", stderr(&wrong));
        assert!(!dir.path().join("out").exists());
        let symlink_source = dir.path().join("linked.rb");
        symlink(dir.path().join("source.rb"), &symlink_source).unwrap();
        let out = own(dir.path(), "linked.rb", "out");
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
        assert!(!dir.path().join("out").exists());
        assert_eq!(
            fs::read_link(&symlink_source).unwrap(),
            dir.path().join("source.rb")
        );
        fs::write(dir.path().join("source.txt"), REPEAT).unwrap();
        for input in ["source.txt", "absent.rb"] {
            let out = own(dir.path(), input, "out");
            assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
            assert!(!dir.path().join("out").exists());
        }
        let existing = dir.path().join("existing");
        fs::write(&existing, b"retain").unwrap();
        let meta = fs::symlink_metadata(&existing).unwrap();
        let missing = dir.path().join("missing");
        let dangling = dir.path().join("dangling");
        symlink(&missing, &dangling).unwrap();
        let input_path = dir.path().join("source.rb");
        let alias = dir.path().join("source-alias");
        fs::hard_link(&input_path, &alias).unwrap();
        let input_meta = fs::symlink_metadata(&input_path).unwrap();
        for target in ["existing", "dangling", "source.rb", "source-alias"] {
            let out = own(dir.path(), "absent.rb", target);
            assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
            assert!(stderr(&out).contains("output already exists"));
        }
        // Also refuse a real same-source destination before source verification.
        let out = own(dir.path(), "source.rb", "source-alias");
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
        assert!(stderr(&out).contains("output already exists"));
        let out = own(dir.path(), "source.rb", "missing/child");
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
        assert!(stderr(&out).contains("own O0 publication rejected"));
        let now = fs::symlink_metadata(&existing).unwrap();
        assert_eq!(
            (now.dev(), now.ino(), now.mode()),
            (meta.dev(), meta.ino(), meta.mode())
        );
        assert_eq!(fs::read(&existing).unwrap(), b"retain");
        let now = fs::symlink_metadata(&input_path).unwrap();
        assert_eq!(
            (now.dev(), now.ino(), now.mode(), now.nlink()),
            (
                input_meta.dev(),
                input_meta.ino(),
                input_meta.mode(),
                input_meta.nlink()
            )
        );
        assert_eq!(fs::read_link(&dangling).unwrap(), missing);
        assert!(!missing.exists());
        assert_eq!(fs::read_to_string(&input_path).unwrap(), REPEAT);
        assert_eq!(fs::read_to_string(&alias).unwrap(), REPEAT);
        no_staging(dir.path());
    }

    #[test]
    fn typed_set8_opt_in_does_not_replace_legacy_profile_or_default_dispatch() {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join("source.rb"), STATUS).unwrap();
        let default = cli(dir.path(), &["build", "source.rb", "-o", "default"]);
        assert_eq!(default.status.code(), Some(1), "{}", stderr(&default));
        assert!(!dir.path().join("default").exists());
        let old = cli(
            dir.path(),
            &["build", "source.rb", "--profile", "heap-set", "-o", "old"],
        );
        if cfg!(feature = "legacy-cranelift") {
            assert_eq!(old.status.code(), Some(0), "{}", stderr(&old));
            let stdout = String::from_utf8_lossy(&old.stdout);
            assert!(stdout.contains("bounded heap-set profile"));
            assert!(!stdout.contains("explicit own O0 route"));
            assert_eq!(
                fs::symlink_metadata(dir.path().join("old")).unwrap().mode() & 0o7777,
                0o500
            );
        } else {
            assert_eq!(old.status.code(), Some(1), "{}", stderr(&old));
            assert!(stderr(&old).contains("legacy native build --profile heap-set unavailable"));
            assert!(!dir.path().join("old").exists());
        }
        no_staging(dir.path());
    }
}
