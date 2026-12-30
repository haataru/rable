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
            "typed-map8",
            "-o",
            output,
        ],
    )
}
#[test]
fn typed_map8_route_requires_explicit_paired_backend_and_no_legacy_profile() {
    let dir = tempfile::tempdir().unwrap();
    for args in [
        &[
            "build",
            "source.rb",
            "--o0-route",
            "typed-map8",
            "-o",
            "out",
        ][..],
        &[
            "build",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "typed-map8",
            "--profile",
            "heap-map",
            "-o",
            "out",
        ][..],
        &[
            "run",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "typed-map8",
        ][..],
    ] {
        let result = cli(dir.path(), args);
        assert_eq!(result.status.code(), Some(2), "{}", stderr(&result));
        assert!(result.stdout.is_empty());
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[cfg(not(all(
    feature = "own-o0-typed-map-experimental",
    target_os = "linux",
    target_arch = "x86_64"
)))]
#[test]
fn typed_map8_route_unavailable_without_its_own_feature() {
    let dir = tempfile::tempdir().unwrap();
    let out = own(dir.path(), "missing.rb", "out");
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    assert!(stderr(&out).contains("own O0 route typed-map8 unavailable"));
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[cfg(all(
    feature = "own-o0-typed-map-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
mod enabled {
    use super::*;
    use rable_codegen::{OwnO0HeapObjectRoute, compile_experimental_own_typed_heap_map_linked};
    use rable_logic::heap_map_proof::verify_classified;
    use std::os::unix::fs::{MetadataExt, symlink};
    const REPEAT_RESERVE: &str = r#"
#[verified] fn main()->u64 effects [Alloc] ensures {result==cast::<u64>(0) || result==cast::<u64>(1)} {
    let mut m:HashMap<bool,i16> = map_empty();
    let a:MapReserveResult = map_try_reserve(&mut m,2);
    let b:MapReserveResult = map_try_reserve(&mut m,2);
    let p:MapPutResult<i16> = map_put(&mut m,true,cast::<i16>(-32768));
    let q:MapPutResult<i16> = map_put(&mut m,true,cast::<i16>(-17));
    let g:MapLookupResult<i16> = map_get(&m,true);
    map_drop(m);
    return g.status;
}
"#;
    const LEGACY: &str =
        include_str!("../../rable-codegen/tests/fixtures/public_heap_map_collision.rb");
    const WIDE16: &str = include_str!("../../rable-codegen/tests/fixtures/public_heap_map_16.rb");
    const WIDE64: &str = include_str!("../../rable-codegen/tests/fixtures/public_heap_map_64.rb");
    const WIDE256: &str = include_str!("../../rable-codegen/tests/fixtures/public_heap_map_256.rb");
    const WIDE4096: &str =
        include_str!("../../rable-codegen/tests/fixtures/public_heap_map_4096.rb");
    const SET: &str = include_str!("../../rable-codegen/tests/fixtures/public_heap_set_status.rb");
    const TYPED_STATUS: &str =
        include_str!("../../rable-codegen/tests/fixtures/public_typed_heap_map_status.rb");
    fn no_staging(dir: &Path) {
        assert!(fs::read_dir(dir).unwrap().all(|e| {
            !e.unwrap()
                .file_name()
                .to_string_lossy()
                .starts_with(".rable-own-o0-")
        }));
    }
    #[test]
    fn typed_map8_cli_publishes_exact_classified_immutable_source_bound_images_only() {
        let dir = tempfile::tempdir().unwrap();
        let mut images = Vec::new();
        for (i, text) in [
            REPEAT_RESERVE.to_owned(),
            REPEAT_RESERVE.replace("cast::<i16>(-17)", "cast::<i16>(-29)"),
        ]
        .into_iter()
        .enumerate()
        {
            let input = format!("source-{i}.rb");
            let output = format!("out-{i}");
            fs::write(dir.path().join(&input), &text).unwrap();
            let classified = verify_classified(&text).unwrap();
            let proof = classified.typed().unwrap();
            let expected = compile_experimental_own_typed_heap_map_linked(
                proof,
                OwnO0HeapObjectRoute::TypedMap,
            )
            .unwrap();
            let out = own(dir.path(), &input, &output);
            assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(stdout.contains("explicit own O0 route typed-map8"));
            assert!(stdout.contains(
                "4 full, 1 shorter complete and 2 shorter incomplete modeled allocation histories"
            ));
            assert!(stdout.contains("modeled all-available exit 1, modeled statuses {0, 1}"));
            assert!(stdout.contains(
                "finite model-only publication, no native readiness or generated process"
            ));
            let path = dir.path().join(&output);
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
        no_staging(dir.path());
    }
    #[test]
    fn typed_map8_cli_rejects_bad_proof_bounds_wrong_dialect_and_profiles_without_retry_or_clobber()
    {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join("source.rb"), REPEAT_RESERVE).unwrap();
        let invalid = REPEAT_RESERVE.replace(
            "result==cast::<u64>(0) || result==cast::<u64>(1)",
            "result==cast::<u64>(0)",
        );
        fs::write(dir.path().join("false.rb"), invalid).unwrap();
        let out = own(dir.path(), "false.rb", "out");
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
        assert!(stderr(&out).contains("map proof"));
        assert!(!stderr(&out).contains("own O0 publication"));
        assert!(!dir.path().join("out").exists());
        let signed = REPEAT_RESERVE
            .replace("main()->u64", "main()->i16")
            .replace(
                "result==cast::<u64>(0) || result==cast::<u64>(1)",
                "result==cast::<i16>(0) || result==cast::<i16>(-17)",
            )
            .replace("return g.status;", "return g.value;");
        // A negative signed payload exceeds the canonical byte-exit range;
        // even a small positive i16 payload still has an unsupported return
        // shape. Check both original caller gates in their existing order.
        for (input, text, diagnostic) in [
            (
                "signed-negative.rb",
                signed.clone(),
                "original contract outside byte exit profile",
            ),
            (
                "signed-positive.rb",
                signed.replace("cast::<i16>(-17)", "cast::<i16>(17)"),
                "typed original return outside bounded native status/payload profile",
            ),
        ] {
            assert!(verify_classified(&text).unwrap().typed().is_some());
            fs::write(dir.path().join(input), text).unwrap();
            let out = own(dir.path(), input, "out");
            assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
            assert!(
                stderr(&out).contains(diagnostic),
                "{}: {}",
                input,
                stderr(&out)
            );
            assert!(!dir.path().join("out").exists());
        }
        for (name, text) in [
            (
                "mixed",
                REPEAT_RESERVE.replace("MapPutResult<i16>", "MapPutResult"),
            ),
            ("capacity", REPEAT_RESERVE.replace("&mut m,2", "&mut m,16")),
            ("module", format!("mod hidden;\n{REPEAT_RESERVE}")),
        ] {
            let input = format!("{name}.rb");
            fs::write(dir.path().join(&input), text).unwrap();
            let out = own(dir.path(), &input, "out");
            assert_eq!(out.status.code(), Some(1), "{input}: {}", stderr(&out));
            assert!(!dir.path().join("out").exists());
        }
        // The original classifier selects all of these *valid* legacy maps.
        // Explicit typed-map8 must reject them rather than invoking a typed
        // projection after a successful or failed legacy proof.
        for (i, text) in [LEGACY, WIDE16, WIDE64, WIDE256, WIDE4096]
            .into_iter()
            .enumerate()
        {
            let classified = verify_classified(text).unwrap();
            assert!(classified.typed().is_none());
            let input = format!("legacy-{i}.rb");
            fs::write(dir.path().join(&input), text).unwrap();
            let out = own(dir.path(), &input, "out");
            assert_eq!(out.status.code(), Some(1), "{input}: {}", stderr(&out));
            assert!(stderr(&out).contains("not a legacy map; no backend fallback"));
            assert!(!dir.path().join("out").exists());
        }
        for (i, text) in [
            SET,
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
            if i >= 2 {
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
        let existing = dir.path().join("existing");
        fs::write(&existing, b"retain").unwrap();
        let meta = fs::symlink_metadata(&existing).unwrap();
        let missing = dir.path().join("missing");
        let dangling = dir.path().join("dangling");
        symlink(&missing, &dangling).unwrap();
        for target in ["existing", "dangling", "source.rb"] {
            let out = own(dir.path(), "absent.rb", target);
            assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
            assert!(stderr(&out).contains("output already exists"));
        }
        let out = own(dir.path(), "source.rb", "missing/child");
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
        assert!(stderr(&out).contains("own O0 publication rejected"));
        let now = fs::symlink_metadata(&existing).unwrap();
        assert_eq!(
            (now.dev(), now.ino(), now.mode()),
            (meta.dev(), meta.ino(), meta.mode())
        );
        assert_eq!(fs::read(&existing).unwrap(), b"retain");
        assert_eq!(fs::read_link(&dangling).unwrap(), missing);
        assert!(!missing.exists());
        assert_eq!(
            fs::read_to_string(dir.path().join("source.rb")).unwrap(),
            REPEAT_RESERVE
        );
        no_staging(dir.path());
    }
    #[test]
    fn typed_map8_opt_in_does_not_replace_legacy_profile_or_default_dispatch() {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join("source.rb"), TYPED_STATUS).unwrap();
        let default = cli(dir.path(), &["build", "source.rb", "-o", "default"]);
        assert_eq!(default.status.code(), Some(1), "{}", stderr(&default));
        assert!(!dir.path().join("default").exists());
        let old = cli(
            dir.path(),
            &["build", "source.rb", "--profile", "heap-map", "-o", "old"],
        );
        if cfg!(feature = "legacy-cranelift") {
            assert_eq!(old.status.code(), Some(0), "{}", stderr(&old));
            let stdout = String::from_utf8_lossy(&old.stdout);
            assert!(stdout.contains("bounded heap-map profile"));
            assert!(!stdout.contains("explicit own O0 route"));
            assert_eq!(
                fs::symlink_metadata(dir.path().join("old")).unwrap().mode() & 0o7777,
                0o500
            );
        } else {
            assert_eq!(old.status.code(), Some(1), "{}", stderr(&old));
            assert!(stderr(&old).contains("legacy native build --profile heap-map unavailable"));
            assert!(!dir.path().join("old").exists());
        }
        no_staging(dir.path());
    }
}
