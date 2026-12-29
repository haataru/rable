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
            "typed-mutation",
            "-o",
            output,
        ],
    )
}
#[test]
fn typed_mutation_route_requires_explicit_paired_backend_and_no_legacy_profile() {
    let dir = tempfile::tempdir().unwrap();
    for args in [
        &[
            "build",
            "source.rb",
            "--o0-route",
            "typed-mutation",
            "-o",
            "out",
        ][..],
        &[
            "build",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "typed-mutation",
            "--profile",
            "typed-sequence",
            "-o",
            "out",
        ][..],
        &[
            "run",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "typed-mutation",
        ][..],
    ] {
        let result = cli(dir.path(), args);
        assert_eq!(result.status.code(), Some(2), "{}", stderr(&result));
        assert!(result.stdout.is_empty());
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[cfg(not(all(
    feature = "own-o0-typed-mutation-experimental",
    target_os = "linux",
    target_arch = "x86_64"
)))]
#[test]
fn typed_mutation_route_unavailable_without_its_own_feature() {
    let dir = tempfile::tempdir().unwrap();
    let out = own(dir.path(), "missing.rb", "out");
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    assert!(stderr(&out).contains("own O0 route typed-mutation unavailable"));
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[cfg(all(
    feature = "own-o0-typed-mutation-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
mod enabled {
    use super::*;
    use rable_codegen::{OwnO0EffectObjectRoute, compile_experimental_own_typed_mutation_linked};
    use rable_logic::{
        prepare_composed_mutation_graph, prepare_composed_mutation_machine_layout,
        verify_sequence_module,
    };
    use std::os::unix::fs::{MetadataExt, symlink};
    const SOURCE: &str = include_str!("../../../examples/closed-typed-sequence/composed-mixed.rb");
    fn no_staging(dir: &Path) {
        assert!(fs::read_dir(dir).unwrap().all(|e| {
            !e.unwrap()
                .file_name()
                .to_string_lossy()
                .starts_with(".rable-own-o0-")
        }));
    }
    #[test]
    fn typed_mutation_cli_publishes_exact_immutable_source_bound_images_only() {
        let dir = tempfile::tempdir().unwrap();
        let mut images = Vec::new();
        for (i, text) in [
            SOURCE.replace("41", "49").replace("-32768", "-1234"),
            SOURCE.replace("41", "49").replace("-32768", "-1235"),
        ]
        .into_iter()
        .enumerate()
        {
            let input = format!("source-{i}.rb");
            let output = format!("out-{i}");
            fs::write(dir.path().join(&input), &text).unwrap();
            let source =
                rable_mir::owned_sequence::lower_module(&rable_syntax::parse(&text).unwrap())
                    .unwrap();
            let proof = verify_sequence_module(&source).unwrap();
            let graph = prepare_composed_mutation_graph(&proof).unwrap();
            let plan = prepare_composed_mutation_machine_layout(&graph).unwrap();
            let expected = compile_experimental_own_typed_mutation_linked(
                &plan,
                OwnO0EffectObjectRoute::TypedMutation,
            )
            .unwrap();
            let out = own(dir.path(), &input, &output);
            assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(stdout.contains("explicit own O0 route typed-mutation"));
            assert!(stdout.contains("8 full and 7 shorter modeled allocation histories"));
            assert!(stdout.contains("{17, 19, 49}"));
            assert!(stdout.contains("no generated process"));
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
    fn typed_mutation_cli_rejects_bad_proof_and_other_profiles_without_retry_or_clobber() {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join("source.rb"), SOURCE).unwrap();
        let invalid = SOURCE.replace("result==17 || result==19 || result==41", "result==99");
        fs::write(dir.path().join("false.rb"), invalid).unwrap();
        let out = own(dir.path(), "false.rb", "out");
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
        assert!(stderr(&out).contains("refuted"));
        assert!(!stderr(&out).contains("own O0 publication"));
        assert!(!dir.path().join("out").exists());
        for (i, text) in [
            include_str!("../../../examples/closed-typed-sequence/take-return.rb"),
            include_str!("../../../examples/closed-typed-sequence/pop-status.rb"),
            include_str!("../../../examples/owned-byte-buffer/main.rb"),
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
            if i >= 3 {
                assert!(
                    stderr(&out).contains("no backend fallback"),
                    "{}",
                    stderr(&out)
                );
            }
            if i < 2 {
                assert!(
                    stderr(&out).contains("composed mixed mutation graph"),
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
        for target in ["existing", "dangling", "missing/child"] {
            let out = own(dir.path(), "source.rb", target);
            assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
            assert!(stderr(&out).contains("own O0 publication rejected"));
        }
        let now = fs::symlink_metadata(&existing).unwrap();
        assert_eq!(
            (now.dev(), now.ino(), now.mode()),
            (meta.dev(), meta.ino(), meta.mode())
        );
        assert_eq!(fs::read(&existing).unwrap(), b"retain");
        assert_eq!(fs::read_link(&dangling).unwrap(), missing);
        assert!(!missing.exists());
        no_staging(dir.path());
    }
}
