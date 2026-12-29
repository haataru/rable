//! Only the compiler itself is invoked; no generated ELF is executed.
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

const SOURCE: &str = "#[verified] #[total] fn main()->i16 ensures{result==-32768}{return -32768;}";

fn cli(dir: &Path, args: &[&str]) -> Output {
    // The own ordinary producer needs neither assembler nor linker.
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .current_dir(dir)
        .env("PATH", "")
        .args(args)
        .output()
        .unwrap()
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

#[test]
fn backend_flags_are_reserved_and_require_explicit_paired_route() {
    let dir = tempfile::tempdir().unwrap();
    let cases: &[&[&str]] = &[
        &["build", "source.rb", "--backend", "own-o0", "-o", "out"],
        &[
            "build",
            "source.rb",
            "--o0-route",
            "closed-width",
            "-o",
            "out",
        ],
        &[
            "build",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "bad",
            "-o",
            "out",
        ],
        &[
            "build",
            "source.rb",
            "--backend",
            "legacy",
            "--o0-route",
            "closed-width",
            "-o",
            "out",
        ],
        &[
            "build",
            "source.rb",
            "--backend",
            "own-o0",
            "--backend",
            "own-o0",
            "--o0-route",
            "closed-width",
        ],
        &[
            "build",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "closed-width",
            "--o0-route",
            "closed-scalar",
        ],
        &[
            "build",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "closed-width",
            "--profile",
            "resource",
            "-o",
            "out",
        ],
        &["build", "source.rb", "--backend"],
        &["build", "source.rb", "--backend", "own-o0", "--o0-route"],
        &["verify", "source.rb", "--backend", "own-o0"],
        &["run", "source.rb", "--backend", "own-o0"],
        &["validate", "source.rb", "--o0-route=closed-width"],
        &["build-linear", "source.rb", "--backend", "own-o0"],
        &[
            "build-portable",
            "source.rb",
            "artifact.rprf",
            "--backend",
            "own-o0",
        ],
        &[
            "build-object",
            "source.rb",
            "--entry",
            "chosen",
            "--backend",
            "own-o0",
        ],
        &["build-line-stdio", "source.rb", "--backend", "own-o0"],
    ];
    for args in cases {
        let out = cli(dir.path(), args);
        assert_eq!(out.status.code(), Some(2), "{args:?}: {}", stderr(&out));
        assert!(out.stdout.is_empty(), "{args:?}");
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[cfg(not(all(
    feature = "own-o0-experimental",
    target_os = "linux",
    target_arch = "x86_64"
)))]
#[test]
fn explicit_own_backend_is_unavailable_without_feature() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("source.rb"), SOURCE).unwrap();
    let out = cli(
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
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    assert!(stderr(&out).contains("own O0 route closed-width unavailable"));
    assert!(out.stdout.is_empty());
    assert!(!dir.path().join("out").exists());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
}

#[cfg(all(
    feature = "own-o0-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
mod enabled {
    use super::*;
    use std::os::unix::fs::{MetadataExt, symlink};

    fn own(dir: &Path, source: &str, route: &str, output: &str) -> Output {
        cli(
            dir,
            &[
                "build",
                source,
                "--backend",
                "own-o0",
                "--o0-route",
                route,
                "-o",
                output,
            ],
        )
    }

    fn assert_no_staging(dir: &Path) {
        assert!(fs::read_dir(dir).unwrap().all(|e| {
            !e.unwrap()
                .file_name()
                .to_string_lossy()
                .starts_with(".rable-own-o0-")
        }));
    }

    #[test]
    fn explicit_own_build_is_exact_and_never_uses_legacy_linker() {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join("source.rb"), SOURCE).unwrap();
        // Both invocations have no assembler or linker on PATH. The
        // unchanged legacy default cannot produce an ELF this way.
        let legacy = cli(dir.path(), &["build", "source.rb", "-o", "legacy"]);
        assert_eq!(legacy.status.code(), Some(1), "{}", stderr(&legacy));
        #[cfg(feature = "legacy-cranelift")]
        assert!(stderr(&legacy).contains("codegen:"));
        #[cfg(not(feature = "legacy-cranelift"))]
        assert!(
            stderr(&legacy).contains(
                "legacy native build unavailable: enable the legacy-cranelift CLI feature"
            ),
            "{}",
            stderr(&legacy)
        );
        assert!(!dir.path().join("legacy").exists());
        let out = own(dir.path(), "source.rb", "closed-width", "own");
        assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
        assert!(
            String::from_utf8_lossy(&out.stdout).contains("explicit own O0 route closed-width")
        );
        assert!(String::from_utf8_lossy(&out.stdout).contains("full return 0xffffffffffff8000"));
        let path = dir.path().join("own");
        let bytes = fs::read(&path).unwrap();
        assert_eq!(&bytes[..7], b"\x7fELF\x02\x01\x01");
        assert_eq!(&bytes[16..20], &[2, 0, 62, 0]);
        let observed = rable_semantics::model_linux_elf(&bytes, 1_000_000).unwrap();
        assert_eq!(observed.exit_arg, (-32768i64) as u64);
        assert_eq!(observed.exit, 0);
        let meta = fs::symlink_metadata(&path).unwrap();
        assert!(meta.is_file());
        assert_eq!(meta.mode() & 0o500, 0o500);
        assert_eq!(meta.mode() & 0o7022, 0);
        assert_eq!(meta.nlink(), 1);
        // Keep ordinary .rb output default and allow the two explicit
        // options in either order; every emitted byte must be identical.
        let default_path = cli(
            dir.path(),
            &[
                "build",
                "source.rb",
                "--o0-route",
                "closed-width",
                "--backend",
                "own-o0",
            ],
        );
        assert_eq!(
            default_path.status.code(),
            Some(0),
            "{}",
            stderr(&default_path)
        );
        assert_eq!(fs::read(dir.path().join("source")).unwrap(), bytes);
        assert_no_staging(dir.path());
    }

    #[test]
    fn explicit_own_build_failures_preserve_proof_and_output() {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join("source.rb"), SOURCE).unwrap();
        let wrong = own(dir.path(), "source.rb", "closed-scalar", "wrong");
        assert_eq!(wrong.status.code(), Some(1), "{}", stderr(&wrong));
        assert!(stderr(&wrong).contains("own O0 route rejected"));
        assert!(!dir.path().join("wrong").exists());
        fs::write(
            dir.path().join("refuted.rb"),
            "#[verified] #[total] fn main()->u64 ensures{result==0}{return 1;}",
        )
        .unwrap();
        let refuted = own(dir.path(), "refuted.rb", "closed-scalar", "refuted");
        assert_eq!(refuted.status.code(), Some(1), "{}", stderr(&refuted));
        assert!(stderr(&refuted).contains("refuted:"));
        assert!(!stderr(&refuted).contains("codegen:"));
        assert!(!dir.path().join("refuted").exists());
        fs::write(dir.path().join("malformed.rb"), "@").unwrap();
        let malformed = own(dir.path(), "malformed.rb", "closed-width", "malformed");
        assert_eq!(malformed.status.code(), Some(1), "{}", stderr(&malformed));
        assert!(!stderr(&malformed).contains("codegen:"));
        assert!(!dir.path().join("malformed").exists());

        let existing = dir.path().join("existing");
        fs::write(&existing, b"retain this").unwrap();
        let meta = fs::symlink_metadata(&existing).unwrap();
        let missing = dir.path().join("missing");
        let dangling = dir.path().join("dangling");
        symlink(&missing, &dangling).unwrap();
        let subdir = dir.path().join("subdir");
        fs::create_dir(&subdir).unwrap();
        for output in ["existing", "dangling", "subdir", "missing/child"] {
            let failure = own(dir.path(), "source.rb", "closed-width", output);
            assert_eq!(
                failure.status.code(),
                Some(1),
                "{output}: {}",
                stderr(&failure)
            );
            assert!(stderr(&failure).contains("own O0 publication rejected"));
        }
        let now = fs::symlink_metadata(&existing).unwrap();
        assert_eq!(
            (now.dev(), now.ino(), now.mode()),
            (meta.dev(), meta.ino(), meta.mode())
        );
        assert_eq!(fs::read(&existing).unwrap(), b"retain this");
        assert_eq!(fs::read_link(&dangling).unwrap(), missing);
        assert!(!missing.exists());
        assert!(subdir.is_dir());
        assert_no_staging(dir.path());
    }

    #[test]
    fn explicit_own_build_claimed_effect_profiles_never_fall_through() {
        let dir = tempfile::tempdir().unwrap();
        // Retain the real four implicit route fixtures, not a heuristic
        // approximation of their source classifiers or admission.
        let cases = [
            (
                include_str!("../../../examples/readonly-file/main.rb"),
                "closed read-only file",
            ),
            (
                include_str!("../../../examples/bulk-stream/main.rb"),
                "bounded bulk stream",
            ),
            (
                include_str!("../../../examples/bounded-stream/main.rb"),
                "bounded scalar stream",
            ),
            (
                include_str!("../../../examples/owned-byte-buffer/main.rb"),
                "closed effect",
            ),
        ];
        for (i, (source, profile)) in cases.into_iter().enumerate() {
            let input = format!("source-{i}.rb");
            fs::write(dir.path().join(&input), source).unwrap();
            let out = own(dir.path(), &input, "closed-scalar", "out");
            assert_eq!(out.status.code(), Some(1), "{profile}: {}", stderr(&out));
            assert!(
                stderr(&out).contains(&format!(
                    "does not admit the {profile} profile; no backend fallback"
                )),
                "{profile}: {}",
                stderr(&out)
            );
            assert!(out.stdout.is_empty());
            assert!(!dir.path().join("out").exists());
        }
        // A claimed profile with a false contract keeps the original
        // proof failure; rejection must not become an ordinary route.
        let source = include_str!("../../../examples/owned-byte-buffer/main.rb")
            .replace("result == 42 || result == 0", "result == 99");
        fs::write(dir.path().join("false-effect.rb"), source).unwrap();
        let out = own(dir.path(), "false-effect.rb", "closed-scalar", "out");
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
        assert!(stderr(&out).contains("refuted"), "{}", stderr(&out));
        assert!(!stderr(&out).contains("no backend fallback"));
        assert!(!dir.path().join("out").exists());
        assert_no_staging(dir.path());
    }
}
