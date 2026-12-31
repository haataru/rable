use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

fn cli(dir: &Path, args: &[&str]) -> Output {
    // Compiler and compiler-owned support compiler/linker only.
    // Never execute the generated ELF.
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
            "original-file-buffer",
            "-o",
            output,
        ],
    )
}
#[test]
fn original_file_cli_requires_explicit_paired_build_route_no_launch() {
    let dir = tempfile::tempdir().unwrap();
    for args in [
        &[
            "build",
            "source.rb",
            "--o0-route",
            "original-file-buffer",
            "-o",
            "out",
        ][..],
        &[
            "build",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "original-file-buffer",
            "--profile",
            "text",
            "-o",
            "out",
        ][..],
        &[
            "run",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "original-file-buffer",
        ][..],
        &[
            "validate",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "original-file-buffer",
        ][..],
        &[
            "verify",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "original-file-buffer",
        ][..],
    ] {
        let out = cli(dir.path(), args);
        assert_eq!(out.status.code(), Some(2), "{}", stderr(&out));
        assert!(out.stdout.is_empty());
    }
    let help = cli(dir.path(), &["build", "--help"]);
    assert!(help.status.success());
    assert_eq!(
        String::from_utf8_lossy(&help.stdout)
            .contains("With own-o0-original-file-build-experimental: original-file-buffer"),
        cfg!(all(
            feature = "own-o0-original-file-build-experimental",
            target_os = "linux",
            target_arch = "x86_64"
        ))
    );
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[cfg(not(all(
    feature = "own-o0-original-file-build-experimental",
    target_os = "linux",
    target_arch = "x86_64"
)))]
#[test]
fn original_file_cli_feature_off_route_never_reads_source_or_emits_no_launch() {
    let dir = tempfile::tempdir().unwrap();
    let result = own(dir.path(), "missing.rb", "out");
    assert_eq!(result.status.code(), Some(1), "{}", stderr(&result));
    assert!(stderr(&result).contains("own O0 route original-file-buffer unavailable"));
    assert!(result.stdout.is_empty());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[cfg(all(
    feature = "own-o0-original-file-build-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
mod enabled {
    use super::*;
    use rable_codegen::{
        OwnO0ByteOutputDirectory, OwnO0FileBufferModelPolicy,
        compile_experimental_own_path_valid_file_buffer_linked,
        compile_experimental_own_raw_file_buffer_linked,
        compile_experimental_own_utf8_file_buffer_linked,
    };
    use rable_logic::VerifiedFileBuffer;
    use rable_semantics::{
        FileClosePolicy, FileOpenPolicy, FileReadPolicy, ResourceFixtureAllocation,
    };
    use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};
    const FILE: &str = include_str!("../../rable-mir/tests/fixtures/byte-buffer/file-read.rb");
    fn path_source() -> String {
        FILE.replace("\r\n", "\n")
    }
    fn raw_source() -> String {
        path_source().replace(
            "let valid: bool = file_path_valid(&path);\n    let invalid: bool = valid == false;\n    if invalid { vec_drop(path); return 6; }",
            "",
        )
    }
    fn utf8_source() -> String {
        raw_source().replace("result == 7 }", "result == 7 || result == 8 }").replace(
            "vec_drop(bytes);\n            if closed { return status; } else { return 7; }",
            "let valid: bool = vec_utf8_valid(&bytes); let data: bool = status == 0; vec_drop(bytes); if closed { if data { if valid { return 0; } else { return 8; } } return status; } else { return 7; }",
        )
    }
    fn private() -> tempfile::TempDir {
        let tmp = tempfile::tempdir().unwrap();
        fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).unwrap();
        tmp
    }
    fn proof(source: &str) -> VerifiedFileBuffer {
        let ast = rable_syntax::parse(source).unwrap();
        let (function, allowed) = rable_mir::byte_buffer::lower_source_file(&ast).unwrap();
        rable_logic::verify_byte_buffer_file(&function, &allowed).unwrap()
    }
    fn refused(out: Output, why: &str) {
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
        assert!(
            stderr(&out).contains(why),
            "expected {why:?} in {}",
            stderr(&out)
        );
        assert!(out.stdout.is_empty());
    }
    fn identity(path: &Path) -> (u64, u64, u64, u32, u64) {
        let m = fs::symlink_metadata(path).unwrap();
        (m.dev(), m.ino(), m.len(), m.mode(), m.nlink())
    }
    #[test]
    fn original_file_cli_three_exact_independent_modes_default_leaf_no_launch() {
        let dir = private();
        let expected = private();
        let root = OwnO0ByteOutputDirectory::open_private(expected.path()).unwrap();
        fs::write(dir.path().join("a"), b"caller-named fixture unchanged").unwrap();
        let file_before = identity(&dir.path().join("a"));
        let policy = OwnO0FileBufferModelPolicy {
            allocations: vec![ResourceFixtureAllocation::Available; 2],
            open: Some(FileOpenPolicy::Opened),
            read: Some(FileReadPolicy::Data(42)),
            close: Some(FileClosePolicy::Closed),
        };
        for (src, stem, mode) in [
            (raw_source(), "raw", 0),
            (path_source(), "path", 1),
            (utf8_source(), "utf8", 2),
        ] {
            let input = format!("{stem}.rb");
            fs::write(dir.path().join(&input), &src).unwrap();
            let before = identity(&dir.path().join(&input));
            let p = proof(&src);
            let held = match mode {
                0 => {
                    let a = compile_experimental_own_raw_file_buffer_linked(&p, policy.clone())
                        .unwrap();
                    a.publish_selected_policy_data(&p, &policy, &root, stem)
                        .unwrap();
                    a.bytes().to_vec()
                }
                1 => {
                    let a =
                        compile_experimental_own_path_valid_file_buffer_linked(&p, policy.clone())
                            .unwrap();
                    a.publish_selected_policy_data(&p, &policy, &root, stem)
                        .unwrap();
                    a.bytes().to_vec()
                }
                _ => {
                    let a = compile_experimental_own_utf8_file_buffer_linked(&p, policy.clone())
                        .unwrap();
                    a.publish_selected_policy_data(&p, &policy, &root, stem)
                        .unwrap();
                    a.bytes().to_vec()
                }
            };
            let result = if mode == 2 {
                cli(
                    dir.path(),
                    &[
                        "build",
                        &input,
                        "--backend",
                        "own-o0",
                        "--o0-route",
                        "original-file-buffer",
                    ],
                )
            } else {
                own(dir.path(), &input, stem)
            };
            assert_eq!(result.status.code(), Some(0), "{}", stderr(&result));
            let stdout = String::from_utf8_lossy(&result.stdout);
            assert!(stdout.contains("explicit own O0 route original-file-buffer"));
            assert!(stdout.contains(&format!("{} complete source histories", p.normal_paths())));
            assert!(stdout.contains("mode 0500, no native readiness or generated process"));
            let out = dir.path().join(stem);
            let bytes = fs::read(&out).unwrap();
            assert!(bytes.starts_with(b"\x7fELF"));
            assert_eq!(bytes, held);
            assert_eq!(bytes, fs::read(expected.path().join(stem)).unwrap());
            let m = identity(&out);
            assert_eq!((m.3 & 0o7777, m.4), (0o500, 1));
            assert_eq!(identity(&dir.path().join(&input)), before);
            assert_eq!(fs::read_to_string(dir.path().join(&input)).unwrap(), src);
            assert_eq!(identity(&dir.path().join("a")), file_before);
            assert_eq!(
                fs::read(dir.path().join("a")).unwrap(),
                b"caller-named fixture unchanged"
            );
            eprintln!(
                "original FileBuffer CLI {stem}: {} exact checked independent bytes, fixed Build0500",
                bytes.len()
            );
        }
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 7);
    }

    #[test]
    fn original_file_cli_refuses_wrong_claims_bounds_paths_and_proof_before_output_no_launch() {
        let dir = private();
        let root = dir.path();
        let raw = raw_source();
        let path = path_source();
        let utf8 = utf8_source();
        fs::write(root.join("source.rb"), &path).unwrap();
        fs::write(
            root.join("bad.rb"),
            path.replace("result == 0", "result == 99"),
        )
        .unwrap();
        fs::write(
            root.join("large.rb"),
            raw.replace(
                "vec_try_reserve(&mut bytes, 1)",
                "vec_try_reserve(&mut bytes, 65)",
            ),
        )
        .unwrap();
        fs::write(
            root.join("threshold-only.rb"),
            raw.replace(
                "vec_try_reserve(&mut bytes, 1)",
                "vec_try_reserve(&mut bytes, 1048576)",
            ),
        )
        .unwrap();
        fs::write(root.join("mixed.rb"), utf8.replace("let opened:Result<File,u8>", "let valid: bool = file_path_valid(&path); let invalid: bool = valid == false; if invalid { vec_drop(path); return 6; } let opened:Result<File,u8>")).unwrap();
        fs::write(
            root.join("unsafe-path.rb"),
            raw.replace("vec_try_push(&mut path, 97)", "vec_try_push(&mut path, 47)"),
        )
        .unwrap();
        refused(own(root, "bad.rb", "missing-parent/out"), "refuted:");
        refused(own(root, "large.rb", "out"), "capacity exceeds64");
        refused(own(root, "threshold-only.rb", "out"), "capacity exceeds64");
        refused(
            own(root, "mixed.rb", "out"),
            "unsupported original File all-policy runtime mode",
        );
        refused(own(root, "unsafe-path.rb", "out"), "abstract basename");
        for (source, claim) in [
            (
                include_str!("../../../examples/bulk-stream/main.rb"),
                "bounded bulk stream",
            ),
            (
                include_str!("../../../examples/bounded-stream/main.rb"),
                "bounded scalar stream",
            ),
            (
                include_str!("../../rable-mir/tests/fixtures/byte-buffer/closed-main.rb"),
                "closed effect",
            ),
        ] {
            fs::write(root.join("claimed.rb"), source).unwrap();
            refused(
                own(root, "claimed.rb", "out"),
                &format!("does not admit the {claim} profile; no backend fallback"),
            );
        }
        fs::write(
            root.join("scalar.rb"),
            "#[verified] fn main()->u8 ensures{result==42}{return 42;}",
        )
        .unwrap();
        refused(
            own(root, "scalar.rb", "out"),
            "requires its original closed File proof; no backend fallback",
        );
        #[cfg(feature = "own-o0-original-byte-build-experimental")]
        refused(
            cli(
                root,
                &[
                    "build",
                    "source.rb",
                    "--backend",
                    "own-o0",
                    "--o0-route",
                    "original-byte-buffer",
                    "-o",
                    "out",
                ],
            ),
            "does not admit the closed read-only file profile; no backend fallback",
        );
        // A claimed File source never falls through to other ordinary routes.
        refused(
            cli(
                root,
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
            ),
            "does not admit the closed read-only file profile; no backend fallback",
        );
        fs::write(root.join("occupied"), b"keep").unwrap();
        fs::write(root.join("a"), b"input").unwrap();
        fs::hard_link(root.join("source.rb"), root.join("input-alias")).unwrap();
        symlink("source.rb", root.join("alias")).unwrap();
        symlink("missing", root.join("dangling")).unwrap();
        fs::create_dir(root.join("public")).unwrap();
        fs::set_permissions(root.join("public"), fs::Permissions::from_mode(0o755)).unwrap();
        fs::create_dir(root.join("private")).unwrap();
        fs::set_permissions(root.join("private"), fs::Permissions::from_mode(0o700)).unwrap();
        symlink("private", root.join("parent-alias")).unwrap();
        let before = identity(&root.join("source.rb"));
        let count = fs::read_dir(root).unwrap().count();
        for output in [
            "source.rb",
            "occupied",
            "a",
            "input-alias",
            "alias",
            "dangling",
            "private",
        ] {
            let old = identity(&root.join(output));
            refused(own(root, "source.rb", output), "cannot publish");
            assert_eq!(identity(&root.join(output)), old);
        }
        for output in [
            "public/out",
            "parent-alias/out",
            "private/../out",
            "missing-parent/out",
        ] {
            refused(own(root, "source.rb", output), "output parent:");
        }
        for output in ["out/", "private/.", "private/.."] {
            refused(own(root, "source.rb", output), "single destination leaf");
        }
        assert_eq!(identity(&root.join("source.rb")), before);
        assert_eq!(fs::read_to_string(root.join("source.rb")).unwrap(), path);
        assert_eq!(fs::read(root.join("occupied")).unwrap(), b"keep");
        assert_eq!(fs::read(root.join("a")).unwrap(), b"input");
        assert_eq!(fs::read_dir(root).unwrap().count(), count);
    }

    #[test]
    fn original_file_cli_default_legacy_preserved_or_unavailable_no_launch() {
        let dir = private();
        fs::write(dir.path().join("source.rb"), path_source()).unwrap();
        let result = cli(dir.path(), &["build", "source.rb", "-o", "legacy"]);
        if cfg!(feature = "legacy-cranelift") {
            assert_eq!(result.status.code(), Some(0), "{}", stderr(&result));
            assert!(
                fs::read(dir.path().join("legacy"))
                    .unwrap()
                    .starts_with(b"\x7fELF")
            );
            assert!(!String::from_utf8_lossy(&result.stdout).contains("explicit own O0"));
        } else {
            refused(result, "legacy native closed read-only file unavailable");
            assert!(!dir.path().join("legacy").exists());
        }
    }
}
