use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

fn cli(dir: &Path, args: &[&str]) -> Output {
    // Only the compiler and its original owned support compiler/linker
    // are invoked. No generated ELF is ever run by these tests.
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
            "original-byte-buffer",
            "-o",
            output,
        ],
    )
}
#[test]
fn original_byte_cli_requires_explicit_paired_build_route_no_launch() {
    let dir = tempfile::tempdir().unwrap();
    for args in [
        &[
            "build",
            "source.rb",
            "--o0-route",
            "original-byte-buffer",
            "-o",
            "out",
        ][..],
        &[
            "build",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "original-byte-buffer",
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
            "original-byte-buffer",
        ][..],
        &[
            "validate",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "original-byte-buffer",
        ][..],
        &[
            "verify",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "original-byte-buffer",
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
            .contains("With own-o0-original-byte-build-experimental: original-byte-buffer"),
        cfg!(all(
            feature = "own-o0-original-byte-build-experimental",
            target_os = "linux",
            target_arch = "x86_64"
        ))
    );
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[cfg(not(all(
    feature = "own-o0-original-byte-build-experimental",
    target_os = "linux",
    target_arch = "x86_64"
)))]
#[test]
fn original_byte_cli_feature_off_route_never_reads_source_or_emits_no_launch() {
    let dir = tempfile::tempdir().unwrap();
    let result = own(dir.path(), "missing.rb", "out");
    assert_eq!(result.status.code(), Some(1), "{}", stderr(&result));
    assert!(stderr(&result).contains("own O0 route original-byte-buffer unavailable"));
    assert!(result.stdout.is_empty());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[cfg(all(
    feature = "own-o0-original-byte-build-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
mod enabled {
    use super::*;
    use rable_codegen::{
        OwnO0ByteOutputDirectory, OwnO0OriginalByteModelMode as Mode,
        capture_own_original_byte_model,
    };
    use rable_logic::VerifiedByteBuffer;
    use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};
    const CLOSED: &str = include_str!("../../rable-mir/tests/fixtures/byte-buffer/closed-main.rb");
    const OWNING: &str =
        include_str!("../../rable-mir/tests/fixtures/byte-buffer/owning-result.rb");
    const APPEND: &str =
        include_str!("../../rable-mir/tests/fixtures/byte-buffer/string-append.rb");
    const ECHO: &str = include_str!("../../rable-mir/tests/fixtures/stdio/echo-byte.rb");
    const LITERAL: &str = include_str!("../../../examples/literal-stdout/main.rb");
    fn owner_io() -> String {
        ECHO.replace("effects [Io]", "effects [Io, Alloc]").replace(
            "let mut byte:",
            "let mut v: Vec<u8> = vec_empty::<u8>(); vec_drop(v); let mut byte:",
        )
    }
    fn utf8_append() -> String {
        APPEND.replace(
            "let mut left: String",
            "let valid: bool = vec_utf8_valid(&a); let mut left: String",
        )
    }
    fn append_io(source: &str) -> String {
        source.replace("effects [Alloc]", "effects [Alloc, Io]").replace(
            "let appended: bool = string_try_append(&mut left, &right);",
            "let appended: bool = string_try_append(&mut left, &right); let sent: bool = io_write_byte(7);",
        )
    }
    fn proof(source: &str) -> VerifiedByteBuffer {
        let (function, allowed) = rable_mir::ownership::byte_buffer::lower_source_multi(
            &rable_syntax::parse(source).unwrap(),
        )
        .unwrap();
        rable_logic::verify_byte_buffer_multi(&function, &allowed).unwrap()
    }
    fn private() -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).unwrap();
        dir
    }
    fn identity(path: &Path) -> (u64, u64, u64, u32, u64) {
        let m = fs::symlink_metadata(path).unwrap();
        (m.dev(), m.ino(), m.len(), m.mode(), m.nlink())
    }
    fn refused(out: Output, why: &str) {
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
        assert!(out.stdout.is_empty());
        assert!(stderr(&out).contains(why), "{why}: {}", stderr(&out));
    }
    #[test]
    fn original_byte_cli_all_nine_exact_retained_images_and_literal_fold_no_launch() {
        let dir = private();
        let expected = private();
        let root = OwnO0ByteOutputDirectory::open_private(expected.path()).unwrap();
        let utf8_io = owner_io().replace(
            "vec_drop(v);",
            "let valid: bool = vec_utf8_valid(&v); vec_drop(v);",
        );
        for (index, (mode, source)) in [
            (Mode::Plain, CLOSED.into()),
            (Mode::PlainIo, owner_io()),
            (Mode::Utf8, OWNING.into()),
            (Mode::Utf8Append, utf8_append()),
            (Mode::BulkOnly, APPEND.into()),
            (Mode::PureIo, ECHO.into()),
            (Mode::Utf8Io, utf8_io),
            (Mode::BulkIo, append_io(APPEND)),
            (Mode::Utf8AppendIo, append_io(&utf8_append())),
        ]
        .into_iter()
        .enumerate()
        {
            let input = format!("source-{index}.rb");
            let output = format!("program-{index}");
            fs::write(dir.path().join(&input), &source).unwrap();
            let original = identity(&dir.path().join(&input));
            let p = proof(&source);
            let held = capture_own_original_byte_model(&p).unwrap();
            let report = held.replay(&p).unwrap();
            assert_eq!(report.mode, mode);
            held.publish_nonexecuting(&p, &root, &output).unwrap();
            let result = own(dir.path(), &input, &output);
            assert_eq!(result.status.code(), Some(0), "{}", stderr(&result));
            let stdout = String::from_utf8_lossy(&result.stdout);
            assert!(stdout.contains("explicit own O0 route original-byte-buffer"));
            assert!(stdout.contains(&format!("{mode:?}; {} complete and {} missing model histories, {} deterministic policy rows", report.complete_histories, report.missing_histories, report.deterministic_policy_rows)));
            assert!(stdout.contains(
                "finite model-only publication, mode 0500, no native readiness or generated process"
            ));
            let file = dir.path().join(&output);
            let bytes = fs::read(&file).unwrap();
            assert_eq!(bytes, fs::read(expected.path().join(&output)).unwrap());
            assert!(bytes.starts_with(b"\x7fELF"));
            let m = identity(&file);
            assert_eq!((m.3 & 0o7777, m.4), (0o500, 1));
            assert_eq!(identity(&dir.path().join(&input)), original);
            assert_eq!(fs::read_to_string(dir.path().join(&input)).unwrap(), source);
            println!(
                "original ByteBuffer CLI {mode:?}: {} exact independently held model bytes, fixed Build0500",
                bytes.len()
            );
        }
        let folded = LITERAL[LITERAL.find("#[verified]\nfn main").unwrap()..]
            .replace("uppercase_ascii(97)", "65");
        fs::write(dir.path().join("literal.rb"), LITERAL).unwrap();
        fs::write(dir.path().join("folded.rb"), &folded).unwrap();
        let folded_p = proof(&folded);
        let held = capture_own_original_byte_model(&folded_p).unwrap();
        held.publish_nonexecuting(&folded_p, &root, "literal")
            .unwrap();
        let literal_out = own(dir.path(), "literal.rb", "literal");
        assert_eq!(
            literal_out.status.code(),
            Some(0),
            "{}",
            stderr(&literal_out)
        );
        assert!(stderr(&literal_out).contains("constant-folded, no runtime helper call"));
        assert_eq!(
            fs::read(dir.path().join("literal")).unwrap(),
            fs::read(expected.path().join("literal")).unwrap()
        );
        let default_leaf = cli(
            dir.path(),
            &[
                "build",
                "folded.rb",
                "--backend",
                "own-o0",
                "--o0-route",
                "original-byte-buffer",
            ],
        );
        assert_eq!(
            default_leaf.status.code(),
            Some(0),
            "{}",
            stderr(&default_leaf)
        );
        assert_eq!(
            fs::read(dir.path().join("folded")).unwrap(),
            fs::read(expected.path().join("literal")).unwrap()
        );
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 22);
    }

    #[test]
    fn original_byte_cli_refuses_wrong_claims_bounds_paths_and_proof_before_output_no_launch() {
        let dir = private();
        let root = dir.path();
        fs::write(root.join("source.rb"), CLOSED).unwrap();
        fs::write(
            root.join("bad.rb"),
            CLOSED.replace("result == 42 || result == 0", "result == 99"),
        )
        .unwrap();
        fs::write(
            root.join("large.rb"),
            CLOSED.replace("vec_try_reserve(&mut v, 16)", "vec_try_reserve(&mut v, 65)"),
        )
        .unwrap();
        fs::write(
            root.join("literal-bad.rb"),
            LITERAL.replace("return value - 32", "return value - 31"),
        )
        .unwrap();
        refused(own(root, "bad.rb", "missing-parent/out"), "refuted:");
        refused(
            own(root, "literal-bad.rb", "out"),
            "refuted: ordinary literal proof",
        );
        refused(
            own(root, "large.rb", "out"),
            "fixed allocation extent exceeded",
        );
        for (source, claim) in [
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
            "requires its original closed effect proof; no backend fallback",
        );
        fs::write(root.join("occupied"), b"keep").unwrap();
        symlink("source.rb", root.join("alias")).unwrap();
        symlink("missing", root.join("dangling")).unwrap();
        fs::hard_link(root.join("source.rb"), root.join("input-alias")).unwrap();
        fs::create_dir(root.join("public")).unwrap();
        fs::set_permissions(root.join("public"), fs::Permissions::from_mode(0o755)).unwrap();
        fs::create_dir(root.join("private")).unwrap();
        fs::set_permissions(root.join("private"), fs::Permissions::from_mode(0o700)).unwrap();
        symlink("private", root.join("parent-alias")).unwrap();
        let before = identity(&root.join("source.rb"));
        let entries = fs::read_dir(root).unwrap().count();
        for output in [
            "source.rb",
            "occupied",
            "alias",
            "dangling",
            "input-alias",
            "private",
        ] {
            let path = root.join(output);
            let old = identity(&path);
            refused(own(root, "source.rb", output), "cannot publish");
            assert_eq!(identity(&path), old);
        }
        for output in ["out/", "out/.", ".", ".."] {
            refused(
                own(root, "source.rb", output),
                "requires a single destination leaf",
            );
        }
        for output in [
            "public/out",
            "parent-alias/out",
            "private/../out",
            "missing-parent/out",
        ] {
            refused(own(root, "source.rb", output), "output parent:");
        }
        assert_eq!(fs::read_dir(root).unwrap().count(), entries);
        assert_eq!(identity(&root.join("source.rb")), before);
        assert_eq!(fs::read_to_string(root.join("source.rb")).unwrap(), CLOSED);
        assert_eq!(fs::read(root.join("occupied")).unwrap(), b"keep");
        assert_eq!(fs::read_dir(root.join("private")).unwrap().count(), 0);
        assert_eq!(fs::read_dir(root.join("public")).unwrap().count(), 0);
        let absolute = root.join("private/absolute");
        let out = own(root, "source.rb", absolute.to_str().unwrap());
        assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
        assert_eq!(identity(&absolute).3 & 0o7777, 0o500);
        let out = own(root, "source.rb", "private/relative");
        assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
        assert_eq!(
            fs::read(&absolute).unwrap(),
            fs::read(root.join("private/relative")).unwrap()
        );
    }

    #[test]
    fn original_byte_cli_default_legacy_preserved_or_unavailable_no_launch() {
        let dir = private();
        fs::write(dir.path().join("source.rb"), CLOSED).unwrap();
        let out = cli(dir.path(), &["build", "source.rb", "-o", "legacy"]);
        if cfg!(feature = "legacy-cranelift") {
            assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert_eq!(stdout.trim(), "built legacy");
            let bytes = fs::read(dir.path().join("legacy")).unwrap();
            assert!(bytes.starts_with(b"\x7fELF"));
            refused(
                cli(dir.path(), &["build", "source.rb", "-o", "legacy"]),
                "cannot publish",
            );
            assert_eq!(fs::read(dir.path().join("legacy")).unwrap(), bytes);
        } else {
            refused(out, "legacy native closed effect unavailable");
            assert!(!dir.path().join("legacy").exists());
        }
    }
}
