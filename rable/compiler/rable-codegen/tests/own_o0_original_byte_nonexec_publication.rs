#![cfg(all(
    feature = "own-o0-original-byte-nonexec-publication",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0ByteOutputDirectory, OwnO0OriginalByteModelMode as Mode, capture_own_original_byte_model,
};
use rable_logic::VerifiedByteBuffer;

fn proof(source: &str) -> VerifiedByteBuffer {
    let (function, allowed) = rable_mir::ownership::byte_buffer::lower_source_multi(
        &rable_syntax::parse(source).unwrap(),
    )
    .unwrap();
    rable_logic::verify_byte_buffer_multi(&function, &allowed).unwrap()
}

const CLOSED: &str = include_str!("../../rable-mir/tests/fixtures/byte-buffer/closed-main.rb");
const APPEND: &str = include_str!("../../rable-mir/tests/fixtures/byte-buffer/string-append.rb");
const OWNING: &str = include_str!("../../rable-mir/tests/fixtures/byte-buffer/owning-result.rb");
const ECHO: &str = include_str!("../../rable-mir/tests/fixtures/stdio/echo-byte.rb");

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
    source.replace("effects [Alloc]", "effects [Alloc, Io]")
        .replace("let appended: bool = string_try_append(&mut left, &right);", "let appended: bool = string_try_append(&mut left, &right); let sent: bool = io_write_byte(7);")
}

use std::{
    fs,
    os::unix::fs::{MetadataExt, PermissionsExt, symlink},
    path::Path,
};

fn private_dir() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).unwrap();
    dir
}
fn metadata(path: &Path) -> (u64, u64, u64, u32, u64) {
    let m = fs::symlink_metadata(path).unwrap();
    (m.dev(), m.ino(), m.len(), m.mode(), m.nlink())
}

#[test]
fn original_byte_normal_nonexec_all_nine_exact_no_clobber_no_launch() {
    let utf8_io = owner_io().replace(
        "vec_drop(v);",
        "let valid: bool = vec_utf8_valid(&v); vec_drop(v);",
    );
    for (mode, source) in [
        (Mode::Plain, CLOSED.into()),
        (Mode::PlainIo, owner_io()),
        (Mode::Utf8, OWNING.into()),
        (Mode::Utf8Append, utf8_append()),
        (Mode::BulkOnly, APPEND.into()),
        (Mode::PureIo, ECHO.into()),
        (Mode::Utf8Io, utf8_io),
        (Mode::BulkIo, append_io(APPEND)),
        (Mode::Utf8AppendIo, append_io(&utf8_append())),
    ] {
        let p = proof(&source);
        let artifact = capture_own_original_byte_model(&p).unwrap();
        let report = artifact.replay(&p).unwrap();
        assert_eq!(report.mode, mode);
        let dir = private_dir();
        let root = OwnO0ByteOutputDirectory::open_private(dir.path()).unwrap();
        let input = dir.path().join("input.rb");
        fs::write(&input, source.as_bytes()).unwrap();
        let input_md = metadata(&input);
        let output = dir.path().join("program.data");
        artifact
            .publish_nonexecuting(&p, &root, "program.data")
            .unwrap();
        let initial = metadata(&output);
        let image = fs::read(&output).unwrap();
        assert!(image.starts_with(b"\x7fELF"));
        assert_eq!(initial.2, image.len() as u64);
        assert_eq!(initial.3 & 0o7777, 0o600);
        assert_eq!(initial.4, 1);
        assert!(
            artifact
                .publish_nonexecuting(&p, &root, "program.data")
                .is_err()
        );
        assert_eq!(metadata(&output), initial);
        assert_eq!(fs::read(&output).unwrap(), image);
        assert_eq!(artifact.replay(&p).unwrap(), report);
        assert_eq!(metadata(&input), input_md);
        assert_eq!(fs::read(&input).unwrap(), source.as_bytes());
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 2);
        println!(
            "nonexecuting original ByteBuffer {mode:?}: {} verified bytes at private new leaf, exact 0600; no generated launch",
            image.len()
        );
    }
}

#[test]
fn original_byte_normal_nonexec_refuses_detached_proof_and_unsafe_output_no_launch() {
    let p = proof(OWNING);
    let detached = proof(&OWNING.replace("255", "254"));
    let artifact = capture_own_original_byte_model(&p).unwrap();
    assert_eq!(
        p.observed_normal_observations(),
        detached.observed_normal_observations()
    );
    let dir = private_dir();
    let input = dir.path().join("input.rb");
    fs::write(&input, OWNING.as_bytes()).unwrap();
    let root = OwnO0ByteOutputDirectory::open_private(dir.path()).unwrap();
    let before = metadata(&input);
    assert!(
        artifact
            .publish_nonexecuting(&detached, &root, "out")
            .is_err()
    );
    assert!(
        artifact
            .publish_nonexecuting(&p.clone(), &root, "out")
            .is_err()
    );
    for name in ["", "/", "../out", ".", "..", "sub/file", "file/"] {
        assert!(artifact.publish_nonexecuting(&p, &root, name).is_err());
    }
    assert!(OwnO0ByteOutputDirectory::open_private(Path::new(".")).is_err());
    let alias = dir.path().join("alias");
    let dangling = dir.path().join("dangling");
    let hard = dir.path().join("input-alias");
    let directory = dir.path().join("directory");
    let occupied = dir.path().join("occupied");
    symlink("input.rb", &alias).unwrap();
    symlink("missing", &dangling).unwrap();
    fs::hard_link(&input, &hard).unwrap();
    fs::create_dir(&directory).unwrap();
    fs::set_permissions(&directory, fs::Permissions::from_mode(0o755)).unwrap();
    fs::write(&occupied, b"occupant").unwrap();
    assert!(OwnO0ByteOutputDirectory::open_private(&directory).is_err());
    symlink(dir.path(), dir.path().join("parent-alias")).unwrap();
    assert!(OwnO0ByteOutputDirectory::open_private(&dir.path().join("parent-alias")).is_err());
    let entries = fs::read_dir(dir.path()).unwrap().count();
    for name in [
        "input.rb",
        "alias",
        "dangling",
        "input-alias",
        "directory",
        "occupied",
    ] {
        let path = dir.path().join(name);
        let identity = metadata(&path);
        assert!(artifact.publish_nonexecuting(&p, &root, name).is_err());
        assert_eq!(metadata(&path), identity);
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), entries);
    }
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o755)).unwrap();
    assert!(artifact.publish_nonexecuting(&p, &root, "out").is_err());
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).unwrap();
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), entries);
    let after = metadata(&input);
    assert_eq!(
        (after.0, after.1, after.2, after.3),
        (before.0, before.1, before.2, before.3)
    );
    assert_eq!(after.4, 2);
    assert_eq!(fs::read(&input).unwrap(), OWNING.as_bytes());
    assert_eq!(fs::read(&occupied).unwrap(), b"occupant");
    assert_eq!(fs::read_link(&alias).unwrap(), Path::new("input.rb"));
    assert_eq!(fs::read_link(&dangling).unwrap(), Path::new("missing"));
    assert!(!dir.path().join("out").exists());
    assert!(artifact.replay(&p).is_ok());
}
