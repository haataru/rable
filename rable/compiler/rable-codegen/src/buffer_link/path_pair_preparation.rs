//! Private compile-only path-pair runtime symbol checks. Not reachable from
//! production or a public linker route, and never executes the object.
use super::*;

pub(super) const PATH_PAIR_FUNCTIONS: [(&str, usize); 4] = [
    ("rable_path_pair_validate", 2),
    ("rable_file_create_new", 1),
    ("rable_file_write_from", 4),
    ("rable_file_writer_close", 1),
];

pub(super) fn exports() -> BTreeSet<&'static str> {
    let mut names: BTreeSet<_> = FUNCTIONS.map(|(name, _)| name).into();
    names.extend(FILE_FUNCTIONS.map(|(name, _)| name));
    names.insert(PATH_VALID_FUNCTION.0);
    names.extend(PATH_PAIR_FUNCTIONS.map(|(name, _)| name));
    names
}

pub(super) fn compile_path_pair_runtime() -> Result<Vec<u8>, String> {
    let work = tempfile::tempdir().map_err(|e| e.to_string())?;
    fs::write(work.path().join("runtime.rs"), RUNTIME_SOURCE).map_err(|e| e.to_string())?;
    run(Command::new("rustc").current_dir(work.path()).args([
        "--edition",
        "2024",
        "--target",
        "x86_64-unknown-linux-gnu",
        "--crate-type",
        "lib",
        "--emit=obj",
        "-C",
        "opt-level=2",
        "-C",
        "panic=abort",
        "-C",
        "relocation-model=static",
        "-C",
        "jump-tables=no",
        "-D",
        "warnings",
        "--cfg",
        "rable_buffer_file",
        "--cfg",
        "rable_buffer_path_valid",
        "--cfg",
        "rable_buffer_path_pair",
        "runtime.rs",
        "-o",
        "runtime.o",
    ]))?;
    let object = fs::read(work.path().join("runtime.o")).map_err(|e| e.to_string())?;
    validate_object_mode(&object, &BTreeSet::new(), &exports(), ObjectMode::PathPair)?;
    Ok(object)
}

#[test]
fn private_path_pair_runtime_exports_are_distinct_and_not_admitted() {
    let object = compile_path_pair_runtime().unwrap();
    let mut readonly: BTreeSet<_> = FUNCTIONS.map(|(name, _)| name).into();
    readonly.extend(FILE_FUNCTIONS.map(|(name, _)| name));
    readonly.insert(PATH_VALID_FUNCTION.0);
    assert!(validate_object(&object, &BTreeSet::new(), &readonly).is_err());
    let old = compile_buffer_runtime_config(false, false, true, true).unwrap();
    validate_object(&old, &BTreeSet::new(), &readonly).unwrap();
    assert!(
        validate_object_mode(&old, &BTreeSet::new(), &exports(), ObjectMode::PathPair).is_err()
    );
    assert!(validate_object(&object, &BTreeSet::new(), &exports()).is_err());
}
#[test]
fn private_path_pair_runtime_requires_exclusive_file_and_path_config() {
    let work = tempfile::tempdir().unwrap();
    fs::write(work.path().join("runtime.rs"), RUNTIME_SOURCE).unwrap();
    for flags in [
        vec![],
        vec!["rable_buffer_file"],
        vec!["rable_buffer_path_valid"],
        vec![
            "rable_buffer_file",
            "rable_buffer_path_valid",
            "rable_buffer_stream",
        ],
        vec![
            "rable_buffer_file",
            "rable_buffer_path_valid",
            "rable_buffer_utf8",
        ],
        vec![
            "rable_buffer_file",
            "rable_buffer_path_valid",
            "rable_buffer_bulk",
        ],
        vec![
            "rable_buffer_file",
            "rable_buffer_path_valid",
            "rable_buffer_heap_map",
        ],
        vec![
            "rable_buffer_file",
            "rable_buffer_path_valid",
            "rable_buffer_typed_tail",
        ],
    ] {
        let mut rustc = Command::new("rustc");
        rustc.current_dir(work.path()).args([
            "--edition",
            "2024",
            "--target",
            "x86_64-unknown-linux-gnu",
            "--crate-type",
            "lib",
            "--emit=obj",
            "-C",
            "panic=abort",
            "--cfg",
            "rable_buffer_path_pair",
        ]);
        for flag in flags {
            rustc.args(["--cfg", flag]);
        }
        let result = rustc
            .args(["runtime.rs", "-o", "invalid.o"])
            .output()
            .unwrap();
        assert!(!result.status.success());
        assert!(
            String::from_utf8_lossy(&result.stderr)
                .contains("path-pair runtime requires exclusive")
        );
        assert!(!work.path().join("invalid.o").exists());
    }
}

pub(super) fn driver_imports() -> BTreeSet<&'static str> {
    [
        "rable_buffer_new",
        "rable_buffer_push",
        "rable_buffer_read",
        "rable_buffer_len",
        "rable_buffer_release",
        "rable_file_path_valid",
        "rable_path_pair_validate",
        "rable_file_open_readonly",
        "rable_file_read_into",
        "rable_file_close",
        "rable_file_create_new",
        "rable_file_write_from",
        "rable_file_writer_close",
        "rable_mini_path_prepare",
        "rable_mini_path_word_at",
    ]
    .into()
}
/// Compile only the fixed driver object, with exactly known unresolved
/// runtime and ordinary helper imports.
pub(super) fn compile_path_pair_driver() -> Result<Vec<u8>, String> {
    let source = include_str!("../../../rable-runtime/native/linux-path-image-driver.rs");
    let work = tempfile::tempdir().map_err(|e| e.to_string())?;
    fs::write(work.path().join("driver.rs"), source).map_err(|e| e.to_string())?;
    run(Command::new("rustc").current_dir(work.path()).args([
        "--edition",
        "2024",
        "--target",
        "x86_64-unknown-linux-gnu",
        "--crate-type",
        "lib",
        "--emit=obj",
        "-C",
        "opt-level=2",
        "-C",
        "panic=abort",
        "-C",
        "relocation-model=static",
        "-C",
        "jump-tables=no",
        "-D",
        "warnings",
        "driver.rs",
        "-o",
        "driver.o",
    ]))?;
    let object = fs::read(work.path().join("driver.o")).map_err(|e| e.to_string())?;
    validate_object(
        &object,
        &driver_imports(),
        &["rable_path_pair_handoff"].into(),
    )?;
    Ok(object)
}
#[test]
fn private_path_image_driver_has_only_exact_fixed_imports() {
    let object = compile_path_pair_driver().unwrap();
    assert!(
        validate_object(
            &object,
            &BTreeSet::new(),
            &["rable_path_pair_handoff"].into()
        )
        .is_err()
    );
}

/// Only the exact compiler-owned startup object. Its sole external target
/// is the separately admitted path driver handoff.
pub(super) fn compile_path_pair_start() -> Result<Vec<u8>, String> {
    let source = include_str!("../../../rable-runtime/native/linux-path-image-start.S");
    let work = tempfile::tempdir().map_err(|e| e.to_string())?;
    fs::write(work.path().join("start.s"), source).map_err(|e| e.to_string())?;
    run(Command::new("as")
        .current_dir(work.path())
        .args(["--64", "-o", "start.o", "start.s"]))?;
    let object = fs::read(work.path().join("start.o")).map_err(|e| e.to_string())?;
    validate_object(
        &object,
        &["rable_path_pair_handoff"].into(),
        &["_start"].into(),
    )?;
    Ok(object)
}
#[test]
fn private_path_image_start_has_only_exact_handoff_import() {
    compile_path_pair_start().unwrap();
}
