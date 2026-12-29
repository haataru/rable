//! Feature-boundary tests invoke only the compiler process. No generated
//! executable or object is run, and all outputs are under private scratch.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{
    fs,
    os::unix::fs::symlink,
    path::Path,
    process::{Command, Output},
};

const SOURCE: &str = "#[verified] #[total] fn main()->i16 ensures{result==-32768}{return -32768;}";
const REFUTED: &str = "#[verified] #[total] fn main()->i16 ensures{result==0}{return -32768;}";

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
fn success(out: &Output) {
    assert_eq!(out.status.code(), Some(0), "{}", stderr(out));
}
fn rejected(out: &Output, fragment: &str) {
    assert_eq!(out.status.code(), Some(1), "{}", stderr(out));
    assert!(out.stdout.is_empty(), "{:?}", out.stdout);
    assert!(
        stderr(out).contains(fragment),
        "{}: {fragment}",
        stderr(out)
    );
}

#[cfg(feature = "legacy-cranelift")]
#[test]
fn default_legacy_native_build_is_preserved_without_running_generated_elf() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("source.rb"), SOURCE).unwrap();
    fs::write(root.join("refuted.rb"), REFUTED).unwrap();
    let built = cli(root, &["build", "source.rb", "-o", "native"]);
    success(&built);
    let bytes = fs::read(root.join("native")).unwrap();
    assert_eq!(&bytes[..7], b"\x7fELF\x02\x01\x01");
    let observed = rable_semantics::model_linux_elf(&bytes, 1_000_000).unwrap();
    assert_eq!((observed.exit_arg, observed.exit), ((-32768i64) as u64, 0));
    // The existing ordinary route still refuses replacement at publication.
    fs::write(root.join("existing"), b"keep").unwrap();
    symlink("missing-target", root.join("dangling")).unwrap();
    for target in ["existing", "dangling"] {
        rejected(
            &cli(root, &["build", "source.rb", "-o", target]),
            "cannot publish",
        );
    }
    rejected(
        &cli(root, &["build", "refuted.rb", "-o", "refuted"]),
        "refuted:",
    );
    assert!(!root.join("refuted").exists());
    assert_eq!(fs::read(root.join("existing")).unwrap(), b"keep");
    assert_eq!(
        fs::read_link(root.join("dangling")).unwrap(),
        Path::new("missing-target")
    );
    assert!(!root.join("missing-target").exists());
    assert_eq!(fs::read(root.join("native")).unwrap(), bytes);
    assert_eq!(fs::read_dir(root).unwrap().count(), 5);
}

#[cfg(not(feature = "legacy-cranelift"))]
const DISABLED: &str = "unavailable: enable the legacy-cranelift CLI feature";

#[cfg(not(feature = "legacy-cranelift"))]
#[test]
fn own_only_non_native_proofs_and_replay_stay_live_legacy_native_stays_closed() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("source.rb"), SOURCE).unwrap();
    fs::write(root.join("refuted.rb"), REFUTED).unwrap();
    fs::write(
        root.join("linear.rb"),
        include_str!("../../../examples/linear/guarded.rb"),
    )
    .unwrap();
    let valid = cli(root, &["verify", "source.rb", "--json"]);
    success(&valid);
    assert!(
        String::from_utf8_lossy(&valid.stdout)
            .contains("\"status\":\"verified\",\"admitted\":true")
    );
    let refuted = cli(root, &["verify", "refuted.rb", "--json"]);
    assert_eq!(refuted.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&refuted.stdout)
            .contains("\"status\":\"refuted\",\"admitted\":false")
    );
    success(&cli(root, &["emit-mir", "source.rb", "-o", "source.rmir"]));
    success(&cli(
        root,
        &["check-mir", "source.rb", "source.rmir", "--json"],
    ));
    success(&cli(
        root,
        &["generate-portable", "linear.rb", "-o", "proof.rprf"],
    ));
    let replay = cli(
        root,
        &["check-portable", "linear.rb", "proof.rprf", "--json"],
    );
    success(&replay);
    let report = String::from_utf8_lossy(&replay.stdout);
    assert!(report.contains("\"solver_used\":false"));
    assert!(report.contains("\"status\":\"verified\",\"admitted\":true"));
    success(&cli(
        root,
        &[
            "certify-linear",
            "linear.rb",
            "--emit-certificates",
            "linear.cert",
        ],
    ));
    fs::write(root.join("existing"), b"keep").unwrap();
    symlink("missing-target", root.join("dangling")).unwrap();
    let before = fs::read_dir(root).unwrap().count();
    for args in [
        &["build", "source.rb", "-o", "native"][..],
        &["build", "source.rb", "-o", "existing"][..],
        &["build", "source.rb", "-o", "dangling"][..],
        &["run", "source.rb"][..],
        &["validate", "source.rb"][..],
        &[
            "build-object",
            "source.rb",
            "--entry",
            "main",
            "-o",
            "native.o",
        ][..],
        &[
            "build-scalar-object",
            "source.rb",
            "--entry",
            "main",
            "-o",
            "scalar.o",
        ][..],
        &[
            "build-linear-object",
            "linear.rb",
            "--entry",
            "main",
            "-o",
            "linear.o",
        ][..],
        &[
            "build-linear-scalar-object",
            "linear.rb",
            "--entry",
            "main",
            "-o",
            "linear_scalar.o",
        ][..],
        &["build-linear", "linear.rb", "-o", "linearnative"][..],
        &[
            "build-portable",
            "linear.rb",
            "proof.rprf",
            "-o",
            "portable_native",
        ][..],
    ] {
        rejected(&cli(root, args), DISABLED);
        assert_eq!(fs::read_dir(root).unwrap().count(), before, "{args:?}");
    }
    // "legacy" has never been a supported explicit --backend value.
    let invalid_backend = cli(
        root,
        &[
            "build",
            "source.rb",
            "--backend",
            "legacy",
            "-o",
            "existing",
        ],
    );
    assert_eq!(invalid_backend.status.code(), Some(2));
    assert!(invalid_backend.stdout.is_empty());
    assert!(stderr(&invalid_backend).contains("unsupported --backend"));
    rejected(
        &cli(root, &["build", "refuted.rb", "-o", "badnative"]),
        "refuted:",
    );
    assert_eq!(fs::read(root.join("existing")).unwrap(), b"keep");
    assert_eq!(
        fs::read_link(root.join("dangling")).unwrap(),
        Path::new("missing-target")
    );
    assert!(!root.join("missing-target").exists());
    assert_eq!(fs::read_dir(root).unwrap().count(), before);
}

#[cfg(not(feature = "legacy-cranelift"))]
#[test]
fn own_only_standalone_build_profiles_refuse_native_and_preserve_outputs() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    // Public, previously accepted source fixtures, not a reconstruction of
    // individual proof results or a stand-in for a route's source admission.
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let cg = Path::new(env!("CARGO_MANIFEST_DIR")).join("../rable-codegen/tests/fixtures");
    let line = root.join("line.rb");
    fs::write(
        &line,
        r#"
#[verified] fn main()->u64 effects [Io] ensures { result <= 4 } {
    let mut lo:u64=0;
    let mut hi:u64=0;
    let mut used:u64=0;
    let kind:u8=io_read_line16(&mut lo,&mut hi,&mut used);
    assert(used <= 16);
    if kind == 1 { assert(used > 0); return 1; }
    if kind == 2 { assert(used == 0); return 2; }
    if kind == 3 { assert(used == 16); return 3; }
    if kind == 4 { return 4; }
    assert(kind == 0);
    return 0;
}
"#,
    )
    .unwrap();
    for (command, source) in [
        (
            "verify-resource",
            examples.join("closed-resource/fresh-reader.rb"),
        ),
        (
            "verify-byte-stdio",
            examples.join("pure-byte-stdio/main.rb"),
        ),
        ("verify-line-stdio", line.clone()),
        (
            "verify-line-output",
            examples.join("line-report/raw_echo.rb"),
        ),
        (
            "verify-stream-transition",
            examples.join("stream-report/main.rb"),
        ),
    ] {
        success(&cli(root, &[command, source.to_str().unwrap()]));
    }
    let cases = [
        (
            "build",
            Some("resource"),
            examples.join("closed-resource/fresh-reader.rb"),
        ),
        (
            "build",
            Some("file-prefix"),
            examples.join("closed-file-prefix/main.rb"),
        ),
        (
            "build",
            Some("file-fold"),
            examples.join("bounded-file-fold/main.rb"),
        ),
        (
            "build",
            Some("file-report"),
            examples.join("bounded-file-report/main.rb"),
        ),
        (
            "build",
            Some("heap-map"),
            cg.join("public_heap_map_collision.rb"),
        ),
        (
            "build",
            Some("heap-set"),
            cg.join("public_heap_set_status.rb"),
        ),
        (
            "build-byte-stdio",
            None,
            examples.join("pure-byte-stdio/main.rb"),
        ),
        ("build-line-stdio", None, line.clone()),
        (
            "build-line-report",
            None,
            examples.join("line-report/raw_echo.rb"),
        ),
        (
            "build-stream-report",
            None,
            examples.join("stream-report/main.rb"),
        ),
    ];
    fs::write(root.join("existing"), b"preserve").unwrap();
    symlink("missing-target", root.join("dangling")).unwrap();
    let before = fs::read_dir(root).unwrap().count();
    for (command, profile, source) in cases {
        assert!(source.is_file(), "{source:?}");
        let mut args = vec![command, source.to_str().unwrap()];
        if let Some(profile) = profile {
            args.extend(["--profile", profile]);
        }
        args.extend(["-o", "out"]);
        rejected(&cli(root, &args), DISABLED);
        for output in ["existing", "dangling"] {
            args.pop();
            args.push(output);
            let failure = cli(root, &args);
            assert_eq!(failure.status.code(), Some(1), "{}", stderr(&failure));
            assert!(failure.stdout.is_empty(), "{:?}", failure.stdout);
            let error = stderr(&failure);
            // Preserve each legacy route's existing output preflight order.
            assert!(
                error.contains("output already exists") || error.contains(DISABLED),
                "{error}"
            );
        }
        assert!(!root.join("out").exists(), "{command} {profile:?}");
        assert_eq!(fs::read(root.join("existing")).unwrap(), b"preserve");
        assert_eq!(
            fs::read_link(root.join("dangling")).unwrap(),
            Path::new("missing-target")
        );
        assert!(!root.join("missing-target").exists());
        assert_eq!(fs::read_dir(root).unwrap().count(), before);
    }
}
