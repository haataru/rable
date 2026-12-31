//! Explicit original one-frame Mixed own Build. Compiler invocations only;
//! generated executable files are inspected as data, never launched.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use std::{
    fs,
    os::unix::fs::{MetadataExt, PermissionsExt, symlink},
    path::Path,
    process::{Command, Output},
};
const MIXED: &str = include_str!("../../../examples/closed-typed-sequence/mixed-status.rb");
const POP: &str = include_str!("../../../examples/closed-typed-sequence/pop-status.rb");
const REPLACE: &str = include_str!("../../../examples/closed-typed-sequence/replace-sample.rb");
const ORDINARY: &str = include_str!("../../../examples/closed-typed-sequence/signed-scalar.rb");
const COMPOSED: &str = include_str!("../../../examples/closed-typed-sequence/composed-mixed.rb");
const FACTORY: &str =
    include_str!("../../rable-logic/tests/fixtures/typed_sample_fresh_take_return.rb");
fn cli(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap()
}
fn own(dir: &Path, source: &str, output: &str) -> Output {
    cli(
        dir,
        &[
            "build",
            source,
            "--backend",
            "own-o0",
            "--profile",
            "typed-sequence",
            "-o",
            output,
        ],
    )
}
fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}
fn private() -> tempfile::TempDir {
    let tmp = tempfile::tempdir().unwrap();
    fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).unwrap();
    tmp
}
fn no_stage(dir: &Path) {
    assert!(fs::read_dir(dir).unwrap().all(|e| {
        !e.unwrap()
            .file_name()
            .to_string_lossy()
            .starts_with(".rable-own-o0-single-mixed-")
    }));
}
fn reject(out: Output, expected: &str) {
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    assert!(out.stdout.is_empty());
    assert!(stderr(&out).contains(expected), "{}", stderr(&out));
}
fn one_kind() -> String {
    COMPOSED.replace("\r\n","\n").replace("match vec_try_pop(&mut returned){\n        Option::<Sample>::Some(item)=>{let code:u8=item.code;vec_drop(returned);vec_drop(peers);return code;},\n        Option::<Sample>::None=>{vec_drop(returned);vec_drop(peers);return 99;},\n    }","let remaining:Sample=vec_at(&returned,0);let code:u8=remaining.code;vec_drop(returned);vec_drop(peers);return code;")
}

#[test]
fn own_single_mixed_cli_requires_explicit_paired_profile_syntax_no_launch() {
    let dir = private();
    for args in [
        &[
            "build",
            "missing.rb",
            "--backend",
            "own-o0",
            "--profile",
            "typed-sequence",
            "--o0-route",
            "typed-mutation",
            "-o",
            "out",
        ][..],
        &[
            "build",
            "missing.rb",
            "--backend",
            "own-o0",
            "--profile",
            "typed-sequence",
        ][..],
        &[
            "build",
            "missing.rb",
            "--backend",
            "own-o0",
            "--profile",
            "typed-sequence",
            "--profile",
            "resource",
            "-o",
            "out",
        ][..],
        &[
            "build",
            "missing.rb",
            "--backend",
            "own-o0",
            "--backend",
            "own-o0",
            "--profile",
            "typed-sequence",
            "-o",
            "out",
        ][..],
        &[
            "build",
            "missing.rb",
            "--profile",
            "typed-sequence",
            "--o0-route",
            "typed-mutation",
            "-o",
            "out",
        ][..],
        &[
            "run",
            "missing.rb",
            "--backend",
            "own-o0",
            "--profile",
            "typed-sequence",
        ][..],
        &[
            "validate",
            "missing.rb",
            "--backend",
            "own-o0",
            "--profile",
            "typed-sequence",
        ][..],
    ] {
        let out = cli(dir.path(), args);
        assert_eq!(out.status.code(), Some(2), "{}", stderr(&out));
        assert!(out.stdout.is_empty());
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[test]
fn own_single_mixed_cli_preserves_output_input_and_original_source_proof_order_no_launch() {
    let dir = private();
    let path = dir.path().join("main.rb");
    let output = dir.path().join("out");
    fs::write(&path, MIXED).unwrap();
    fs::write(&output, b"keep").unwrap();
    let before = fs::symlink_metadata(&output).unwrap();
    fs::hard_link(&path, dir.path().join("input-alias")).unwrap();
    symlink("absent", dir.path().join("dangling")).unwrap();
    fs::create_dir(dir.path().join("directory")).unwrap();
    for leaf in ["main.rb", "input-alias", "out", "dangling", "directory"] {
        reject(own(dir.path(), "missing.rb", leaf), "output already exists");
    }
    let after = fs::symlink_metadata(&output).unwrap();
    assert_eq!(
        (before.dev(), before.ino(), before.mode()),
        (after.dev(), after.ino(), after.mode())
    );
    assert_eq!(fs::read(&output).unwrap(), b"keep");
    assert_eq!(fs::read_to_string(&path).unwrap(), MIXED);
    assert_eq!(
        fs::read_to_string(dir.path().join("input-alias")).unwrap(),
        MIXED
    );
    assert_eq!(
        fs::read_link(dir.path().join("dangling")).unwrap(),
        Path::new("absent")
    );
    let false_contract = MIXED.replace("result==17 || result==41", "result==99");
    assert_ne!(false_contract, MIXED);
    fs::write(&path, &false_contract).unwrap();
    // Existing legacy typed sequence proof order: output existence, then
    // source/contract proof, then canonical destination/selected graph.
    reject(own(dir.path(), "main.rb", "missing/sub/out"), "refuted");
    assert!(!dir.path().join("missing").exists());
    fs::write(&path, MIXED).unwrap();
    reject(
        own(dir.path(), "main.rb", "missing/sub/out"),
        "output directory:",
    );
    fs::write(&path, "@").unwrap();
    let out = own(dir.path(), "main.rb", "new");
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    assert!(!stderr(&out).contains("profile unavailable"));
    assert!(!dir.path().join("new").exists());
    assert!(out.stdout.is_empty());
    no_stage(dir.path());
}

#[test]
fn own_single_mixed_cli_original_unselected_and_graph_rejections_no_launch() {
    let dir = private();
    let main = dir.path().join("main.rb");
    let one = one_kind();
    assert_ne!(one, COMPOSED);
    for (s, diagnostic) in [
        (ORDINARY, "requires both stored operations in one frame"),
        (POP, "requires both stored operations in one frame"),
        (REPLACE, "requires both stored operations in one frame"),
        (FACTORY, "requires both stored operations in one frame"),
        (COMPOSED, "requires both stored operations in one frame"),
        (one.as_str(), "one-kind composed mutation is unsupported"),
    ] {
        fs::write(&main, s).unwrap();
        let out = own(dir.path(), "main.rb", "out");
        assert!(stderr(&out).contains("no backend fallback"));
        reject(out, diagnostic);
        assert!(!dir.path().join("out").exists());
    }
    let dynamic = MIXED.replace(
        "match vec_try_replace(&mut codes,0,41)",
        "let i:u64=0;match vec_try_replace(&mut codes,i,41)",
    );
    assert_ne!(dynamic, MIXED);
    let excess = MIXED.replace(
        "vec_try_reserve(&mut codes,1)",
        "vec_try_reserve(&mut codes,65)",
    );
    assert_ne!(excess, MIXED);
    let dormant=POP.replace("match vec_try_pop", "let dormant:bool=false; if dormant { let oversized:bool=vec_try_reserve(&mut codes,65); match vec_try_replace(&mut codes,0,9){ Option::<u8>::Some(prior)=>{}, Option::<u8>::None=>{}, } } else {} match vec_try_pop");
    assert_ne!(dormant, POP);
    for src in [dynamic, dormant] {
        fs::write(&main, &src).unwrap();
        let out = own(dir.path(), "main.rb", "out");
        assert!(
            stderr(&out).contains("no backend fallback"),
            "{}",
            stderr(&out)
        );
        reject(out, "typed Mixed byte graph");
        assert_eq!(fs::read_to_string(&main).unwrap(), src);
        assert!(!dir.path().join("out").exists());
    }
    // A reached excessive reserve fails the original source proof itself;
    // a dormant stored excessive reserve above fails the selected graph.
    fs::write(&main, &excess).unwrap();
    let out = own(dir.path(), "main.rb", "out");
    let diagnostic = stderr(&out);
    assert!(
        diagnostic.contains("sequence module proof in main"),
        "{diagnostic}"
    );
    assert!(diagnostic.contains("OutsideProfile"), "{diagnostic}");
    assert!(
        !diagnostic.contains("own O0 typed-sequence rejected"),
        "{diagnostic}"
    );
    reject(out, "requested: 65, maximum: 64");
    assert_eq!(fs::read_to_string(&main).unwrap(), excess);
    assert!(!dir.path().join("out").exists());
    // Verified Mixed with a non-u8 result keeps the original entry-type limit.
    let wide_result = MIXED
        .replace("fn main()->u8", "fn main()->u64")
        .replace("return code;", "return 41;");
    assert_ne!(wide_result, MIXED);
    fs::write(&main, &wide_result).unwrap();
    let out = own(dir.path(), "main.rb", "out");
    assert!(
        stderr(&out).contains("no backend fallback"),
        "{}",
        stderr(&out)
    );
    reject(out, "typed Mixed byte graph: Layout(UnsupportedEntry)");
    assert_eq!(fs::read_to_string(&main).unwrap(), wide_result);
    assert!(!dir.path().join("out").exists());
    no_stage(dir.path());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
}

#[cfg(not(feature = "own-o0-typed-sequence-profile-experimental"))]
#[test]
fn own_single_mixed_cli_disabled_after_original_source_graph_no_fallback_no_launch() {
    let dir = private();
    fs::write(dir.path().join("main.rb"), MIXED).unwrap();
    let out = own(dir.path(), "main.rb", "out");
    assert!(stderr(&out).contains("no backend fallback"));
    reject(out, "own O0 typed-sequence profile unavailable");
    assert_eq!(
        fs::read_to_string(dir.path().join("main.rb")).unwrap(),
        MIXED
    );
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
    no_stage(dir.path());
}

#[cfg(feature = "own-o0-typed-sequence-profile-experimental")]
#[test]
fn own_single_mixed_cli_verified_exact_library_output_and_no_clobber_no_launch() {
    use rable_codegen::{
        OwnO0SingleMixedBuildDirectory, build_experimental_own_single_mixed_model_elf as build,
    };
    use rable_logic::verify_sequence_module;
    use rable_mir::owned_sequence;
    let dir = private();
    let library_dir = private();
    let canonical = fs::canonicalize(library_dir.path()).unwrap();
    let capability = OwnO0SingleMixedBuildDirectory::open_private(&canonical).unwrap();
    let other = MIXED.replace(
        "vec_try_push(&mut codes,93)",
        "vec_try_push(&mut codes,173)",
    );
    assert_ne!(other, MIXED);
    for (source, leaf) in [(MIXED, "first"), (other.as_str(), "peer")] {
        fs::write(dir.path().join("main.rb"), source).unwrap();
        let result = own(dir.path(), "main.rb", leaf);
        assert_eq!(result.status.code(), Some(0), "{}", stderr(&result));
        assert!(result.stderr.is_empty());
        let report = String::from_utf8(result.stdout).unwrap();
        assert_eq!(report.lines().next(),Some(format!("built {leaf}: typed-sequence profile, single-mixed, explicit own O0; 2 full modeled allocation histories (maximum 1 positive growth responses), 0 shorter complete and 1 shorter incomplete histories; modeled normal exit 41").as_str()));
        assert!(report.contains("No generated process was executed"));
        assert!(report.contains("No physical heap trace or native readiness claim."));
        assert!(!report.contains("controlled ordinary native exit"));
        let path = dir.path().join(leaf);
        let meta = fs::symlink_metadata(&path).unwrap();
        let bytes = fs::read(&path).unwrap();
        assert_eq!(&bytes[..4], b"\x7fELF");
        assert_eq!(meta.mode() & 0o7777, 0o500);
        assert_eq!(meta.nlink(), 1);
        let proof = verify_sequence_module(
            &owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap(),
        )
        .unwrap();
        let direct = build(&proof, &capability, leaf).unwrap();
        assert_eq!(direct.modeled_normal_status, 41);
        assert_eq!(bytes, fs::read(library_dir.path().join(leaf)).unwrap());
        reject(own(dir.path(), "main.rb", leaf), "output already exists");
        assert_eq!(fs::metadata(&path).unwrap().ino(), meta.ino());
        assert_eq!(fs::read(path).unwrap(), bytes);
    }
    assert_ne!(
        fs::read(dir.path().join("first")).unwrap(),
        fs::read(dir.path().join("peer")).unwrap()
    );
    no_stage(dir.path());
    no_stage(library_dir.path());
}

#[cfg(feature = "own-o0-typed-sequence-profile-experimental")]
#[test]
fn own_single_mixed_cli_requires_existing_owned_private_output_directory_no_launch() {
    let dir = private();
    let parent = dir.path().join("not-private");
    fs::create_dir(&parent).unwrap();
    fs::set_permissions(&parent, fs::Permissions::from_mode(0o755)).unwrap();
    fs::write(dir.path().join("main.rb"), MIXED).unwrap();
    reject(
        own(dir.path(), "main.rb", "not-private/output"),
        "directory identity/owner/mode differs",
    );
    assert_eq!(fs::read_dir(&parent).unwrap().count(), 0);
    assert!(!dir.path().join("out").exists());
    no_stage(&parent);
    no_stage(dir.path());
}

#[test]
fn own_single_mixed_cli_does_not_change_default_legacy_build_no_launch() {
    let dir = private();
    fs::write(dir.path().join("main.rb"), MIXED).unwrap();
    let old = cli(
        dir.path(),
        &[
            "build",
            "main.rb",
            "--profile",
            "typed-sequence",
            "-o",
            "legacy",
        ],
    );
    #[cfg(feature = "legacy-cranelift")]
    {
        assert_eq!(old.status.code(), Some(0), "{}", stderr(&old));
        let report = String::from_utf8(old.stdout).unwrap();
        assert!(report.contains("typed-sequence profile, mixed;"));
        assert!(report.contains("No generated process was executed"));
        assert!(!report.contains("explicit own O0"));
        assert_eq!(
            fs::symlink_metadata(dir.path().join("legacy"))
                .unwrap()
                .mode()
                & 0o7777,
            0o500
        );
    }
    #[cfg(not(feature = "legacy-cranelift"))]
    {
        reject(
            old,
            "legacy native build --profile typed-sequence unavailable",
        );
        assert!(!dir.path().join("legacy").exists());
    }
    no_stage(dir.path());
}
