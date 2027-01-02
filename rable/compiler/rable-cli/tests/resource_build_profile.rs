//! Explicit CLI resource selection, distinct from legacy automatic routes.
//! The positive builds exercise the codegen admission gate; this test does
//! not execute the published artifacts a second time.
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const FRESH_READER: &str = r#"
#[verified]
fn fresh_buffer()->Vec<u8> effects [Alloc]
ensures{proof_fresh_owner(result)}
ensures{proof_len(result)==0 && proof_cap(result)==0}
{
 let v:Vec<u8>=vec_empty::<u8>();
 return v;
}
#[verified]
fn sample(v:&Vec<u8>)->u8 effects [Alloc]
requires{proof_len(v)>0}
ensures{result==proof_at(v,0)}
{ return vec_at(v,0); }
#[verified]
fn main()->u8 effects [Alloc]
ensures{result==17 || result==173}
{
 let mut v:Vec<u8>=fresh_buffer();
 let ready:bool=vec_try_reserve(&mut v,1);
 if ready {} else {vec_drop(v);return 17;}
 let added:bool=vec_try_push(&mut v,173);
 if added {} else {vec_drop(v);return 99;}
 let value:u8=sample(&v);
 vec_drop(v);
 return value;
}
"#;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const DISTINCT_MOVED_OWNERS: &str = r#"
#[verified]
fn main()->u8 effects [Alloc]
ensures{result==21 || result==22 || result==255}
{
 let mut first:Vec<u8>=vec_empty::<u8>();
 let mut second:Vec<u8>=vec_empty::<u8>();
 let first_ready:bool=vec_try_reserve(&mut first,1);
 if first_ready {} else {vec_drop(second);vec_drop(first);return 21;}
 let stored:bool=vec_try_push(&mut first,255);
 if stored {} else {vec_drop(second);vec_drop(first);return 99;}
 let peer_ready:bool=vec_try_reserve(&mut second,1);
 if peer_ready {} else {vec_drop(second);vec_drop(first);return 22;}
 let zero:bool=vec_try_push(&mut second,0);
 if zero {} else {vec_drop(second);vec_drop(first);return 99;}
 let moved:Vec<u8>=first;
 let a:u8=vec_at(&moved,0);
 let b:u8=vec_at(&second,0);
 vec_drop(second);
 vec_drop(moved);
 if a==255 && b==0 {return 255;}
 return 99;
}
"#;

// This source is intentionally provable in the larger proof-only profile:
// the native bounded admission must reject its four potential growth sites.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const TOO_MANY_GROWTH_SITES: &str = r#"
#[verified]
fn main()->u8 effects [Alloc]
ensures{result==91}
{
 let mut v:Vec<u8>=vec_empty::<u8>();
 let a:bool=vec_try_reserve(&mut v,1);
 let b:bool=vec_try_reserve(&mut v,2);
 let c:bool=vec_try_reserve(&mut v,3);
 let d:bool=vec_try_reserve(&mut v,4);
 vec_drop(v);
 return 91;
}
"#;

fn run(command: &str, source: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .arg(command)
        .arg(source)
        .args(args)
        .output()
        .unwrap()
}
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn rejected(output: Output) {
    assert!(!output.status.success(), "{:?}", output.stdout);
    assert!(output.stdout.is_empty(), "{:?}", output.stdout);
}
fn text(output: &Output) -> String {
    format!(
        "stdout: {}
stderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn build(source: &Path, output: &Path) -> Output {
    run(
        "build",
        source,
        &["--profile", "resource", "-o", output.to_str().unwrap()],
    )
}

#[test]
fn explicit_profile_syntax_is_strict_and_build_only() {
    let dir = tempfile::tempdir().unwrap();
    // An invalid source makes accidental parsing/dispatch distinguishable
    // from a usage rejection (exit status 2; no source diagnostics).
    let source = dir.path().join("input.rb");
    fs::write(&source, "@").unwrap();
    let output = dir.path().join("out");
    let out = output.to_str().unwrap();
    for args in [
        vec!["--profile"],
        vec!["--profile", "resource"],
        vec!["--profile", "unknown", "-o", out],
        vec!["--profile=resource", "-o", out],
        vec!["--profile", "resource", "--profile", "resource", "-o", out],
        vec!["--profile", "resource", "-o", out, "-o", out],
        vec!["--profile", "resource", "-o"],
        vec!["--profile", "resource", "-o", ""],
        vec!["-o", "--profile", "resource"],
        vec!["--profile", "resource", "-o", out, "--entry", "main"],
        vec!["--profile", "resource", "-o", out, "--json"],
        vec!["--profile", "resource", "-o", out, "other.rb"],
    ] {
        let rejected = run("build", &source, &args);
        assert_eq!(
            rejected.status.code(),
            Some(2),
            "{args:?}: {}",
            text(&rejected)
        );
        assert!(rejected.stdout.is_empty());
        assert!(!output.exists());
        assert!(!source.with_extension("").exists());
    }
    for action in [
        "verify",
        "verify-resource",
        "verify-sequence",
        "build-linear",
        "build-object",
        "build-line-stdio",
        "build-stream-report",
        "run",
        "validate",
    ] {
        let rejected = run(action, &source, &["--profile", "resource"]);
        assert_eq!(
            rejected.status.code(),
            Some(2),
            "{action}: {}",
            text(&rejected)
        );
        assert!(
            String::from_utf8_lossy(&rejected.stderr)
                .contains("--profile is supported only by build")
        );
    }
    let no_source = Command::new(env!("CARGO_BIN_EXE_rable"))
        .args(["build", "--profile", "resource", "-o", out])
        .output()
        .unwrap();
    assert_eq!(no_source.status.code(), Some(2));
    assert!(!output.exists());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn explicit_resource_build_two_different_sources_and_default_is_not_changed() {
    let dir = tempfile::tempdir().unwrap();
    for (name, source_text, model_description, native_status, reverse_flags) in [
        (
            "fresh",
            FRESH_READER,
            "2 modeled allocation histories (maximum 1 positive reserve sites), modeled exit statuses [17, 173]",
            173,
            false,
        ),
        (
            "moved",
            DISTINCT_MOVED_OWNERS,
            "4 modeled allocation histories (maximum 2 positive reserve sites), modeled exit statuses [21, 22, 255]",
            255,
            true,
        ),
    ] {
        let source = dir.path().join(format!("{name}.rb"));
        let output = dir.path().join(name);
        fs::write(&source, source_text).unwrap();
        let proved = run("verify-resource", &source, &["--json"]);
        assert!(proved.status.success(), "{}", text(&proved));
        assert!(
            String::from_utf8_lossy(&proved.stdout).contains(
                "\"admitted\":false,\"proof_verified\":true,\"execution_supported\":false"
            )
        );
        let built = if reverse_flags {
            run(
                "build",
                &source,
                &["-o", output.to_str().unwrap(), "--profile", "resource"],
            )
        } else {
            build(&source, &output)
        };
        // Build command status is success, not the generated program's
        // source-level value (including the full legitimate value 255).
        assert_eq!(built.status.code(), Some(0), "{}", text(&built));
        let report = String::from_utf8(built.stdout).unwrap();
        assert!(report.contains("resource profile;"), "{report}");
        assert!(report.contains(model_description), "{report}");
        assert!(
            report.contains(&format!("modeled all-available exit {native_status}")),
            "{report}"
        );
        assert!(
            report.contains("no generated process during compilation"),
            "{report}"
        );
        assert!(report.contains("not a physical heap trace"), "{report}");
        let bytes = fs::read(&output).unwrap();
        assert!(bytes.starts_with(b"\x7fELF"));
        use std::os::unix::fs::PermissionsExt;
        assert_ne!(
            fs::metadata(&output).unwrap().permissions().mode() & 0o111,
            0
        );
        // Existing paths remain untouched by the same explicit command.
        rejected(build(&source, &output));
        assert_eq!(fs::read(&output).unwrap(), bytes);
    }
    // A truly compositional owner-return program does not silently enter the
    // resource profile via the legacy default build.
    let denied = dir.path().join("legacy-fresh");
    rejected(run(
        "build",
        &dir.path().join("fresh.rb"),
        &["-o", denied.to_str().unwrap()],
    ));
    assert!(!denied.exists());
    // Existing ordinary scalar/default output still works with no profile.
    let ordinary = dir.path().join("ordinary.rb");
    fs::write(
        &ordinary,
        "#[verified] fn main()->u8 ensures{result==7} {return 7;}",
    )
    .unwrap();
    let ordinary_build = run("build", &ordinary, &[]);
    assert_eq!(
        ordinary_build.status.code(),
        Some(0),
        "{}",
        text(&ordinary_build)
    );
    assert!(
        fs::read(ordinary.with_extension(""))
            .unwrap()
            .starts_with(b"\x7fELF")
    );
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn proof_and_admission_failures_never_publish_or_fall_back() {
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("not-created");
    let source = dir.path().join("false.rb");
    fs::write(
        &source,
        FRESH_READER.replace("result==17 || result==173", "result==1"),
    )
    .unwrap();
    let bad = build(&source, &output);
    assert!(String::from_utf8_lossy(&bad.stderr).contains("resource"));
    rejected(bad);
    assert!(!output.exists());
    let source = dir.path().join("four.rb");
    fs::write(&source, TOO_MANY_GROWTH_SITES).unwrap();
    let proof = run("verify-resource", &source, &["--json"]);
    assert!(proof.status.success(), "{}", text(&proof));
    rejected(build(&source, &output));
    assert!(!output.exists());
    // An ordinary scalar-only source and modular source cannot bypass the
    // resource loader/proof by falling back to ordinary build.
    let scalar = dir.path().join("scalar.rb");
    fs::write(
        &scalar,
        "#[verified] fn main()->u8 ensures{true} {return 42;}",
    )
    .unwrap();
    rejected(build(&scalar, &output));
    assert!(!output.exists());
    let modular = dir.path().join("module.rb");
    fs::write(&modular, format!("mod helper;\n{FRESH_READER}")).unwrap();
    fs::write(dir.path().join("helper.rb"), "").unwrap();
    rejected(build(&modular, &output));
    assert!(!output.exists());
    let path = dir.path().join("nonexistent.rb");
    rejected(build(&path, &output));
    assert!(!output.exists());

    // Refuse existing and dangling outputs, even before a bad source parse,
    // and never create missing output parent directories.
    let source = dir.path().join("valid.rb");
    fs::write(&source, FRESH_READER).unwrap();
    let existing = dir.path().join("existing");
    fs::write(&existing, b"sentinel").unwrap();
    let bad = build(&path, &existing);
    assert!(String::from_utf8_lossy(&bad.stderr).contains("output already exists"));
    rejected(bad);
    assert_eq!(fs::read(&existing).unwrap(), b"sentinel");
    let dangling = dir.path().join("dangling");
    let target = dir.path().join("missing-target");
    std::os::unix::fs::symlink(&target, &dangling).unwrap();
    rejected(build(&source, &dangling));
    assert_eq!(fs::read_link(&dangling).unwrap(), target);
    assert!(!target.exists());
    let parent = dir.path().join("absent-parent");
    rejected(build(&source, &parent.join("exe")));
    assert!(!parent.exists());
}

// Original profile syntax keeps the same loader/proof/report and output
// mode. The producer is explicitly selected without a separate route flag.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn build_own_profile(source: &Path, output: &Path) -> Output {
    run(
        "build",
        source,
        &[
            "--backend",
            "own-o0",
            "--profile",
            "resource",
            "-o",
            output.to_str().unwrap(),
        ],
    )
}

#[test]
fn own_resource_profile_syntax_is_explicit_and_never_uses_an_ordinary_route() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("input.rb");
    fs::write(&source, "@").unwrap();
    let output = dir.path().join("out");
    let out = output.to_str().unwrap();
    for args in [
        vec!["--backend", "own-o0", "--profile", "resource"],
        vec![
            "--backend",
            "own-o0",
            "--profile",
            "resource",
            "--o0-route",
            "byte-resource",
            "-o",
            out,
        ],
        vec![
            "--backend",
            "own-o0",
            "--profile",
            "resource",
            "--backend",
            "own-o0",
            "-o",
            out,
        ],
        vec![
            "--backend",
            "own-o0",
            "--profile",
            "resource",
            "--profile",
            "resource",
            "-o",
            out,
        ],
        vec!["--backend", "own-o0", "-o", out],
    ] {
        let result = run("build", &source, &args);
        assert_eq!(result.status.code(), Some(2), "{}", text(&result));
        assert!(result.stdout.is_empty());
        assert!(!output.exists());
    }
    for unsupported in ["file-prefix", "file-fold", "file-report"] {
        let result = run(
            "build",
            &source,
            &["--backend", "own-o0", "--profile", unsupported, "-o", out],
        );
        assert_eq!(result.status.code(), Some(2), "{}", text(&result));
        assert!(result.stdout.is_empty());
        assert!(!output.exists());
    }
    // These are distinct explicit own profiles. Their malformed source must
    // reach the original parser (not an ordinary-route usage error), even
    // when the particular producer feature is disabled.
    for profile in ["text", "scoped-loan", "heap-map", "typed-sequence"] {
        let result = run(
            "build",
            &source,
            &["--backend", "own-o0", "--profile", profile, "-o", out],
        );
        assert_eq!(
            result.status.code(),
            Some(1),
            "{profile}: {}",
            text(&result)
        );
        assert!(result.stdout.is_empty());
        let diagnostic = String::from_utf8_lossy(&result.stderr);
        let expected = if profile == "heap-map" {
            "heap-map rejected: map proof: Projection(Syntax("
        } else {
            "syntax:"
        };
        assert!(diagnostic.contains(expected), "{profile}: {diagnostic}");
        assert!(
            diagnostic.contains("unexpected character '@'"),
            "{profile}: {diagnostic}"
        );
        assert!(!output.exists());
    }
    for action in ["run", "validate", "verify", "build-linear"] {
        let result = run(
            action,
            &source,
            &["--backend", "own-o0", "--profile", "resource", "-o", out],
        );
        assert_eq!(result.status.code(), Some(2), "{}", text(&result));
        assert!(!output.exists());
    }
}

#[cfg(all(
    not(feature = "own-o0-resource-experimental"),
    target_os = "linux",
    target_arch = "x86_64"
))]
#[test]
fn own_resource_profile_feature_off_still_checks_original_source_and_destination() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("source.rb");
    let output = dir.path().join("out");
    fs::write(&source, FRESH_READER).unwrap();
    let unavailable = build_own_profile(&source, &output);
    assert!(
        String::from_utf8_lossy(&unavailable.stderr)
            .contains("own O0 build --profile resource unavailable")
    );
    rejected(unavailable);
    assert!(!output.exists());
    fs::write(
        &source,
        FRESH_READER.replace("result==17 || result==173", "result==1"),
    )
    .unwrap();
    let bad = build_own_profile(&source, &output);
    assert!(!String::from_utf8_lossy(&bad.stderr).contains("unavailable"));
    rejected(bad);
    assert!(!output.exists());
    fs::write(&output, b"existing").unwrap();
    let existing = build_own_profile(&dir.path().join("missing.rb"), &output);
    assert!(String::from_utf8_lossy(&existing.stderr).contains("output already exists"));
    rejected(existing);
    assert_eq!(fs::read(output).unwrap(), b"existing");
}

#[cfg(all(
    feature = "own-o0-resource-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
#[test]
fn own_resource_profile_original_two_sources_exact_reports_and_0500_without_launch() {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().unwrap();
    for (n, input, description, status) in [
        (
            "fresh",
            FRESH_READER,
            "2 modeled allocation histories (maximum 1 positive reserve sites), modeled exit statuses [17, 173]",
            173,
        ),
        (
            "moved",
            DISTINCT_MOVED_OWNERS,
            "4 modeled allocation histories (maximum 2 positive reserve sites), modeled exit statuses [21, 22, 255]",
            255,
        ),
    ] {
        let source = dir.path().join(format!("{n}.rb"));
        let output = dir.path().join(n);
        fs::write(&source, input).unwrap();
        let own = build_own_profile(&source, &output);
        assert_eq!(own.status.code(), Some(0), "{}", text(&own));
        assert!(own.stderr.is_empty());
        let report = String::from_utf8(own.stdout.clone()).unwrap();
        assert!(report.contains(description), "{report}");
        assert!(report.contains(&format!("modeled all-available exit {status}")));
        assert!(
            report.contains("modeled events")
                && report.contains("allocation responses")
                && report.contains("retired owners")
                && report.contains("accepted owner returns")
        );
        let bytes = fs::read(&output).unwrap();
        assert!(bytes.starts_with(b"\x7fELF"));
        assert_eq!(
            fs::metadata(&output).unwrap().permissions().mode() & 0o7777,
            0o500
        );
        rejected(build_own_profile(&source, &output));
        assert_eq!(fs::read(&output).unwrap(), bytes);
        #[cfg(feature = "legacy-cranelift")]
        {
            // Same original destination and exact stdout fields, independent
            // producer; the original legacy resource gate does not launch.
            fs::remove_file(&output).unwrap();
            let legacy = build(&source, &output);
            assert_eq!(legacy.status.code(), Some(0), "{}", text(&legacy));
            assert_eq!(legacy.stdout, own.stdout);
            assert!(legacy.stderr.is_empty());
            assert_eq!(
                fs::metadata(&output).unwrap().permissions().mode() & 0o7777,
                0o500
            );
        }
        #[cfg(not(feature = "legacy-cranelift"))]
        {
            let other = dir.path().join(format!("legacy-{n}"));
            let declined = build(&source, &other);
            assert!(String::from_utf8_lossy(&declined.stderr).contains("legacy native"));
            rejected(declined);
            assert!(!other.exists());
        }
    }
}

#[cfg(all(
    feature = "own-o0-resource-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
#[test]
fn own_resource_profile_preserves_proof_bounds_diagnostics_and_no_clobber_without_retry() {
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("out");
    let source = dir.path().join("source.rb");
    for input in [
        FRESH_READER.replace("result==17 || result==173", "result==1"),
        TOO_MANY_GROWTH_SITES.to_owned(),
        "#[verified] fn main()->u8 ensures{true} {return 42;}".to_owned(),
        format!("mod helper;\n{FRESH_READER}"),
    ] {
        fs::write(&source, input).unwrap();
        let own = build_own_profile(&source, &output);
        #[cfg(feature = "legacy-cranelift")]
        {
            let legacy = build(&source, &output);
            assert_eq!(own.status.code(), legacy.status.code());
            assert_eq!(own.stderr, legacy.stderr);
        }
        rejected(own);
        assert!(!output.exists());
    }
    let missing = dir.path().join("missing.rb");
    rejected(build_own_profile(&missing, &output));
    fs::write(&output, b"sentinel").unwrap();
    let existing = build_own_profile(&missing, &output);
    assert!(String::from_utf8_lossy(&existing.stderr).contains("output already exists"));
    rejected(existing);
    assert_eq!(fs::read(&output).unwrap(), b"sentinel");
    fs::write(&source, FRESH_READER).unwrap();
    let dangling = dir.path().join("dangling");
    std::os::unix::fs::symlink(&missing, &dangling).unwrap();
    rejected(build_own_profile(&source, &dangling));
    assert_eq!(fs::read_link(&dangling).unwrap(), missing);
    let absent = dir.path().join("absent");
    rejected(build_own_profile(&source, &absent.join("out")));
    assert!(!absent.exists());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 3);
}
