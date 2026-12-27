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
