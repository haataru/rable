//! The explicit typed sequence CLI route checks the native subset separately
//! from proof-only verification. Positive tests observe the builder gate and
//! published file; they do not execute the generated image a second time.
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const SCALAR: &str = r#"
#[verified] fn main()->u8 effects [Alloc]
ensures{result==13 || result==29 || result==73}
{
 let mut values:Vec<i16>=vec_empty::<i16>();
 let ready:bool=vec_try_reserve(&mut values,1);
 if ready {} else {vec_drop(values);return 13;}
 let added:bool=vec_try_push(&mut values,-12345);
 if added {} else {vec_drop(values);return 99;}
 let grown:bool=vec_try_reserve(&mut values,2);
 if grown {
   let added_next:bool=vec_try_push(&mut values,32767);
   if added_next {} else {vec_drop(values);return 99;}
   let moved:Vec<i16>=values;
   let first:i16=vec_at(&moved,0);
   let second:i16=vec_at(&moved,1);
   let count:u64=vec_len(&moved);
   vec_drop(moved);return 73;
 } else {
   let retained:i16=vec_at(&values,0);
   vec_drop(values);return 29;
 }
}
"#;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const NOMINALS: &str = r#"
struct Reading { code:u8, present:bool, value:i16 }
struct Limit { code:u8, present:bool, value:i16 }
#[verified] fn main()->u8 effects [Alloc]
ensures{result==31 || result==37 || result==149}
{
 let mut readings:Vec<Reading>=vec_empty::<Reading>();
 let mut limits:Vec<Limit>=vec_empty::<Limit>();
 let ready:bool=vec_try_reserve(&mut readings,1);
 if ready {} else {vec_drop(limits);vec_drop(readings);return 31;}
 let item:Reading=new Reading{code:149,present:true,value:-32768};
 let stored:bool=vec_try_push(&mut readings,item);
 if stored {} else {vec_drop(limits);vec_drop(readings);return 99;}
 let peer_ready:bool=vec_try_reserve(&mut limits,1);
 if peer_ready {} else {vec_drop(limits);vec_drop(readings);return 37;}
 let limit:Limit=new Limit{code:0,present:false,value:32767};
 let peer_stored:bool=vec_try_push(&mut limits,limit);
 if peer_stored {} else {vec_drop(limits);vec_drop(readings);return 99;}
 let saved:Reading=vec_at(&readings,0);
 let bound:Limit=vec_at(&limits,0);
 if saved.present {} else {vec_drop(limits);vec_drop(readings);return 99;}
 if bound.present {vec_drop(limits);vec_drop(readings);return 99;} else {}
 vec_drop(limits);vec_drop(readings);
 return saved.code;
}
"#;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const ZERO: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==157}
{
 let mut values:Vec<i32>=vec_empty::<i32>();
 let ready:bool=vec_try_reserve(&mut values,0);
 if ready {} else {vec_drop(values);return 99;}
 let count:u64=vec_len(&values);
 vec_drop(values);
 return 157;
}
"#;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const TOO_WIDE: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==91}
{
 let mut values:Vec<i16>=vec_empty::<i16>();
 let ready:bool=vec_try_reserve(&mut values,33);
 vec_drop(values);return 91;
}
"#;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const TOO_MANY: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==91}
{
 let mut values:Vec<i16>=vec_empty::<i16>();
 let first:bool=vec_try_reserve(&mut values,1);
 let second:bool=vec_try_reserve(&mut values,2);
 let third:bool=vec_try_reserve(&mut values,3);
 let fourth:bool=vec_try_reserve(&mut values,4);
 vec_drop(values);return 91;
}
"#;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const ZERO_WIDTH: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==91}
{
 let values:Vec<[u8;0]>=vec_empty::<[u8;0]>();
 vec_drop(values);return 91;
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

fn text(output: &Output) -> String {
    format!(
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn build(source: &Path, output: &Path) -> Output {
    run(
        "build",
        source,
        &[
            "--profile",
            "typed-sequence",
            "-o",
            output.to_str().unwrap(),
        ],
    )
}

fn rejected(output: Output) {
    assert!(!output.status.success(), "{}", text(&output));
    assert!(output.stdout.is_empty(), "{}", text(&output));
}

#[test]
fn typed_profile_syntax_is_strict_without_source_parsing() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("input.rb");
    fs::write(&source, "@").unwrap();
    let output = dir.path().join("output");
    let out = output.to_str().unwrap();
    for args in [
        vec!["--profile"],
        vec!["--profile", "typed-sequence"],
        vec!["--profile", "unknown", "-o", out],
        vec!["--profile=typed-sequence", "-o", out],
        vec![
            "--profile",
            "typed-sequence",
            "--profile",
            "typed-sequence",
            "-o",
            out,
        ],
        vec![
            "--profile",
            "typed-sequence",
            "--profile",
            "resource",
            "-o",
            out,
        ],
        vec![
            "--profile",
            "resource",
            "--profile",
            "typed-sequence",
            "-o",
            out,
        ],
        vec!["--profile", "typed-sequence", "-o", out, "-o", out],
        vec!["--profile", "typed-sequence", "-o"],
        vec!["--profile", "typed-sequence", "-o", ""],
        vec!["-o", "--profile", "typed-sequence"],
        vec!["--profile", "typed-sequence", "-o", out, "--entry", "main"],
        vec!["--profile", "typed-sequence", "-o", out, "--json"],
        vec!["--profile", "typed-sequence", "-o", out, "other.rb"],
    ] {
        let invalid = run("build", &source, &args);
        assert_eq!(
            invalid.status.code(),
            Some(2),
            "{args:?}: {}",
            text(&invalid)
        );
        assert!(invalid.stdout.is_empty());
        assert!(!output.exists());
        assert!(!source.with_extension("").exists());
    }
    for command in [
        "verify",
        "verify-resource",
        "verify-sequence",
        "verify-sequence-module",
        "build-linear",
        "build-object",
        "build-stream-report",
        "run",
        "validate",
    ] {
        let invalid = run(command, &source, &["--profile", "typed-sequence"]);
        assert_eq!(
            invalid.status.code(),
            Some(2),
            "{command}: {}",
            text(&invalid)
        );
        assert!(
            String::from_utf8_lossy(&invalid.stderr)
                .contains("--profile is supported only by build")
        );
    }
    let no_source = Command::new(env!("CARGO_BIN_EXE_rable"))
        .args(["build", "--profile", "typed-sequence", "-o", out])
        .output()
        .unwrap();
    assert_eq!(no_source.status.code(), Some(2));
    assert!(!output.exists());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn assert_proof_only(source: &Path) {
    let verification = run("verify-sequence-module", source, &["--json"]);
    assert!(verification.status.success(), "{}", text(&verification));
    let report = String::from_utf8_lossy(&verification.stdout);
    assert!(
        report.contains("\"admitted\":false,\"proof_verified\":true,\"execution_supported\":false"),
        "{report}"
    );
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn typed_profile_builds_scalar_distinct_nominal_and_zero_growth() {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().unwrap();
    for (name, source_text, histories, growth, status, reverse_flags) in [
        ("scalar", SCALAR, 4, 2, 73, false),
        ("nominals", NOMINALS, 4, 2, 149, true),
        ("zero", ZERO, 1, 0, 157, false),
    ] {
        let source = dir.path().join(format!("{name}.rb"));
        let output = dir.path().join(name);
        fs::write(&source, source_text).unwrap();
        assert_proof_only(&source);
        assert!(!output.exists());
        let built = if reverse_flags {
            run(
                "build",
                &source,
                &[
                    "-o",
                    output.to_str().unwrap(),
                    "--profile",
                    "typed-sequence",
                ],
            )
        } else {
            build(&source, &output)
        };
        // CLI success is zero, independent of the exact source result.
        assert_eq!(built.status.code(), Some(0), "{}", text(&built));
        let report = String::from_utf8(built.stdout).unwrap();
        assert!(report.contains(&format!("typed-sequence profile; {histories} modeled allocation histories (maximum {growth} positive growth responses); controlled ordinary native exit {status}")), "{report}");
        assert!(report.contains("not a physical heap trace"), "{report}");
        let bytes = fs::read(&output).unwrap();
        assert!(bytes.starts_with(b"\x7fELF"));
        assert_ne!(
            fs::metadata(&output).unwrap().permissions().mode() & 0o111,
            0
        );
        rejected(build(&source, &output));
        assert_eq!(fs::read(&output).unwrap(), bytes);
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn typed_profile_rejects_larger_proofs_wrong_routes_and_no_clobber() {
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("not-created");
    let source = dir.path().join("large.rb");
    for outside in [TOO_WIDE, TOO_MANY, ZERO_WIDTH] {
        fs::write(&source, outside).unwrap();
        assert_proof_only(&source);
        rejected(build(&source, &output));
        assert!(!output.exists());
    }
    fs::write(
        &source,
        SCALAR.replace("result==13 || result==29 || result==73", "result==1"),
    )
    .unwrap();
    let false_proof = run("verify-sequence-module", &source, &["--json"]);
    assert!(!false_proof.status.success(), "{}", text(&false_proof));
    rejected(build(&source, &output));
    assert!(!output.exists());

    fs::write(&source, NOMINALS).unwrap();
    rejected(run("build", &source, &["-o", output.to_str().unwrap()]));
    rejected(run(
        "build",
        &source,
        &["--profile", "resource", "-o", output.to_str().unwrap()],
    ));
    assert!(!output.exists());
    fs::write(&source, format!("mod helper;\n{SCALAR}")).unwrap();
    fs::write(dir.path().join("helper.rb"), "").unwrap();
    rejected(build(&source, &output));
    assert!(!output.exists());

    let missing_source = dir.path().join("missing.rb");
    let existing = dir.path().join("sentinel");
    fs::write(&existing, b"sentinel").unwrap();
    let invalid = build(&missing_source, &existing);
    assert!(String::from_utf8_lossy(&invalid.stderr).contains("output already exists"));
    rejected(invalid);
    assert_eq!(fs::read(&existing).unwrap(), b"sentinel");
    fs::write(&source, ZERO).unwrap();
    let dangling = dir.path().join("dangling");
    let target = dir.path().join("missing-target");
    std::os::unix::fs::symlink(&target, &dangling).unwrap();
    rejected(build(&source, &dangling));
    assert_eq!(fs::read_link(&dangling).unwrap(), target);
    assert!(!target.exists());
    let absent_parent = dir.path().join("absent-parent");
    rejected(build(&source, &absent_parent.join("exe")));
    assert!(!absent_parent.exists());
    rejected(build(&missing_source, &output));
    assert!(!output.exists());
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
#[test]
fn typed_profile_has_no_other_host_backend() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("source.rb");
    let output = dir.path().join("output");
    let invalid = build(&source, &output);
    assert!(String::from_utf8_lossy(&invalid.stderr).contains("requires Linux x86-64"));
    rejected(invalid);
    assert!(!output.exists());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const COMPOSED_TAKE: &str = include_str!("../../../examples/closed-typed-sequence/take-return.rb");
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const COMPOSED_FRESH: &str = include_str!("../../../examples/closed-typed-sequence/fresh-owner.rb");

// Real CLI loader, not a direct codegen call and not the fixed private
// regression source. The build performs its controlled observation once;
// this integration test does NOT run the resulting file a second time.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn typed_profile_builds_composed_take_and_fresh_from_source_files() {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().unwrap();
    for (name, source_text, status) in [
        ("take-return", COMPOSED_TAKE, 173),
        ("fresh-owner", COMPOSED_FRESH, 181),
    ] {
        let source = dir.path().join(format!("{name}.rb"));
        let output = dir.path().join(name);
        fs::write(&source, source_text).unwrap();
        assert_proof_only(&source);
        assert!(!output.exists());
        let built = build(&source, &output);
        assert_eq!(built.status.code(), Some(0), "{}", text(&built));
        assert!(built.stderr.is_empty(), "{}", text(&built));
        let report = String::from_utf8(built.stdout).unwrap();
        let expected = format!(
            "built {}: typed-sequence profile; 4 modeled allocation histories (maximum 2 positive growth responses); controlled ordinary native exit {status}",
            output.display()
        );
        assert_eq!(report.lines().next(), Some(expected.as_str()), "{report}");
        assert!(report.contains("not a physical heap trace"), "{report}");
        let meta = fs::symlink_metadata(&output).unwrap();
        assert!(meta.is_file());
        assert_eq!(meta.permissions().mode() & 0o7777, 0o500);
        let bytes = fs::read(&output).unwrap();
        assert!(bytes.starts_with(b"\x7fELF\x02\x01")); // ELF64 little-endian
        assert_eq!(u16::from_le_bytes([bytes[18], bytes[19]]), 62); // x86-64
        assert_eq!(fs::read_to_string(&source).unwrap(), source_text);
        let collision = build(&source, &output);
        assert!(String::from_utf8_lossy(&collision.stderr).contains("output already exists"));
        rejected(collision);
        assert_eq!(fs::read(&output).unwrap(), bytes);
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 4);
}

// No host child can follow a rejected proof/graph or destination preflight.
// A source-only proof of a larger reserve must not silently retry another
// build profile to get an executable.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn typed_composed_profile_rejects_outside_graph_false_contract_and_collisions() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("source.rb");
    let output = dir.path().join("not-created");
    let outside = COMPOSED_TAKE
        .replace("proof_cap(result)==2", "proof_cap(result)==17")
        .replace(
            "vec_try_reserve(&mut buffer,2)",
            "vec_try_reserve(&mut buffer,17)",
        );
    assert_ne!(outside, COMPOSED_TAKE);
    fs::write(&source, &outside).unwrap();
    assert_proof_only(&source);
    let result = build(&source, &output);
    assert!(
        String::from_utf8_lossy(&result.stderr).contains("composed typed byte graph"),
        "{}",
        text(&result)
    );
    rejected(result);
    assert!(!output.exists());
    assert!(!source.with_extension("").exists());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);

    let false_contract = COMPOSED_FRESH.replace("result==17 || result==181", "result==1");
    assert_ne!(false_contract, COMPOSED_FRESH);
    fs::write(&source, false_contract).unwrap();
    let proof = run("verify-sequence-module", &source, &["--json"]);
    assert!(!proof.status.success(), "{}", text(&proof));
    rejected(build(&source, &output));
    assert!(!output.exists());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);

    fs::write(&source, COMPOSED_FRESH).unwrap();
    let existing = dir.path().join("sentinel");
    fs::write(&existing, b"untouched").unwrap();
    let result = build(&source, &existing);
    assert!(String::from_utf8_lossy(&result.stderr).contains("output already exists"));
    rejected(result);
    assert_eq!(fs::read(&existing).unwrap(), b"untouched");
    let dangling = dir.path().join("dangling");
    let target = dir.path().join("absent");
    std::os::unix::fs::symlink(&target, &dangling).unwrap();
    rejected(build(&source, &dangling));
    assert_eq!(fs::read_link(&dangling).unwrap(), target);
    assert!(!target.exists());
    assert!(!output.exists());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 3);
}

#[test]
fn typed_profile_help_names_closed_owner_helpers() {
    let help = Command::new(env!("CARGO_BIN_EXE_rable"))
        .args(["build", "--help"])
        .output()
        .unwrap();
    assert!(help.status.success(), "{}", text(&help));
    let report = String::from_utf8_lossy(&help.stdout);
    assert!(
        report.contains("typed-sequence") && report.contains("fresh-owner and Take/return helpers"),
        "{}",
        text(&help)
    );
    assert!(
        report.contains("Never overwrites an existing output."),
        "{report}"
    );
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const POP_STATUS: &str = include_str!("../../../examples/closed-typed-sequence/pop-status.rb");
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const REPLACE_SAMPLE: &str =
    include_str!("../../../examples/closed-typed-sequence/replace-sample.rb");

/// The builder observes each retained candidate once; never launch the published copy here.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn typed_profile_builds_one_frame_pop_and_replace_from_source_files() {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().unwrap();
    for (name, source_text, profile, expected) in [
        ("pop-status", POP_STATUS, "pop-only", 93),
        ("replace-sample", REPLACE_SAMPLE, "replace-only", 137),
    ] {
        let path = dir.path().join(format!("{name}.rb"));
        let output = dir.path().join(name);
        fs::write(&path, source_text).unwrap();
        assert_proof_only(&path);
        let built = build(&path, &output);
        assert_eq!(built.status.code(), Some(0), "{}", text(&built));
        assert!(built.stderr.is_empty(), "{}", text(&built));
        let report = String::from_utf8(built.stdout).unwrap();
        let summary = format!(
            "built {}: typed-sequence profile, {profile}; 2 full modeled allocation histories (maximum 1 positive growth responses), 0 shorter complete and 1 shorter incomplete histories; controlled ordinary native exit {expected}",
            output.display()
        );
        assert_eq!(report.lines().next(), Some(summary.as_str()), "{report}");
        let bytes = fs::read(&output).unwrap();
        assert!(bytes.starts_with(b"\x7fELF\x02\x01"));
        assert_eq!(u16::from_le_bytes([bytes[18], bytes[19]]), 62);
        assert_eq!(
            fs::symlink_metadata(&output).unwrap().permissions().mode() & 0o7777,
            0o500
        );
        rejected(build(&path, &output));
        assert_eq!(fs::read(&output).unwrap(), bytes);
        assert_eq!(fs::read_to_string(path).unwrap(), source_text);
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 4);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const MIXED_STATUS: &str = include_str!("../../../examples/closed-typed-sequence/mixed-status.rb");

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn typed_profile_builds_mixed_without_running_generated_elf() {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("mixed.rb");
    let output = dir.path().join("mixed");
    fs::write(&source, MIXED_STATUS).unwrap();
    assert_proof_only(&source);
    let built = build(&source, &output);
    assert_eq!(built.status.code(), Some(0), "{}", text(&built));
    assert!(built.stderr.is_empty(), "{}", text(&built));
    let report = String::from_utf8(built.stdout).unwrap();
    let summary = format!(
        "built {}: typed-sequence profile, mixed; 2 full modeled allocation histories (maximum 1 positive growth responses), 0 shorter complete and 1 shorter incomplete histories; modeled normal exit 41",
        output.display()
    );
    assert_eq!(report.lines().next(), Some(summary.as_str()), "{report}");
    assert!(report.contains("No generated process was executed during compilation."));
    assert!(!report.contains("controlled ordinary native exit"));
    let bytes = fs::read(&output).unwrap();
    assert!(bytes.starts_with(b"\x7fELF\x02\x01"));
    assert_eq!(u16::from_le_bytes([bytes[18], bytes[19]]), 62);
    assert_eq!(
        fs::symlink_metadata(&output).unwrap().permissions().mode() & 0o7777,
        0o500
    );
    rejected(build(&source, &output));
    assert_eq!(fs::read(&output).unwrap(), bytes);
    assert_eq!(fs::read_to_string(source).unwrap(), MIXED_STATUS);
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 2);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn typed_mutation_rejects_mixed_dormant_sites_excess_capacity_and_false_contract() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("input.rb");
    let output = dir.path().join("program");
    let mixed = POP_STATUS.replace("match vec_try_pop", "let dormant:bool=false; if dormant { let oversized:bool=vec_try_reserve(&mut codes,65); match vec_try_replace(&mut codes,0,9){ Option::<u8>::Some(prior)=>{}, Option::<u8>::None=>{}, } } else {} match vec_try_pop");
    assert_ne!(mixed, POP_STATUS);
    for (src, diagnostic) in [
        (mixed, "typed Mixed byte graph"),
        (
            REPLACE_SAMPLE.replace("reserve(&mut rows,1)", "reserve(&mut rows,17)"),
            "typed Replace byte graph",
        ),
    ] {
        fs::write(&source, src).unwrap();
        assert_proof_only(&source);
        let built = build(&source, &output);
        assert!(
            String::from_utf8_lossy(&built.stderr).contains(diagnostic),
            "{}",
            text(&built)
        );
        rejected(built);
        assert!(!output.exists());
    }
    fs::write(
        &source,
        MIXED_STATUS.replace("result==17 || result==41", "result==99"),
    )
    .unwrap();
    let verify = run("verify-sequence-module", &source, &["--json"]);
    assert!(!verify.status.success(), "{}", text(&verify));
    rejected(build(&source, &output));
    assert!(!output.exists());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const COMPOSED_MIXED: &str =
    include_str!("../../../examples/closed-typed-sequence/composed-mixed.rb");

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn typed_profile_builds_composed_mixed_without_running_generated_elf() {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().unwrap();
    for (i, (source_text, status)) in [
        (COMPOSED_MIXED.to_owned(), 41),
        (
            COMPOSED_MIXED
                .replace("Sample", "Reading")
                .replace("Peer", "Witness")
                .replace("41", "37")
                .replace("173", "174"),
            37,
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let source = dir.path().join(format!("composed-{i}.rb"));
        let output = dir.path().join(format!("composed-{i}"));
        fs::write(&source, &source_text).unwrap();
        assert_proof_only(&source);
        let built = build(&source, &output);
        assert!(built.status.success(), "{}", text(&built));
        assert!(built.stderr.is_empty(), "{}", text(&built));
        let report = String::from_utf8(built.stdout).unwrap();
        let summary = format!(
            "built {}: typed-sequence profile, composed-mixed; 8 full modeled allocation histories (maximum 3 positive growth responses), 4 shorter complete and 3 shorter incomplete histories; modeled normal exit {status}",
            output.display()
        );
        assert_eq!(report.lines().next(), Some(summary.as_str()), "{report}");
        assert!(report.contains("No generated process was executed during compilation."));
        assert!(!report.contains("controlled ordinary native exit"));
        let bytes = fs::read(&output).unwrap();
        assert!(bytes.starts_with(b"\x7fELF\x02\x01"));
        assert_eq!(u16::from_le_bytes([bytes[18], bytes[19]]), 62);
        assert_eq!(
            fs::symlink_metadata(&output).unwrap().permissions().mode() & 0o7777,
            0o500
        );
        rejected(build(&source, &output));
        assert_eq!(fs::read(&output).unwrap(), bytes);
        assert_eq!(fs::read_to_string(&source).unwrap(), source_text);
        let dangling = dir.path().join(format!("dangling-{i}"));
        std::os::unix::fs::symlink("missing", &dangling).unwrap();
        rejected(build(&source, &dangling));
        assert!(fs::symlink_metadata(&dangling).unwrap().is_symlink());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn typed_composed_mutation_rejects_one_kind_dynamic_and_false_contract_without_launch() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("input.rb");
    let output = dir.path().join("program");
    let one_kind=COMPOSED_MIXED.replace("\r\n","\n").replace("match vec_try_pop(&mut returned){\n        Option::<Sample>::Some(item)=>{let code:u8=item.code;vec_drop(returned);vec_drop(peers);return code;},\n        Option::<Sample>::None=>{vec_drop(returned);vec_drop(peers);return 99;},\n    }","let remaining:Sample=vec_at(&returned,0);let code:u8=remaining.code;vec_drop(returned);vec_drop(peers);return code;");
    let variable = COMPOSED_MIXED.replace(
        "match vec_try_replace(&mut buffer,0,next)",
        "let idx:u64=0;match vec_try_replace(&mut buffer,idx,next)",
    );
    for (src, diagnostic) in [
        (one_kind, "one-kind composed mutation is unsupported"),
        (variable, "composed mutation graph"),
    ] {
        fs::write(&source, src).unwrap();
        assert_proof_only(&source);
        let result = build(&source, &output);
        assert!(
            String::from_utf8_lossy(&result.stderr).contains(diagnostic),
            "{}",
            text(&result)
        );
        rejected(result);
        assert!(!output.exists());
    }
    fs::write(
        &source,
        COMPOSED_MIXED.replace("result==17 || result==19 || result==41", "result==99"),
    )
    .unwrap();
    assert!(
        !run("verify-sequence-module", &source, &["--json"])
            .status
            .success()
    );
    rejected(build(&source, &output));
    assert!(!output.exists());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
}
