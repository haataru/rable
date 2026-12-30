//! Original explicit own scoped-loan CLI; only the compiler is invoked.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

const SINGLE: &str = r#"
#[verified] fn inspect(v:&Vec<u8>) effects [Alloc] ensures{true} {let n:u64=vec_len(v);return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==91}
{let values:Vec<u8>=vec_empty::<u8>();inspect(&values);vec_drop(values);return 91;}
"#;
const PAIR: &str = r#"
#[verified] fn inspect(a:&Vec<u8>,b:&mut Vec<i16>) effects [Alloc] ensures{true}
{let n:u64=vec_len(a);let ok:bool=vec_try_reserve(b,1);if ok{let added:bool=vec_try_push(b,-19);}else{}return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==92}
{let a:Vec<u8>=vec_empty::<u8>();let mut b:Vec<i16>=vec_empty::<i16>();inspect(&a,&mut b);vec_drop(a);vec_drop(b);return 92;}
"#;
fn cmd(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap()
}
fn own(dir: &Path) -> Output {
    cmd(
        dir,
        &[
            "build",
            "main.rb",
            "--backend",
            "own-o0",
            "--profile",
            "scoped-loan",
            "-o",
            "out",
        ],
    )
}
#[test]
fn own_scoped_profile_rejects_mixed_route_and_missing_output() {
    let dir = tempfile::tempdir().unwrap();
    for args in [
        &[
            "build",
            "main.rb",
            "--backend",
            "own-o0",
            "--profile",
            "scoped-loan",
            "--o0-route",
            "closed-width",
            "-o",
            "out",
        ][..],
        &[
            "build",
            "main.rb",
            "--backend",
            "own-o0",
            "--profile",
            "scoped-loan",
        ][..],
        &[
            "run",
            "main.rb",
            "--backend",
            "own-o0",
            "--profile",
            "scoped-loan",
        ][..],
    ] {
        let output = cmd(dir.path(), args);
        assert_eq!(output.status.code(), Some(2));
        assert!(output.stdout.is_empty());
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}
#[cfg(not(feature = "own-o0-scoped-profile-experimental"))]
#[test]
fn own_scoped_profile_disabled_after_original_proof_checks_no_fallback() {
    let dir = tempfile::tempdir().unwrap();
    let main = dir.path().join("main.rb");
    for source in [SINGLE, PAIR] {
        fs::write(&main, source).unwrap();
        let output = own(dir.path());
        assert_eq!(output.status.code(), Some(1));
        assert!(
            String::from_utf8_lossy(&output.stderr)
                .contains("own O0 scoped-loan profile unavailable")
        );
        assert!(!dir.path().join("out").exists());
    }
    fs::write(&main, SINGLE.replace("result==91", "result==90")).unwrap();
    let output = own(dir.path());
    assert_eq!(output.status.code(), Some(1));
    assert!(!String::from_utf8_lossy(&output.stderr).contains("profile unavailable"));
    fs::write(dir.path().join("out"), b"already-here").unwrap();
    let output = own(dir.path());
    assert!(String::from_utf8_lossy(&output.stderr).contains("output already exists"));
    assert_eq!(fs::read(dir.path().join("out")).unwrap(), b"already-here");
}
#[cfg(feature = "own-o0-scoped-profile-experimental")]
#[test]
fn own_scoped_profile_exact_original_reports_mode_and_no_clobber() {
    use std::os::unix::fs::PermissionsExt;
    for (source, status, counts) in [
        (SINGLE, 91, "1 complete and 0 shorter"),
        (PAIR, 92, "2 complete and 1 shorter"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let main = dir.path().join("main.rb");
        let output = dir.path().join("out");
        fs::write(&main, source).unwrap();
        let own_output = own(dir.path());
        assert!(
            own_output.status.success(),
            "{}",
            String::from_utf8_lossy(&own_output.stderr)
        );
        let report = String::from_utf8(own_output.stdout).unwrap();
        assert!(report.contains(counts));
        assert!(report.contains(&format!("modeled ordinary exit {status}")));
        assert!(report.contains("did not execute the generated ELF"));
        let bytes = fs::read(&output).unwrap();
        assert_eq!(&bytes[..4], b"\x7fELF");
        assert_eq!(
            fs::symlink_metadata(&output).unwrap().permissions().mode() & 0o7777,
            0o500
        );
        assert!(!own(dir.path()).status.success());
        assert_eq!(fs::read(&output).unwrap(), bytes);
        #[cfg(feature = "legacy-cranelift")]
        {
            let legacy = cmd(
                dir.path(),
                &[
                    "build",
                    "main.rb",
                    "--profile",
                    "scoped-loan",
                    "-o",
                    "legacy",
                ],
            );
            assert!(
                legacy.status.success(),
                "{}",
                String::from_utf8_lossy(&legacy.stderr)
            );
            assert_eq!(
                String::from_utf8(legacy.stdout).unwrap(),
                report.replace("built out:", "built legacy:")
            );
        }
        #[cfg(not(feature = "legacy-cranelift"))]
        {
            let legacy = cmd(
                dir.path(),
                &[
                    "build",
                    "main.rb",
                    "--profile",
                    "scoped-loan",
                    "-o",
                    "legacy",
                ],
            );
            assert!(!legacy.status.success());
            assert!(!dir.path().join("legacy").exists());
        }
    }
}
#[cfg(feature = "own-o0-scoped-profile-experimental")]
#[test]
fn own_scoped_profile_rejects_false_contract_broader_dormant_alias_and_dangling_output() {
    use std::os::unix::fs::symlink;
    let dir = tempfile::tempdir().unwrap();
    let main = dir.path().join("main.rb");
    let output = dir.path().join("out");
    let broader = SINGLE
        .replace("fn inspect(v:&Vec<u8>)", "fn inspect(v:&Vec<u8>, item:u8)")
        .replace("inspect(&values)", "inspect(&values,0)");
    let dormant = PAIR.replace("#[verified] fn main", "#[verified] fn one(v:&Vec<u8>) effects [Alloc] ensures{true} {let n:u64=vec_len(v);return;}\n#[verified] fn main");
    let alias = PAIR
        .replace("Vec<i16>", "Vec<u8>")
        .replace("vec_empty::<i16>()", "vec_empty::<u8>()")
        .replace("-19", "19")
        .replace("inspect(&a,&mut b)", "inspect(&b,&mut b)");
    for source in [
        SINGLE.replace("result==91", "result==90"),
        broader,
        dormant,
        alias,
    ] {
        fs::write(&main, source).unwrap();
        let result = own(dir.path());
        assert_eq!(result.status.code(), Some(1));
        assert!(result.stdout.is_empty());
        assert!(fs::symlink_metadata(&output).is_err());
    }
    symlink("missing", &output).unwrap();
    fs::write(&main, SINGLE.replace("result==91", "result==90")).unwrap();
    let result = own(dir.path());
    assert!(String::from_utf8_lossy(&result.stderr).contains("output already exists"));
    assert_eq!(fs::read_link(&output).unwrap(), Path::new("missing"));
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 2);
}
