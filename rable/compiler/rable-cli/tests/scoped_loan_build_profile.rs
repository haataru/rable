#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{fs, os::unix::fs::PermissionsExt, process::Command};

const SOURCE: &str = r#"
#[verified] fn inspect(v:&Vec<u8>) effects [Alloc] ensures{true} {let n:u64=vec_len(v);return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==91}
{let values:Vec<u8>=vec_empty::<u8>();inspect(&values);vec_drop(values);return 91;}
"#;

// Run only the compiler. The public scoped-loan profile itself deliberately
// never runs the generated application. Check the ELF artifact as bytes.
#[test]
fn scoped_loan_cli_build_publishes_only_model_validated_elf() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("input.rb");
    let output = dir.path().join("program");
    fs::write(&source, SOURCE).unwrap();
    let compile = || {
        Command::new(env!("CARGO_BIN_EXE_rable"))
            .arg("build")
            .arg(&source)
            .args(["--profile", "scoped-loan", "-o"])
            .arg(&output)
            .output()
            .unwrap()
    };
    let result = compile();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let text = String::from_utf8(result.stdout).unwrap();
    assert!(
        text.contains("modeled ordinary exit 91")
            && text.contains("did not execute the generated ELF")
    );
    let image = fs::read(&output).unwrap();
    assert_eq!(&image[..4], b"\x7fELF");
    assert_eq!(
        fs::symlink_metadata(&output).unwrap().permissions().mode() & 0o7777,
        0o500
    );
    assert!(!compile().status.success());
    assert_eq!(fs::read(&output).unwrap(), image);
}

#[test]
fn scoped_loan_cli_rejects_missing_output_broader_abi_and_false_contract() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("input.rb");
    let output = dir.path().join("forbidden");
    fs::write(&source, SOURCE).unwrap();
    let missing = Command::new(env!("CARGO_BIN_EXE_rable"))
        .arg("build")
        .arg(&source)
        .args(["--profile", "scoped-loan"])
        .output()
        .unwrap();
    assert_eq!(missing.status.code(), Some(2));
    assert!(!output.exists());
    let compile = || {
        Command::new(env!("CARGO_BIN_EXE_rable"))
            .arg("build")
            .arg(&source)
            .args(["--profile", "scoped-loan", "-o"])
            .arg(&output)
            .output()
            .unwrap()
    };
    let broader = SOURCE
        .replace("fn inspect(v:&Vec<u8>)", "fn inspect(v:&Vec<u8>, item:u8)")
        .replace("inspect(&values)", "inspect(&values,0)");
    for s in [broader, SOURCE.replace("result==91", "result==90")] {
        fs::write(&source, s).unwrap();
        assert!(!compile().status.success());
        assert!(fs::symlink_metadata(&output).is_err());
    }
}

#[test]
fn scoped_pair_cli_builds_distinct_mixed_loans_without_generated_host_launch() {
    let source_text = r#"
#[verified] fn inspect(a:&Vec<u8>,b:&mut Vec<i16>) effects [Alloc] ensures{true}
{let n:u64=vec_len(a);let ok:bool=vec_try_reserve(b,1);if ok{let added:bool=vec_try_push(b,-19);}else{}return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==92}
{let a:Vec<u8>=vec_empty::<u8>();let mut b:Vec<i16>=vec_empty::<i16>();inspect(&a,&mut b);vec_drop(a);vec_drop(b);return 92;}
"#;
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("input.rb");
    let output = dir.path().join("program");
    fs::write(&source, source_text).unwrap();
    let compile = || {
        Command::new(env!("CARGO_BIN_EXE_rable"))
            .arg("build")
            .arg(&source)
            .args(["--profile", "scoped-loan", "-o"])
            .arg(&output)
            .output()
            .unwrap()
    };
    let result = compile();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let text = String::from_utf8(result.stdout).unwrap();
    assert!(
        text.contains("2 complete and 1 shorter modeled allocation histories")
            && text.contains("modeled ordinary exit 92")
            && text.contains("did not execute the generated ELF")
    );
    let bytes = fs::read(&output).unwrap();
    assert_eq!(&bytes[..4], b"\x7fELF");
    assert_eq!(
        fs::symlink_metadata(&output).unwrap().permissions().mode() & 0o7777,
        0o500
    );
    assert!(!compile().status.success());
    assert_eq!(fs::read(&output).unwrap(), bytes);
    fs::remove_file(&output).unwrap();
    fs::write(
        &source,
        source_text
            .replace("Vec<i16>", "Vec<u8>")
            .replace("vec_empty::<i16>()", "vec_empty::<u8>()")
            .replace("-19", "19")
            .replace("inspect(&a,&mut b)", "inspect(&b,&mut b)"),
    )
    .unwrap();
    assert!(!compile().status.success());
    assert!(!output.exists());
}
