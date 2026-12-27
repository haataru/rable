//! CLI checks compile only; no generated ELF is executed.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

const SOURCE: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==42 || result==43} {
 let mut v:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut v,2);if ready{}else{vec_drop(v);return 20;}
 let p0:bool=vec_try_push(&mut v,194);
 let p1:bool=vec_try_push(&mut v,128);
 match string_try_from_utf8(v) {
 Result::<String,Vec<u8>>::Ok(t)=>{let n:u64=string_byte_len(&t);string_drop(t);return 42;},
 Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);return 43;},
 }
}
"#;

fn build(dir: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .current_dir(dir)
        .args(["build", "main.rb", "--profile", "text", "-o", "out"])
        .output()
        .unwrap()
}

#[test]
fn text_cli_build_publishes_exact_modeled_artifact_without_execution() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("main.rb"), SOURCE).unwrap();
    let result = build(dir.path());
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let report = String::from_utf8_lossy(&result.stdout);
    assert!(report.contains("bounded closed text profile"));
    assert!(report.contains("modeled ordinary exit 42"));
    assert!(report.contains("artifact was not executed"));
    let out = dir.path().join("out");
    let bytes = fs::read(&out).unwrap();
    assert_eq!(&bytes[..4], b"\x7fELF");
    assert!(!build(dir.path()).status.success());
    assert_eq!(fs::read(out).unwrap(), bytes);
}

#[test]
fn text_cli_refuses_false_contract_unsupported_owner_and_dangling_output() {
    let dir = tempfile::tempdir().unwrap();
    let main = dir.path().join("main.rb");
    let out = dir.path().join("out");
    for rejected in [
        SOURCE.replace("result==20 || result==42 || result==43", "result==43"),
        SOURCE.replace(" let mut v:Vec<u8>", " let wide:Vec<u64>=vec_empty::<u64>();vec_drop(wide);let mut v:Vec<u8>"),
        "#[verified] fn main()->u8 effects [Alloc] ensures{result==1} {let v:Vec<u8>=vec_empty::<u8>();vec_drop(v);return 1;}".into(),
    ] {
        fs::write(&main,rejected).unwrap();
        assert!(!build(dir.path()).status.success());
        assert!(!out.exists());
    }
    fs::write(&main, SOURCE).unwrap();
    std::os::unix::fs::symlink("missing", &out).unwrap();
    assert!(!build(dir.path()).status.success());
    assert!(fs::symlink_metadata(&out).unwrap().is_symlink());
}
