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

// Different ordinary source from the fixed physical fixtures, exercising
// the generic gate without ever launching its generated artifact.
const APPEND_GROWTH: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==10 || result==11 || result==12 || result==91} {
 let mut a:Vec<u8>=vec_empty::<u8>();
 let mut b:Vec<u8>=vec_empty::<u8>();
 let ra:bool=vec_try_reserve(&mut a,1);
 if ra{}else{vec_drop(a);vec_drop(b);return 10;}
 let rb:bool=vec_try_reserve(&mut b,2);
 if rb{}else{vec_drop(a);vec_drop(b);return 11;}
 let pa:bool=vec_try_push(&mut a,97);
 let pb:bool=vec_try_push(&mut b,194);let pc:bool=vec_try_push(&mut b,128);
 match string_try_from_utf8(a) {
 Result::<String,Vec<u8>>::Ok(t)=>{
   let mut dst:String=t;
   match string_try_from_utf8(b) {
   Result::<String,Vec<u8>>::Ok(src)=>{
     let appended:bool=string_try_append(&mut dst,&src);
     if appended {let last:u8=string_byte_at(&dst,2);string_drop(dst);string_drop(src);return 91;}
     else {string_drop(dst);string_drop(src);return 12;}
   },
   Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);string_drop(dst);return 99;},
   }
 },
 Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);vec_drop(b);return 99;},
 }
}
"#;
const APPEND_NO_GROWTH: &str =
    include_str!("../../rable-codegen/tests/fixtures/private_text_append_no_growth.rb");
const APPEND_REFUSAL: &str =
    include_str!("../../rable-codegen/tests/fixtures/private_text_append_cap_refusal.rb");

#[test]
fn text_cli_append_growth_no_growth_and_bound_refusal_compile_only() {
    use std::os::unix::fs::PermissionsExt;
    for (source, status) in [
        (APPEND_GROWTH, 91),
        (APPEND_NO_GROWTH, 42),
        (APPEND_REFUSAL, 44),
    ] {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join("main.rb"), source).unwrap();
        let result = build(dir.path());
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        let report = String::from_utf8_lossy(&result.stdout);
        assert!(report.contains("8 complete modeled allocation histories"));
        assert!(report.contains("4 short completed and 3 short exhausted histories"));
        assert!(report.contains(&format!("modeled ordinary exit {status}")));
        assert!(report.contains("artifact was not executed"));
        let out = dir.path().join("out");
        let bytes = fs::read(&out).unwrap();
        assert_eq!(&bytes[..4], b"\x7fELF");
        assert_eq!(
            fs::metadata(&out).unwrap().permissions().mode() & 0o7777,
            0o500
        );
        assert!(!build(dir.path()).status.success());
        assert_eq!(fs::read(out).unwrap(), bytes);
    }
}
#[test]
fn text_cli_append_false_contract_alias_scope_and_dangling_output_rejected() {
    let dir = tempfile::tempdir().unwrap();
    let main = dir.path().join("main.rb");
    let out = dir.path().join("out");
    for rejected in [
        APPEND_GROWTH.replace(
            "result==10 || result==11 || result==12 || result==91",
            "result==91",
        ),
        APPEND_GROWTH.replace(
            "string_try_append(&mut dst,&src)",
            "string_try_append(&mut dst,&dst)",
        ),
        APPEND_NO_GROWTH
            .replace("Vec<u16>", "Vec<u32>")
            .replace("vec_empty::<u16>", "vec_empty::<u32>")
            .replace("preserved:u16", "preserved:u32"),
    ] {
        fs::write(&main, rejected).unwrap();
        assert!(!build(dir.path()).status.success());
        assert!(!out.exists());
    }
    fs::write(main, APPEND_GROWTH).unwrap();
    std::os::unix::fs::symlink("missing", &out).unwrap();
    assert!(!build(dir.path()).status.success());
    assert!(fs::symlink_metadata(out).unwrap().is_symlink());
}
