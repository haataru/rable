//! Original text profile with explicit own O0 backend. Compiler invocations only.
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

#[cfg(all(
    feature = "legacy-cranelift",
    feature = "own-o0-text-profile-experimental"
))]
fn build(dir: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .current_dir(dir)
        .args(["build", "main.rb", "--profile", "text", "-o", "out"])
        .output()
        .unwrap()
}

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
#[cfg(feature = "own-o0-text-profile-experimental")]
const APPEND_NO_GROWTH: &str =
    include_str!("../../rable-codegen/tests/fixtures/private_text_append_no_growth.rb");
#[cfg(feature = "own-o0-text-profile-experimental")]
const APPEND_REFUSAL: &str =
    include_str!("../../rable-codegen/tests/fixtures/private_text_append_cap_refusal.rb");

fn own_text_build(dir: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .current_dir(dir)
        .args([
            "build",
            "main.rb",
            "--backend",
            "own-o0",
            "--profile",
            "text",
            "-o",
            "out",
        ])
        .output()
        .unwrap()
}

#[test]
fn own_text_profile_rejects_mixed_route_and_missing_output() {
    let dir = tempfile::tempdir().unwrap();
    for args in [
        &[
            "build",
            "main.rb",
            "--backend",
            "own-o0",
            "--profile",
            "text",
            "--o0-route",
            "typed-text",
            "-o",
            "out",
        ][..],
        &[
            "build",
            "main.rb",
            "--backend",
            "own-o0",
            "--profile",
            "text",
        ][..],
        &["run", "main.rb", "--backend", "own-o0", "--profile", "text"][..],
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_rable"))
            .current_dir(dir.path())
            .args(args)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[cfg(not(feature = "own-o0-text-profile-experimental"))]
#[test]
fn own_text_profile_disabled_no_fallback_after_original_source_proof() {
    let dir = tempfile::tempdir().unwrap();
    let main = dir.path().join("main.rb");
    for source in [SOURCE, APPEND_GROWTH] {
        fs::write(&main, source).unwrap();
        let out = own_text_build(dir.path());
        assert_eq!(out.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&out.stderr).contains("own O0 text profile unavailable"));
        assert!(!dir.path().join("out").exists());
    }
    fs::write(
        &main,
        SOURCE.replace("result==20 || result==42 || result==43", "result==43"),
    )
    .unwrap();
    let out = own_text_build(dir.path());
    assert_eq!(out.status.code(), Some(1));
    assert!(!String::from_utf8_lossy(&out.stderr).contains("profile unavailable"));
    assert!(!dir.path().join("out").exists());
}

#[cfg(feature = "own-o0-text-profile-experimental")]
#[test]
fn own_text_profile_exact_original_reports_mode_and_no_clobber() {
    use std::os::unix::fs::PermissionsExt;
    for (source, status, coverage) in [
        (SOURCE, 42, "2 complete modeled allocation histories"),
        (APPEND_GROWTH, 91, "8 complete modeled allocation histories"),
        (
            APPEND_NO_GROWTH,
            42,
            "8 complete modeled allocation histories",
        ),
        (
            APPEND_REFUSAL,
            44,
            "8 complete modeled allocation histories",
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join("main.rb"), source).unwrap();
        let out = own_text_build(dir.path());
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let report = String::from_utf8_lossy(&out.stdout);
        assert!(report.contains(coverage));
        if coverage.starts_with('8') {
            assert!(report.contains("4 short completed and 3 short exhausted histories"));
        }
        assert!(report.contains(&format!("modeled ordinary exit {status}")));
        assert!(report.contains("artifact was not executed"));
        let path = dir.path().join("out");
        let bytes = fs::read(&path).unwrap();
        assert_eq!(&bytes[..4], b"\x7fELF");
        assert_eq!(
            fs::metadata(&path).unwrap().permissions().mode() & 0o7777,
            0o500
        );
        let reject = own_text_build(dir.path());
        assert!(!reject.status.success());
        assert!(String::from_utf8_lossy(&reject.stderr).contains("output already exists"));
        assert_eq!(fs::read(&path).unwrap(), bytes);
        #[cfg(feature = "legacy-cranelift")]
        {
            // Original report and exact mode must match; machine bytes may
            // differ between the independent producers.
            fs::rename(&path, dir.path().join("own")).unwrap();
            let legacy = build(dir.path());
            assert!(
                legacy.status.success(),
                "{}",
                String::from_utf8_lossy(&legacy.stderr)
            );
            assert_eq!(legacy.stdout, out.stdout);
        }
    }
}

#[cfg(feature = "own-o0-text-profile-experimental")]
#[test]
fn own_text_profile_rejects_false_append_scope_and_dangling_before_publication() {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("main.rb");
    let output = dir.path().join("out");
    for bad in [
        APPEND_GROWTH.replace("result==10 || result==11 || result==12 || result==91", "result==91"),
        APPEND_GROWTH.replace("string_try_append(&mut dst,&src)", "string_try_append(&mut dst,&dst)"),
        APPEND_NO_GROWTH.replace("Vec<u16>", "Vec<u32>").replace("vec_empty::<u16>", "vec_empty::<u32>").replace("preserved:u16", "preserved:u32"),
        "#[verified] fn main()->u8 effects [Alloc] ensures{result==1} {let v:Vec<u8>=vec_empty::<u8>();vec_drop(v);return 1;}".into(),
    ] {
        fs::write(&input, bad).unwrap();
        assert!(!own_text_build(dir.path()).status.success());
        assert!(!output.exists());
    }
    fs::write(&input, APPEND_GROWTH).unwrap();
    std::os::unix::fs::symlink("missing", &output).unwrap();
    assert!(!own_text_build(dir.path()).status.success());
    assert!(fs::symlink_metadata(&output).unwrap().is_symlink());
    assert!(fs::read_dir(dir.path()).unwrap().all(|e| {
        !e.unwrap()
            .file_name()
            .to_string_lossy()
            .starts_with(".rable-own-o0-")
    }));
}
