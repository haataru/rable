//! Only the compiler and original compiler-owned tools are invoked. Every
//! generated image is compared as immutable bytes in a private tempdir;
//! no generated ELF is executed.
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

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
fn own(dir: &Path, source: &str, output: &str) -> Output {
    cli(
        dir,
        &[
            "build",
            source,
            "--backend",
            "own-o0",
            "--o0-route",
            "byte-resource",
            "-o",
            output,
        ],
    )
}
#[test]
fn byte_resource_route_requires_explicit_paired_backend_and_no_legacy_profile() {
    let dir = tempfile::tempdir().unwrap();
    for args in [
        &[
            "build",
            "source.rb",
            "--o0-route",
            "byte-resource",
            "-o",
            "out",
        ][..],
        &[
            "build",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "byte-resource",
            "--profile",
            "resource",
            "-o",
            "out",
        ][..],
        &[
            "run",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "byte-resource",
        ][..],
    ] {
        let result = cli(dir.path(), args);
        assert_eq!(result.status.code(), Some(2), "{}", stderr(&result));
        assert!(result.stdout.is_empty());
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[cfg(not(all(
    feature = "own-o0-resource-experimental",
    target_os = "linux",
    target_arch = "x86_64"
)))]
#[test]
fn byte_resource_route_unavailable_without_its_own_feature() {
    let dir = tempfile::tempdir().unwrap();
    let out = own(dir.path(), "missing.rb", "out");
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    assert!(stderr(&out).contains("own O0 route byte-resource unavailable"));
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[cfg(all(
    feature = "own-o0-resource-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
mod enabled {
    use super::*;
    use rable_codegen::compile_experimental_own_byte_resource_linked;
    use rable_logic::{
        prepare_bounded_resource_graph, prepare_closed_resource_plan, verify_resource_program,
    };
    use std::os::unix::fs::{MetadataExt, symlink};
    const GRAPH: &str = r#"
#[verified]
fn relay(v:Vec<u8>) -> Vec<u8> effects [Alloc]
ensures { proof_same_owner(result,old(v)) }
ensures { proof_len(result)==proof_len(old(v)) && proof_cap(result)==proof_cap(old(v)) }
ensures { forall i:u64 in 0..proof_len(old(v)) { proof_at(result,i)==proof_at(old(v),i) } }
{ let returned:Vec<u8>=v; return returned; }
#[verified]
fn inspect(v:&Vec<u8>)->u8 effects [Alloc]
requires { proof_len(v)>0 }
ensures { result==proof_at(v,0) }
{ let observed:u8=vec_at(v,0);return observed; }
#[verified]
fn main()->u8 effects [Alloc]
ensures { result==17 || result==19 || result==42 }
{
 let mut cargo:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut cargo,1);
 if ready {} else {vec_drop(cargo);return 17;}
 let pushed:bool=vec_try_push(&mut cargo,73);
 if pushed {} else {vec_drop(cargo);return 99;}
 let mut returned:Vec<u8>=relay(cargo);
 let grew:bool=vec_try_reserve(&mut returned,2);
 let value:u8=inspect(&returned);
 vec_drop(returned);
 if value==73 {} else {return 99;}
 if grew {return 42;} return 19;
}
"#;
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
    fn no_staging(dir: &Path) {
        assert!(fs::read_dir(dir).unwrap().all(|e| {
            !e.unwrap()
                .file_name()
                .to_string_lossy()
                .starts_with(".rable-own-o0-")
        }));
    }
    #[test]
    fn byte_resource_cli_publishes_exact_immutable_source_bound_images_only() {
        let dir = tempfile::tempdir().unwrap();
        let mut images = Vec::new();
        for (i, text) in [GRAPH.to_owned(), GRAPH.replace("73", "79")]
            .into_iter()
            .enumerate()
        {
            let input = format!("source-{i}.rb");
            let output = format!("out-{i}");
            fs::write(dir.path().join(&input), &text).unwrap();
            let program =
                rable_mir::resource_program::lower_source(&rable_syntax::parse(&text).unwrap())
                    .unwrap();
            let verified = verify_resource_program(&program).unwrap();
            let plan = prepare_closed_resource_plan(verified.execution_plan().unwrap()).unwrap();
            let graph = prepare_bounded_resource_graph(&plan).unwrap();
            let expected = compile_experimental_own_byte_resource_linked(&graph).unwrap();
            let out = own(dir.path(), &input, &output);
            assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(stdout.contains("explicit own O0 route byte-resource"));
            assert!(stdout.contains("4 full and 3 shorter modeled allocation histories"));
            assert!(stdout.contains("{17, 19, 42}"));
            assert!(stdout.contains(
                "finite model-only publication, no native readiness or generated process"
            ));
            let path = dir.path().join(&output);
            let bytes = fs::read(&path).unwrap();
            assert_eq!(bytes, expected.bytes());
            let meta = fs::symlink_metadata(path).unwrap();
            assert!(meta.is_file());
            assert_eq!(meta.nlink(), 1);
            assert_eq!(meta.mode() & 0o500, 0o500);
            assert_eq!(meta.mode() & 0o7022, 0);
            images.push(bytes);
        }
        assert_ne!(images[0], images[1]);
        no_staging(dir.path());
    }
    #[test]
    fn byte_resource_cli_rejects_bad_proof_bounds_profiles_and_no_clobber_without_retry() {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join("source.rb"), GRAPH).unwrap();
        let invalid = GRAPH.replace("result==17 || result==19 || result==42", "result==99");
        fs::write(dir.path().join("false.rb"), invalid).unwrap();
        let out = own(dir.path(), "false.rb", "out");
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
        assert!(stderr(&out).contains("resource"));
        assert!(!stderr(&out).contains("own O0 publication"));
        assert!(!dir.path().join("out").exists());
        fs::write(dir.path().join("four.rb"), TOO_MANY_GROWTH_SITES).unwrap();
        let proof = cli(dir.path(), &["verify-resource", "four.rb", "--json"]);
        assert!(proof.status.success(), "{}", stderr(&proof));
        let denied = own(dir.path(), "four.rb", "out");
        assert_eq!(denied.status.code(), Some(1), "{}", stderr(&denied));
        assert!(stderr(&denied).contains("closed resource"));
        assert!(!dir.path().join("out").exists());
        for (i, text) in [
            "#[verified] fn main()->u8 ensures{true}{return 42;}",
            include_str!("../../../examples/closed-typed-sequence/take-return.rb"),
            include_str!("../../../examples/readonly-file/main.rb"),
            include_str!("../../../examples/bulk-stream/main.rb"),
            include_str!("../../../examples/bounded-stream/main.rb"),
        ]
        .into_iter()
        .enumerate()
        {
            let input = format!("other-{i}.rb");
            fs::write(dir.path().join(&input), text).unwrap();
            let out = own(dir.path(), &input, "out");
            assert_eq!(out.status.code(), Some(1), "{input}: {}", stderr(&out));
            assert!(out.stdout.is_empty());
            assert!(!dir.path().join("out").exists());
            if i >= 2 {
                assert!(
                    stderr(&out).contains("no backend fallback"),
                    "{}",
                    stderr(&out)
                );
            }
        }
        let wrong = cli(
            dir.path(),
            &[
                "build",
                "source.rb",
                "--backend",
                "own-o0",
                "--o0-route",
                "closed-width",
                "-o",
                "out",
            ],
        );
        assert_eq!(wrong.status.code(), Some(1), "{}", stderr(&wrong));
        assert!(!dir.path().join("out").exists());
        let existing = dir.path().join("existing");
        fs::write(&existing, b"retain").unwrap();
        let meta = fs::symlink_metadata(&existing).unwrap();
        let missing = dir.path().join("missing");
        let dangling = dir.path().join("dangling");
        symlink(&missing, &dangling).unwrap();
        for target in ["existing", "dangling"] {
            // Same original resource path-before-source check.
            let out = own(dir.path(), "absent.rb", target);
            assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
            assert!(stderr(&out).contains("output already exists"));
        }
        let out = own(dir.path(), "source.rb", "missing/child");
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
        assert!(stderr(&out).contains("own O0 publication rejected"));
        let now = fs::symlink_metadata(&existing).unwrap();
        assert_eq!(
            (now.dev(), now.ino(), now.mode()),
            (meta.dev(), meta.ino(), meta.mode())
        );
        assert_eq!(fs::read(&existing).unwrap(), b"retain");
        assert_eq!(fs::read_link(&dangling).unwrap(), missing);
        assert!(!missing.exists());
        no_staging(dir.path());
    }
    #[test]
    fn byte_resource_opt_in_does_not_replace_legacy_profile_or_default_dispatch() {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join("source.rb"), GRAPH).unwrap();
        let verified = cli(dir.path(), &["verify-resource", "source.rb", "--json"]);
        assert_eq!(verified.status.code(), Some(0), "{}", stderr(&verified));
        assert!(
            String::from_utf8_lossy(&verified.stdout).contains(
                "\"admitted\":false,\"proof_verified\":true,\"execution_supported\":false"
            )
        );
        let default = cli(dir.path(), &["build", "source.rb", "-o", "default"]);
        assert_eq!(default.status.code(), Some(1), "{}", stderr(&default));
        assert!(!dir.path().join("default").exists());
        let old = cli(
            dir.path(),
            &["build", "source.rb", "--profile", "resource", "-o", "old"],
        );
        if cfg!(feature = "legacy-cranelift") {
            assert_eq!(old.status.code(), Some(0), "{}", stderr(&old));
            let stdout = String::from_utf8_lossy(&old.stdout);
            assert!(stdout.contains("resource profile;"));
            assert!(!stdout.contains("explicit own O0 route"));
            assert_eq!(
                fs::symlink_metadata(dir.path().join("old")).unwrap().mode() & 0o7777,
                0o500
            );
        } else {
            assert_eq!(old.status.code(), Some(1), "{}", stderr(&old));
            assert!(stderr(&old).contains("legacy native build --profile resource unavailable"));
            assert!(!dir.path().join("old").exists());
        }
        no_staging(dir.path());
    }
}
