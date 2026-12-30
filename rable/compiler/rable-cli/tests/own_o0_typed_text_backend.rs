//! Run only the compiler and original compiler-owned tools. All generated
//! images compared as bytes in private temporary fixtures, never executed.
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
            "typed-text",
            "-o",
            output,
        ],
    )
}
#[test]
fn typed_text_route_requires_explicit_paired_backend_and_never_legacy_profile() {
    let dir = tempfile::tempdir().unwrap();
    for args in [
        &[
            "build",
            "source.rb",
            "--o0-route",
            "typed-text",
            "-o",
            "out",
        ][..],
        &[
            "build",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "typed-text",
            "--profile",
            "text",
            "-o",
            "out",
        ][..],
        &[
            "run",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "typed-text",
        ][..],
    ] {
        let out = cli(dir.path(), args);
        assert_eq!(out.status.code(), Some(2), "{}", stderr(&out));
        assert!(out.stdout.is_empty());
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}
#[cfg(not(all(
    feature = "own-o0-typed-text-experimental",
    target_os = "linux",
    target_arch = "x86_64"
)))]
#[test]
fn typed_text_route_unavailable_without_its_feature() {
    let dir = tempfile::tempdir().unwrap();
    let out = own(dir.path(), "missing.rb", "out");
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    assert!(stderr(&out).contains("own O0 route typed-text unavailable"));
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[cfg(all(
    feature = "own-o0-typed-text-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
mod enabled {
    use super::*;
    use rable_codegen::compile_experimental_own_typed_text_linked;
    use rable_logic::{
        prepare_composed_text_graph, prepare_composed_text_machine_layout, verify_sequence_module,
    };
    use std::os::unix::fs::{MetadataExt, symlink};
    const SOURCE: &str = r#"
#[verified] fn transfer(t:String)->String effects [Alloc]
ensures{proof_same_owner(result,old(t))}
ensures{proof_cap(result)==proof_cap(old(t)) && proof_prefix(result)==proof_prefix(old(t))}
{let n:u64=string_byte_len(&t);return t;}
#[verified] fn main()->u8 effects [Alloc]
ensures{result==12 || result==13 || result==52 || result==53}
{
 let mut v:Vec<u8>=vec_empty::<u8>();
 let mut peer:Vec<u16>=vec_empty::<u16>();
 let a:bool=vec_try_reserve(&mut v,3);
 if a{}else{vec_drop(peer);vec_drop(v);return 12;}
 let b:bool=vec_try_reserve(&mut peer,1);
 if b{}else{vec_drop(peer);vec_drop(v);return 13;}
 let p:bool=vec_try_push(&mut peer,43981);
 let x:bool=vec_try_push(&mut v,195);
 let y:bool=vec_try_push(&mut v,169);
 match string_try_from_utf8(v){
   Result::<String,Vec<u8>>::Ok(t)=>{
      let moved:String=transfer(t);
      let selected:u8=string_byte_at(&moved,1);
      let restored:Vec<u8>=string_into_bytes(moved);
      vec_drop(restored);vec_drop(peer);return 52;
   },
   Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);vec_drop(peer);return 53;},
 }
}
"#;
    const APPEND: &str =
        include_str!("../../rable-codegen/tests/fixtures/private_text_append_no_growth.rb");
    fn no_staging(dir: &Path) {
        assert!(fs::read_dir(dir).unwrap().all(|e| {
            !e.unwrap()
                .file_name()
                .to_string_lossy()
                .starts_with(".rable-own-o0-")
        }));
    }
    fn verified(source: &str) -> rable_logic::VerifiedSequenceModule {
        let module =
            rable_mir::owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
        verify_sequence_module(&module).unwrap()
    }
    #[test]
    fn typed_text_cli_publishes_exact_distinct_model_source_images_only() {
        let dir = tempfile::tempdir().unwrap();
        let mut images = Vec::new();
        for (i, text) in [
            SOURCE.into(),
            SOURCE.replace("195", "194").replace("169", "161"),
        ]
        .into_iter()
        .enumerate()
        {
            let input = format!("source-{i}.rb");
            let output = format!("out-{i}");
            fs::write(dir.path().join(&input), &text).unwrap();
            let proof = verified(&text);
            let graph = prepare_composed_text_graph(&proof).unwrap();
            let plan = prepare_composed_text_machine_layout(&graph).unwrap();
            let expected = compile_experimental_own_typed_text_linked(&plan).unwrap();
            let out = own(dir.path(), &input, &output);
            assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(stdout.contains("explicit own O0 route typed-text"));
            assert!(stdout.contains("4 full and 3 shorter modeled allocation histories"));
            assert!(stdout.contains("{12, 13, 52}"));
            assert!(stdout.contains("no native readiness or generated process"));
            assert!(stdout.contains("output mode 0755 subject to umask"));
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
    fn typed_text_cli_rejects_bad_proof_other_claims_append_and_unsupported_without_clobber() {
        let dir = tempfile::tempdir().unwrap();
        fs::write(dir.path().join("source.rb"), SOURCE).unwrap();
        fs::write(
            dir.path().join("false.rb"),
            SOURCE.replace(
                "result==12 || result==13 || result==52 || result==53",
                "result==99",
            ),
        )
        .unwrap();
        let out = own(dir.path(), "false.rb", "out");
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
        assert!(stderr(&out).contains("refuted"));
        assert!(!stderr(&out).contains("own O0 publication"));
        assert!(!dir.path().join("out").exists());

        // Both reached and dormant stored Append must be rejected before
        // selecting any linked Text-only producer.
        let dormant = format!(
            "{SOURCE}\n{}",
            APPEND.replace("fn main()", "fn dormant_append()")
        );
        for (i, text) in [APPEND.to_owned(), dormant].into_iter().enumerate() {
            let proof = verified(&text);
            assert!(
                proof
                    .module()
                    .functions
                    .iter()
                    .flat_map(|f| &f.blocks)
                    .flat_map(|b| &b.ops)
                    .any(|op| matches!(op, rable_mir::owned_sequence::Op::TextAppend { .. }))
            );
            let input = format!("append-{i}.rb");
            fs::write(dir.path().join(&input), text).unwrap();
            let out = own(dir.path(), &input, "out");
            assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
            assert!(
                stderr(&out).contains("does not admit Append"),
                "{}",
                stderr(&out)
            );
            assert!(!dir.path().join("out").exists());
        }

        // Unsupported type, loan, bounds, plain Vector or other own routes.
        // The specific file/bulk/scalar implicit claims remain terminal.
        let wrong_owner = SOURCE
            .replace("Vec<u16>", "Vec<u64>")
            .replace("vec_empty::<u16>", "vec_empty::<u64>");
        let wrong_loan = SOURCE.replace(
            "match string_try_from_utf8(v){",
            "inspect_view(&v); match string_try_from_utf8(v){",
        ) + "\n#[verified] fn inspect_view(v:&Vec<u8>) effects [Alloc] ensures{true}{let n:u64=vec_len(v);return;}";
        let wrong_bound = SOURCE.replace("vec_try_reserve(&mut v,3)", "vec_try_reserve(&mut v,65)");
        let _ = verified(&wrong_owner);
        let _ = verified(&wrong_loan);
        let wrong = [
            wrong_owner,
            wrong_loan,
            wrong_bound,
            include_str!("../../../examples/closed-typed-sequence/take-return.rb").to_owned(),
            include_str!("../../../examples/closed-typed-sequence/composed-mixed.rb").to_owned(),
            include_str!("../../../examples/closed-resource/moved-owners.rb").to_owned(),
            include_str!("../../../examples/owned-byte-buffer/main.rb").to_owned(),
            include_str!("../../../examples/readonly-file/main.rb").to_owned(),
            include_str!("../../../examples/bulk-stream/main.rb").to_owned(),
            include_str!("../../../examples/bounded-stream/main.rb").to_owned(),
        ];
        for (i, text) in wrong.into_iter().enumerate() {
            let input = format!("wrong-{i}.rb");
            fs::write(dir.path().join(&input), text).unwrap();
            let out = own(dir.path(), &input, "out");
            assert_eq!(out.status.code(), Some(1), "{input} {}", stderr(&out));
            assert!(out.stdout.is_empty());
            assert!(!stderr(&out).contains("own O0 publication"));
            if i >= 7 {
                assert!(
                    stderr(&out).contains("no backend fallback"),
                    "{}",
                    stderr(&out)
                );
            }
            assert!(!dir.path().join("out").exists());
        }
        // Earlier own routes still own their own proof selection, not Text.
        for route in ["closed-width", "typed-mutation", "byte-resource"] {
            let out = cli(
                dir.path(),
                &[
                    "build",
                    "source.rb",
                    "--backend",
                    "own-o0",
                    "--o0-route",
                    route,
                    "-o",
                    "out",
                ],
            );
            assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
            assert!(!dir.path().join("out").exists());
        }

        let existing = dir.path().join("existing");
        fs::write(&existing, b"keep").unwrap();
        let before = fs::symlink_metadata(&existing).unwrap();
        let missing = dir.path().join("missing");
        let dangling = dir.path().join("dangling");
        symlink(&missing, &dangling).unwrap();
        for target in ["existing", "dangling", "missing/child"] {
            let out = own(dir.path(), "source.rb", target);
            assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
            assert!(
                stderr(&out).contains("own O0 publication rejected"),
                "{}",
                stderr(&out)
            );
        }
        let after = fs::symlink_metadata(&existing).unwrap();
        assert_eq!(
            (before.dev(), before.ino(), before.mode()),
            (after.dev(), after.ino(), after.mode())
        );
        assert_eq!(fs::read(&existing).unwrap(), b"keep");
        assert_eq!(fs::read_link(&dangling).unwrap(), missing);
        assert!(!missing.exists());
        no_staging(dir.path());
    }
}
