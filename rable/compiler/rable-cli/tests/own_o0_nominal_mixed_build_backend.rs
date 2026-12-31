//! Trusted compiler process only; no generated ELF execution.
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};
fn cli(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .current_dir(dir)
        .env("PATH", "")
        .args(args)
        .output()
        .unwrap()
}
fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}
fn own(dir: &Path, source: &str, out: &str) -> Output {
    cli(
        dir,
        &[
            "build",
            source,
            "--backend",
            "own-o0",
            "--o0-route",
            "nominal-mixed-build",
            "-o",
            out,
        ],
    )
}
#[test]
fn nominal_mixed_build_parser_explicit_build_only_and_feature_off_help() {
    let dir = tempfile::tempdir().unwrap();
    for args in [
        vec![
            "build",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "nominal-mixed-build",
        ],
        vec![
            "build",
            "source.rb",
            "--o0-route",
            "nominal-mixed-build",
            "-o",
            "out",
        ],
        vec![
            "build",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "nominal-mixed-build",
            "--profile",
            "resource",
            "-o",
            "out",
        ],
        vec![
            "run",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "nominal-mixed-build",
        ],
        vec![
            "validate",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "nominal-mixed-build",
        ],
        vec![
            "build-object",
            "source.rb",
            "--entry",
            "x",
            "--backend",
            "own-o0",
            "--o0-route",
            "nominal-mixed-build",
        ],
    ] {
        let output = cli(dir.path(), &args);
        assert_eq!(
            output.status.code(),
            Some(2),
            "{args:?}: {}",
            stderr(&output)
        );
        assert!(output.stdout.is_empty());
    }
    let help = cli(dir.path(), &["build", "--help"]);
    assert!(help.status.success(), "{}", stderr(&help));
    #[cfg(not(all(
        feature = "own-o0-nominal-mixed-build-experimental",
        target_os = "linux",
        target_arch = "x86_64"
    )))]
    {
        assert!(!String::from_utf8_lossy(&help.stdout).contains("nominal-mixed-build"));
        let output = own(dir.path(), "absent.rb", "out");
        assert_eq!(output.status.code(), Some(1));
        assert!(stderr(&output).contains("own O0 route nominal-mixed-build unavailable"));
        assert!(output.stdout.is_empty());
    }
    #[cfg(all(
        feature = "own-o0-nominal-mixed-build-experimental",
        target_os = "linux",
        target_arch = "x86_64"
    ))]
    assert!(
        String::from_utf8_lossy(&help.stdout).contains("--o0-route nominal-mixed-build -o OUTPUT")
    );
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[cfg(all(
    feature = "own-o0-nominal-mixed-build-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
mod enabled {
    use super::*;
    use rable_codegen::{OwnO0NominalOutputDirectory, prepare_experimental_own_o0_mixed_build};
    use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};

    fn source(width: usize, array: bool, bool_entry: bool) -> String {
        let formals = (0..width - 6)
            .map(|i| format!(",w{i}:u64"))
            .collect::<String>();
        let args = (0..width - 6)
            .map(|i| format!(",{}", 21 + i))
            .collect::<String>();
        let (decl, ty, val, contract, project) = if array {
            (
                "",
                "[i16;2]",
                "[-1111,43]",
                "result[0]==old(p)[0] && result[1]==old(p)[1]",
                "q[0]",
            )
        } else {
            (
                "struct Fields{x:i16,y:i16}",
                "Fields",
                "new Fields{x:-1111,y:43}",
                "result.x==old(p).x && result.y==old(p).y",
                "q.x",
            )
        };
        let (ret, ensure, value) = if bool_entry {
            ("bool", "result==true", format!("{project} == -1111"))
        } else {
            ("i16", "result==-1111", project.to_owned())
        };
        format!(
            r#"
enum Choice {{Missing,Value(i16),Present(bool)}}
{decl}
#[verified] #[total] fn transport(v:Choice{formals},p:{ty})->{ty} ensures{{{contract}}}{{return p;}}
#[verified] #[total] fn main()->{ret} requires{{true}} ensures{{{ensure}}}{{
 let v:Choice=Choice::Present(true);let p:{ty}={val};let q:{ty}=transport(v{args},p);return {value};
}}
"#
        )
    }

    fn private() -> tempfile::TempDir {
        let d = tempfile::tempdir().unwrap();
        fs::set_permissions(d.path(), fs::Permissions::from_mode(0o700)).unwrap();
        d
    }
    fn rejected(out: &Output, fragment: &str) {
        assert_eq!(out.status.code(), Some(1), "{}", stderr(out));
        assert!(
            stderr(out).contains(fragment),
            "wanted {fragment}: {}",
            stderr(out)
        );
        assert!(out.stdout.is_empty());
    }
    #[test]
    fn exact_mixed_cli_all_admitted_tiers_match_direct_held_library_bytes() {
        for (width, route) in [(6, "Register6"), (9, "Stack13"), (32, "Stack32")] {
            for (array, bool_entry) in [(false, false), (true, true)] {
                let d = private();
                let input = d.path().join("source.rb");
                let src = source(width, array, bool_entry);
                fs::write(&input, &src).unwrap();
                let before = fs::metadata(&input).unwrap();
                let output = own(d.path(), "source.rb", "cli");
                assert!(
                    output.status.success(),
                    "{width}/{array}: {}",
                    stderr(&output)
                );
                let msg = String::from_utf8_lossy(&output.stdout);
                assert!(msg.contains("explicit own O0 route nominal-mixed-build"));
                assert!(msg.contains(route));
                assert!(msg.contains(&format!(
                    "full return {:#018x}",
                    if bool_entry { 1 } else { (-1111i64) as u64 }
                )));
                assert!(msg.contains("mode 0500; no generated process"));
                let parsed = rable_syntax::parse(&src).unwrap();
                let mir = rable_mir::lower(&parsed).unwrap();
                let p = rable_logic::verify(&mir).verified.unwrap();
                let root = OwnO0NominalOutputDirectory::open_private(d.path()).unwrap();
                let direct =
                    prepare_experimental_own_o0_mixed_build(&p, &root, "source.rb").unwrap();
                direct.publish_build(&p, "library").unwrap();
                let actual = fs::read(d.path().join("cli")).unwrap();
                assert_eq!(&actual[..4], b"\x7fELF");
                assert_eq!(actual, fs::read(d.path().join("library")).unwrap());
                let m = fs::symlink_metadata(d.path().join("cli")).unwrap();
                assert!(m.is_file());
                assert_eq!(m.mode() & 0o7777, 0o500);
                assert_eq!(m.nlink(), 1);
                rejected(
                    &own(d.path(), "source.rb", "cli"),
                    "destination already exists",
                );
                assert_eq!(actual, fs::read(d.path().join("cli")).unwrap());
                let after = fs::metadata(&input).unwrap();
                assert_eq!(
                    (before.dev(), before.ino(), before.mode()),
                    (after.dev(), after.ino(), after.mode())
                );
                assert_eq!(fs::read_to_string(input).unwrap(), src);
                assert_eq!(fs::read_dir(d.path()).unwrap().count(), 3);
            }
        }
    }

    #[test]
    fn exact_mixed_cli_invalid_source_proof_entry_and_destination_do_not_publish() {
        let d = private();
        let src = source(9, false, false);
        let input = d.path().join("source.rb");
        fs::write(&input, &src).unwrap();
        // Mixed route never tries scalar or older nominal producer.
        fs::write(
            d.path().join("scalar.rb"),
            "#[verified] #[total] fn main()->u8 ensures{result==42}{return 42;}",
        )
        .unwrap();
        let scalar = own(d.path(), "scalar.rb", "out");
        assert_eq!(scalar.status.code(), Some(1), "{}", stderr(&scalar));
        assert!(scalar.stdout.is_empty());
        fs::write(
            d.path().join("refuted.rb"),
            src.replace("result==-1111", "result==0"),
        )
        .unwrap();
        rejected(&own(d.path(), "refuted.rb", "out"), "refuted");
        let bad_sources = [
            src.replace(
                "requires{true} ensures{result==-1111}",
                "requires{1==1} ensures{result==-1111}",
            ),
            src.replace(
                "fn main()->i16 requires{true} ensures{result==-1111}",
                "fn main() requires{true}",
            )
            .replace("return q.x;", "return;"),
            src.replace("fn main()", "fn main(unused:i16)"),
            source(33, false, false),
        ];
        for bad in bad_sources {
            fs::write(d.path().join("invalid.rb"), bad).unwrap();
            let out = own(d.path(), "invalid.rb", "out");
            assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
            assert!(out.stdout.is_empty());
            assert!(!d.path().join("out").exists());
        }
        let other = d.path().join("other");
        fs::create_dir(&other).unwrap();
        fs::set_permissions(&other, fs::Permissions::from_mode(0o700)).unwrap();
        rejected(
            &own(d.path(), "source.rb", "other/out"),
            "same canonical private directory",
        );
        rejected(&own(d.path(), "source.rb", "source.rb"), "distinct leaves");
        rejected(&own(d.path(), "source.rb", "trailing/"), "trailing slash");
        fs::write(d.path().join("existing"), b"occupied").unwrap();
        symlink("missing", d.path().join("dangling")).unwrap();
        for leaf in ["existing", "dangling", "other"] {
            rejected(
                &own(d.path(), "source.rb", leaf),
                "destination already exists",
            );
        }
        assert_eq!(fs::read(d.path().join("existing")).unwrap(), b"occupied");
        assert_eq!(
            fs::read_link(d.path().join("dangling")).unwrap(),
            Path::new("missing")
        );
        symlink("source.rb", d.path().join("symlink.rb")).unwrap();
        let alias = own(d.path(), "symlink.rb", "out");
        assert_eq!(alias.status.code(), Some(1), "{}", stderr(&alias));
        assert!(alias.stdout.is_empty());
        fs::hard_link(&input, d.path().join("alias.rb")).unwrap();
        let alias = own(d.path(), "source.rb", "out");
        assert_eq!(alias.status.code(), Some(1), "{}", stderr(&alias));
        assert!(alias.stdout.is_empty());
        fs::remove_file(d.path().join("alias.rb")).unwrap();
        fs::set_permissions(d.path(), fs::Permissions::from_mode(0o755)).unwrap();
        rejected(
            &own(d.path(), "source.rb", "out"),
            "private directory identity/owner/mode differs",
        );
        fs::set_permissions(d.path(), fs::Permissions::from_mode(0o700)).unwrap();
        assert_eq!(fs::read_to_string(input).unwrap(), src);
        assert!(!d.path().join("out").exists());
    }
}
