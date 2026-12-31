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
            "nominal-build",
            "-o",
            out,
        ],
    )
}
#[test]
fn nominal_build_parser_explicit_build_only_and_feature_off_help() {
    let dir = tempfile::tempdir().unwrap();
    for args in [
        vec![
            "build",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "nominal-build",
        ],
        vec![
            "build",
            "source.rb",
            "--o0-route",
            "nominal-build",
            "-o",
            "out",
        ],
        vec![
            "build",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "nominal-build",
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
            "nominal-build",
        ],
        vec![
            "validate",
            "source.rb",
            "--backend",
            "own-o0",
            "--o0-route",
            "nominal-build",
        ],
        vec![
            "build-object",
            "source.rb",
            "--entry",
            "x",
            "--backend",
            "own-o0",
            "--o0-route",
            "nominal-build",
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
        feature = "own-o0-nominal-build-experimental",
        target_os = "linux",
        target_arch = "x86_64"
    )))]
    {
        assert!(!String::from_utf8_lossy(&help.stdout).contains("nominal-build"));
        let output = own(dir.path(), "absent.rb", "out");
        assert_eq!(output.status.code(), Some(1));
        assert!(stderr(&output).contains("own O0 route nominal-build unavailable"));
        assert!(output.stdout.is_empty());
    }
    #[cfg(all(
        feature = "own-o0-nominal-build-experimental",
        target_os = "linux",
        target_arch = "x86_64"
    ))]
    assert!(String::from_utf8_lossy(&help.stdout).contains("--o0-route nominal-build -o OUTPUT"));
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}
#[cfg(all(
    feature = "own-o0-nominal-build-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
mod enabled {
    use super::*;
    use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};
    fn source(width: usize, copy: bool, peer: i16) -> String {
        let formals = (0..width - 4)
            .map(|i| format!(",p{i}:u64"))
            .collect::<String>();
        let values = (0..width - 4)
            .map(|i| format!(",{}", 100 + i))
            .collect::<String>();
        let decl = if copy {
            "struct Pair{x:i16,peer:i16}"
        } else {
            ""
        };
        let value = if copy {
            format!(
                "let pair:Pair=new Pair{{x:-12345,peer:{peer}}};let a:[i16;2]=[pair.x,pair.peer];let b:[i16;2]=a;let y:i16=b[0];let m:M=M::Signed(y);"
            )
        } else {
            "let m:M=M::Signed(-12345);".to_owned()
        };
        format!(
            r#"
enum M {{Empty,Signed(i16),Flag(bool)}}
{decl}
#[verified] #[total] fn echo(a:M{formals})->M ensures{{result==old(a)}}{{return a;}}
#[verified] #[total] fn main()->i16 ensures{{result==-12345}}{{
{value} let r:M=echo(m{values});
 match r {{M::Signed(x)=>{{return x;}},M::Empty=>{{return 0;}},M::Flag(b)=>{{return 1;}}}}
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
    fn exact_nominal_build_cli_six_original_sources_no_external_tools() {
        for (width, copy, route) in [
            (6, false, "PureRegister6"),
            (9, false, "PureStack13"),
            (32, false, "PureStack32"),
            (6, true, "CopyLocalRegister6"),
            (9, true, "CopyLocalStack13"),
            (32, true, "CopyLocalStack32"),
        ] {
            let dir = private();
            let src = source(width, copy, 7);
            let input = dir.path().join("source.rb");
            fs::write(&input, &src).unwrap();
            let before = fs::metadata(&input).unwrap();
            let output = own(dir.path(), "source.rb", "first");
            assert_eq!(
                output.status.code(),
                Some(0),
                "{width}/{copy}: {}",
                stderr(&output)
            );
            let msg = String::from_utf8_lossy(&output.stdout);
            assert!(msg.contains("explicit own O0 route nominal-build"));
            assert!(msg.contains(route));
            assert!(msg.contains("full return 0xffffffffffffcfc7"));
            assert!(msg.contains("mode 0500; no generated process"));
            let second = own(dir.path(), "source.rb", "second");
            assert!(second.status.success(), "{}", stderr(&second));
            let first = dir.path().join("first");
            let bytes = fs::read(&first).unwrap();
            assert_eq!(&bytes[..4], b"\x7fELF");
            assert_eq!(fs::read(dir.path().join("second")).unwrap(), bytes);
            assert_eq!(
                rable_semantics::model_linux_elf(&bytes, 1_000_000)
                    .unwrap()
                    .exit_arg,
                (-12345i64) as u64
            );
            let m = fs::symlink_metadata(&first).unwrap();
            assert!(m.is_file());
            assert_eq!(m.mode() & 0o7777, 0o500);
            assert_eq!(m.nlink(), 1);
            rejected(
                &own(dir.path(), "source.rb", "first"),
                "destination already exists",
            );
            assert_eq!(fs::read(first).unwrap(), bytes);
            let after = fs::metadata(&input).unwrap();
            assert_eq!(
                (before.dev(), before.ino(), before.mode()),
                (after.dev(), after.ino(), after.mode())
            );
            assert_eq!(fs::read_to_string(input).unwrap(), src);
            assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 3);
        }
    }
    #[test]
    fn exact_nominal_build_cli_admission_paths_and_legacy_default_remain_distinct() {
        let dir = private();
        let src = source(9, true, 7);
        let input = dir.path().join("source.rb");
        fs::write(&input, &src).unwrap();
        let default = cli(dir.path(), &["build", "source.rb", "-o", "legacy"]);
        #[cfg(feature = "legacy-cranelift")]
        rejected(&default, "codegen:");
        #[cfg(not(feature = "legacy-cranelift"))]
        rejected(&default, "legacy native build unavailable");
        assert!(!dir.path().join("legacy").exists());
        fs::write(
            dir.path().join("refuted.rb"),
            src.replace("result==-12345", "result==0"),
        )
        .unwrap();
        rejected(&own(dir.path(), "refuted.rb", "out"), "refuted");
        fs::write(
            dir.path().join("scalar.rb"),
            "#[verified] #[total] fn main()->u8 ensures{result==42}{return 42;}",
        )
        .unwrap();
        rejected(&own(dir.path(), "scalar.rb", "out"), "nominal");
        let prefix =
            "enum E{A,B} #[verified] #[total] fn echo(v:E)->E ensures{result==old(v)}{return v;} ";
        let bool_src = format!(
            "{prefix} #[verified] #[total] fn main()->bool requires{{true}} ensures{{result==true}}{{let a:E=E::A;let v:E=echo(a);match v{{E::A=>{{return true;}}, E::B=>{{return false;}}}}}}"
        );
        fs::write(dir.path().join("bool.rb"), &bool_src).unwrap();
        let output = own(dir.path(), "bool.rb", "bool-out");
        assert!(output.status.success(), "{}", stderr(&output));
        assert!(String::from_utf8_lossy(&output.stdout).contains("full return 0x0000000000000001"));
        for (name, src, message) in [
            (
                "unit.rb",
                format!(
                    "{prefix} #[verified] #[total] fn main(){{let a:E=E::A;let v:E=echo(a);return;}}"
                ),
                "Unit stays separate",
            ),
            (
                "requires.rb",
                bool_src.replace("requires{true}", "requires{1==1}"),
                "literal true",
            ),
            (
                "parameter.rb",
                bool_src.replace("fn main()", "fn main(unused:u8)"),
                "must have no parameters",
            ),
        ] {
            fs::write(dir.path().join(name), src).unwrap();
            rejected(&own(dir.path(), name, "out"), message);
        }
        let other = dir.path().join("other");
        fs::create_dir(&other).unwrap();
        fs::set_permissions(&other, fs::Permissions::from_mode(0o700)).unwrap();
        rejected(
            &own(dir.path(), "source.rb", "other/out"),
            "same canonical private directory",
        );
        rejected(
            &own(dir.path(), "source.rb", "source.rb"),
            "distinct leaves",
        );
        rejected(&own(dir.path(), "source.rb", "trailing/"), "trailing slash");
        fs::write(dir.path().join("existing"), b"occupied").unwrap();
        symlink("missing", dir.path().join("dangling")).unwrap();
        for name in ["existing", "dangling", "other"] {
            rejected(
                &own(dir.path(), "source.rb", name),
                "destination already exists",
            );
        }
        symlink("source.rb", dir.path().join("symlink.rb")).unwrap();
        let output = own(dir.path(), "symlink.rb", "out");
        assert_eq!(output.status.code(), Some(1), "{}", stderr(&output));
        assert!(output.stdout.is_empty());
        fs::hard_link(&input, dir.path().join("alias.rb")).unwrap();
        rejected(&own(dir.path(), "source.rb", "out"), "file identity");
        fs::remove_file(dir.path().join("alias.rb")).unwrap();
        fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o755)).unwrap();
        rejected(
            &own(dir.path(), "source.rb", "out"),
            "private directory identity/owner/mode differs",
        );
        fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).unwrap();
        fs::write(
            dir.path().join("helper.rb"),
            "#[verified] #[total] pub fn extra()->u8 ensures{result==1}{return 1;}",
        )
        .unwrap();
        fs::write(dir.path().join("project.rb"), format!("mod helper;\n{src}")).unwrap();
        let verify = cli(dir.path(), &["verify", "project.rb"]);
        assert!(verify.status.success(), "{}", stderr(&verify));
        rejected(
            &own(dir.path(), "project.rb", "out"),
            "original graph disconnected",
        );
        // A live module helper survives the earlier original graph admission;
        // it must still be rejected by the direct single-source seal.
        fs::write(
            dir.path().join("helper.rb"),
            "#[verified] #[total] pub fn extra()->i16 ensures{result==-12345}{return -12345;}",
        )
        .unwrap();
        let connected = src.replace(
            "let pair:Pair=new Pair{x:-12345",
            "let signed:i16=extra();let pair:Pair=new Pair{x:signed",
        );
        assert_ne!(connected, src);
        fs::write(
            dir.path().join("project.rb"),
            format!("mod helper; use crate::helper::extra;\n{connected}"),
        )
        .unwrap();
        let verify = cli(dir.path(), &["verify", "project.rb"]);
        assert!(verify.status.success(), "{}", stderr(&verify));
        let output = own(dir.path(), "project.rb", "out");
        assert_eq!(output.status.code(), Some(1), "{}", stderr(&output));
        assert!(
            stderr(&output).contains("source syntax")
                || stderr(&output).contains("source/proof MIR differs"),
            "{}",
            stderr(&output)
        );
        assert!(!dir.path().join("out").exists());
        assert_eq!(fs::read_to_string(&input).unwrap(), src);
        assert_eq!(fs::read(dir.path().join("existing")).unwrap(), b"occupied");
        assert_eq!(
            fs::read_link(dir.path().join("dangling")).unwrap(),
            Path::new("missing")
        );
        assert!(fs::read_dir(dir.path()).unwrap().all(|e| {
            !e.unwrap()
                .file_name()
                .to_string_lossy()
                .starts_with(".rable-nominal-nonexec")
        }));
    }
    #[test]
    fn exact_nominal_build_cli_keeps_all_earlier_effect_claims_terminal() {
        let dir = private();
        for (i, (src, profile)) in [
            (
                include_str!("../../../examples/readonly-file/main.rb"),
                "closed read-only file",
            ),
            (
                include_str!("../../../examples/bulk-stream/main.rb"),
                "bounded bulk stream",
            ),
            (
                include_str!("../../../examples/bounded-stream/main.rb"),
                "bounded scalar stream",
            ),
            (
                include_str!("../../../examples/owned-byte-buffer/main.rb"),
                "closed effect",
            ),
        ]
        .into_iter()
        .enumerate()
        {
            let name = format!("effect-{i}.rb");
            fs::write(dir.path().join(&name), src).unwrap();
            rejected(
                &own(dir.path(), &name, "out"),
                &format!("does not admit the {profile} profile; no backend fallback"),
            );
        }
        let src = include_str!("../../../examples/owned-byte-buffer/main.rb")
            .replace("result == 42 || result == 0", "result == 99");
        fs::write(dir.path().join("false-effect.rb"), src).unwrap();
        let output = own(dir.path(), "false-effect.rb", "out");
        rejected(&output, "refuted");
        assert!(!stderr(&output).contains("no backend fallback"));
        assert!(!dir.path().join("out").exists());
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 5);
    }
}
