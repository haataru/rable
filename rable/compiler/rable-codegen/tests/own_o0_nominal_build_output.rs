//! Restricted ordinary Build output metadata, no generated execution.
#![cfg(all(
    feature = "own-o0-nominal-build-output",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0NominalOutputDirectory, UnifiedNominalModelRoute,
    model_experimental_own_o0_unified_nominal_held, prepare_experimental_own_o0_nominal_build,
};
use rable_logic::VerifiedProgram;
use std::{
    fs,
    os::unix::fs::{MetadataExt, PermissionsExt, symlink},
    path::Path,
};
fn proof(src: &str) -> VerifiedProgram {
    let p = rable_mir::lower(&rable_syntax::parse(src).unwrap()).unwrap();
    let result = rable_logic::verify(&p);
    result
        .verified
        .unwrap_or_else(|| panic!("{src}: {:?}", result.findings))
}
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

#[test]
fn exact_normal_nominal_build_publishes_all_six_original_source_profiles() {
    for (width, copy, route) in [
        (6, false, UnifiedNominalModelRoute::PureRegister6),
        (9, false, UnifiedNominalModelRoute::PureStack13),
        (32, false, UnifiedNominalModelRoute::PureStack32),
        (6, true, UnifiedNominalModelRoute::CopyLocalRegister6),
        (9, true, UnifiedNominalModelRoute::CopyLocalStack13),
        (32, true, UnifiedNominalModelRoute::CopyLocalStack32),
    ] {
        let src = source(width, copy, 7);
        let p = proof(&src);
        let dir = tempfile::tempdir().unwrap();
        fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).unwrap();
        let input = dir.path().join("source.rb");
        fs::write(&input, &src).unwrap();
        let before = fs::metadata(&input).unwrap();
        let root = OwnO0NominalOutputDirectory::open_private(dir.path()).unwrap();
        let a = prepare_experimental_own_o0_nominal_build(&p, &root, "source.rb").unwrap();
        let control = model_experimental_own_o0_unified_nominal_held(&p).unwrap();
        assert_eq!(a.report(), control.report());
        assert_eq!(a.report().route, route);
        assert_eq!(a.report().matched.result.words, [(-12345i64) as u64]);
        assert_eq!(
            a.report().matched.stack_word_events,
            width.saturating_sub(6) * 2
        );
        assert_eq!(a.report().matched.hidden_store_events, 3);
        a.check_binding(&p).unwrap();
        assert!(a.check_binding(&proof(&src)).is_err());
        a.publish_build(&p, "first").unwrap();
        a.publish_build(&p, "second").unwrap();
        let first = dir.path().join("first");
        let second = dir.path().join("second");
        let bytes = fs::read(&first).unwrap();
        assert_eq!(&bytes[..4], b"\x7fELF");
        assert_eq!(bytes, fs::read(&second).unwrap());
        for path in [&first, &second] {
            let m = fs::symlink_metadata(path).unwrap();
            assert!(m.is_file());
            assert_eq!(m.mode() & 0o7777, 0o500);
            assert_eq!(m.nlink(), 1);
        }
        assert_ne!(
            fs::metadata(&first).unwrap().ino(),
            fs::metadata(&second).unwrap().ino()
        );
        assert!(a.publish_build(&p, "first").is_err());
        assert_eq!(fs::read(&first).unwrap(), bytes);
        let after = fs::metadata(&input).unwrap();
        assert_eq!(
            (before.dev(), before.ino(), before.mode()),
            (after.dev(), after.ino(), after.mode())
        );
        assert_eq!(fs::read_to_string(&input).unwrap(), src);
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 3);
    }
}
#[test]
fn exact_normal_nominal_build_refuses_source_alias_leaf_existing_and_wrong_proof() {
    let src = source(9, true, 7);
    let p = proof(&src);
    let other = proof(&source(9, true, 8));
    let dir = tempfile::tempdir().unwrap();
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).unwrap();
    let input = dir.path().join("source.rb");
    fs::write(&input, &src).unwrap();
    let root = OwnO0NominalOutputDirectory::open_private(dir.path()).unwrap();
    assert!(OwnO0NominalOutputDirectory::open_private(Path::new(".")).is_err());
    let nonprivate = dir.path().join("public");
    fs::create_dir(&nonprivate).unwrap();
    fs::set_permissions(&nonprivate, fs::Permissions::from_mode(0o755)).unwrap();
    assert!(OwnO0NominalOutputDirectory::open_private(&nonprivate).is_err());
    symlink(dir.path(), dir.path().join("root-link")).unwrap();
    assert!(OwnO0NominalOutputDirectory::open_private(&dir.path().join("root-link")).is_err());
    symlink(&input, dir.path().join("source-link")).unwrap();
    assert!(prepare_experimental_own_o0_nominal_build(&p, &root, "source-link").is_err());
    assert!(
        prepare_experimental_own_o0_nominal_build(&other, &root, "source.rb")
            .unwrap_err()
            .contains("source/proof MIR differs")
    );
    let a = prepare_experimental_own_o0_nominal_build(&p, &root, "source.rb").unwrap();
    fs::write(dir.path().join("exists"), b"occupied").unwrap();
    symlink("missing", dir.path().join("dangling")).unwrap();
    for leaf in [
        "source.rb",
        "./source.rb",
        "../out",
        "sub/out",
        ".",
        "",
        "exists",
        "dangling",
        "public",
    ] {
        assert!(a.publish_build(&p, leaf).is_err(), "{leaf}");
    }
    assert!(a.publish_build(&proof(&src), "out").is_err());
    assert!(a.publish_build(&other, "out").is_err());
    fs::hard_link(&input, dir.path().join("alias")).unwrap();
    assert!(a.publish_build(&p, "out").is_err());
    fs::remove_file(dir.path().join("alias")).unwrap();
    let old_inode = fs::metadata(&input).unwrap().ino();
    fs::rename(&input, dir.path().join("old-source")).unwrap();
    fs::write(&input, &src).unwrap();
    assert_ne!(old_inode, fs::metadata(&input).unwrap().ino());
    assert!(a.publish_build(&p, "out").is_err());
    assert!(!dir.path().join("out").exists());
    assert_eq!(fs::read(dir.path().join("exists")).unwrap(), b"occupied");
    assert_eq!(
        fs::read_link(dir.path().join("dangling")).unwrap(),
        Path::new("missing")
    );
    assert_eq!(fs::read_to_string(input).unwrap(), src);
}

#[test]
fn exact_normal_nominal_build_entry_contract_and_unit_refusal() {
    let prefix =
        "enum E{A,B} #[verified] #[total] fn echo(v:E)->E ensures{result==old(v)}{return v;} ";
    let bool_src = format!(
        "{prefix} #[verified] #[total] fn main()->bool requires{{true}} ensures{{result==true}}{{let a:E=E::A;let v:E=echo(a);match v{{E::A=>{{return true;}}, E::B=>{{return false;}}}}}}"
    );
    let p = proof(&bool_src);
    let dir = tempfile::tempdir().unwrap();
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).unwrap();
    fs::write(dir.path().join("bool.rb"), &bool_src).unwrap();
    let root = OwnO0NominalOutputDirectory::open_private(dir.path()).unwrap();
    let a = prepare_experimental_own_o0_nominal_build(&p, &root, "bool.rb").unwrap();
    assert_eq!(a.report().matched.result.words, [1]);
    assert_eq!(a.report().route, UnifiedNominalModelRoute::PureRegister6);
    a.publish_build(&p, "bool-data").unwrap();
    assert_eq!(
        fs::symlink_metadata(dir.path().join("bool-data"))
            .unwrap()
            .mode()
            & 0o7777,
        0o500
    );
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
        let p = proof(&src);
        fs::write(dir.path().join(name), &src).unwrap();
        let error = prepare_experimental_own_o0_nominal_build(&p, &root, name).unwrap_err();
        assert!(error.contains(message), "{name}: {error}");
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 5);
}
