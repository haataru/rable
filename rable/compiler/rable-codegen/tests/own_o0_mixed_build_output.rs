//! Explicit restricted mixed Build library output, never generated execution.
#![cfg(all(
    feature = "own-o0-nominal-mixed-build-output",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    MixedNominalByValueRoute, OwnO0NominalOutputDirectory, prepare_experimental_own_o0_mixed_build,
};
use rable_logic::VerifiedProgram;
use std::{
    fs,
    os::unix::fs::{MetadataExt, PermissionsExt},
};
fn proof(src: &str) -> VerifiedProgram {
    let p = rable_mir::lower(&rable_syntax::parse(src).unwrap()).unwrap();
    let result = rable_logic::verify(&p);
    result
        .verified
        .unwrap_or_else(|| panic!("{src}: {:?}", result.findings))
}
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
fn dir() -> tempfile::TempDir {
    let d = tempfile::tempdir().unwrap();
    fs::set_permissions(d.path(), fs::Permissions::from_mode(0o700)).unwrap();
    d
}
#[test]
fn exact_normal_mixed_build_library_publishes_all_tiers_only_new_fixed_mode() {
    for (width, route) in [
        (6, MixedNominalByValueRoute::Register6),
        (9, MixedNominalByValueRoute::Stack13),
        (32, MixedNominalByValueRoute::Stack32),
    ] {
        for (array, bool_entry) in [(false, false), (true, true)] {
            let src = source(width, array, bool_entry);
            let p = proof(&src);
            let dir = dir();
            let leaf = dir.path().join("source.rb");
            fs::write(&leaf, &src).unwrap();
            let inode = fs::metadata(&leaf).unwrap().ino();
            let root = OwnO0NominalOutputDirectory::open_private(dir.path()).unwrap();
            let model = prepare_experimental_own_o0_mixed_build(&p, &root, "source.rb").unwrap();
            assert_eq!(model.report().matched.route, route);
            assert_eq!(
                model.report().matched.largest_live_mixed_packet_words,
                width
            );
            assert_eq!(
                model.report().matched.matched.result.words,
                [if bool_entry { 1 } else { (-1111i64) as u64 }]
            );
            assert_eq!(
                model.report().matched.matched.calls[0].result.words,
                [(-1111i64) as u64, 43]
            );
            model.check_binding(&p).unwrap();
            model.publish_build(&p, "one").unwrap();
            model.publish_build(&p, "two").unwrap();
            let one = dir.path().join("one");
            let two = dir.path().join("two");
            let bytes = fs::read(&one).unwrap();
            assert_eq!(&bytes[..4], b"\x7fELF");
            assert_eq!(fs::read(&two).unwrap(), bytes);
            for path in [one, two] {
                let m = fs::symlink_metadata(path).unwrap();
                assert!(m.is_file());
                assert_eq!(m.mode() & 0o7777, 0o500);
                assert_eq!(m.nlink(), 1);
            }
            assert_eq!(fs::metadata(&leaf).unwrap().ino(), inode);
            assert_eq!(fs::read_to_string(&leaf).unwrap(), src);
            assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 3);
        }
    }
}
#[test]
fn exact_normal_mixed_build_library_rejects_source_alias_wrong_proof_entry_and_occupants() {
    let src = source(6, false, false);
    let p = proof(&src);
    let dir = dir();
    let leaf = dir.path().join("source.rb");
    fs::write(&leaf, &src).unwrap();
    let root = OwnO0NominalOutputDirectory::open_private(dir.path()).unwrap();
    let model = prepare_experimental_own_o0_mixed_build(&p, &root, "source.rb").unwrap();
    assert!(model.publish_build(&proof(&src), "wrong").is_err());
    assert!(model.publish_build(&p, "source.rb").is_err());
    fs::write(dir.path().join("out"), b"existing").unwrap();
    assert!(model.publish_build(&p, "out").is_err());
    assert_eq!(fs::read(dir.path().join("out")).unwrap(), b"existing");
    std::os::unix::fs::symlink(&leaf, dir.path().join("alias")).unwrap();
    assert!(prepare_experimental_own_o0_mixed_build(&p, &root, "alias").is_err());
    assert!(model.publish_build(&p, "alias").is_err());
    fs::hard_link(&leaf, dir.path().join("hard")).unwrap();
    assert!(prepare_experimental_own_o0_mixed_build(&p, &root, "source.rb").is_err());
    fs::remove_file(dir.path().join("hard")).unwrap();
    fs::write(&leaf, src.replace("y:43", "y:44")).unwrap();
    assert!(model.publish_build(&p, "changed").is_err());
    assert!(!dir.path().join("changed").exists());
    for src in [
        src.replace(
            "fn main()->i16 requires{true} ensures{result==-1111}",
            "fn main() requires{true}",
        )
        .replace("return q.x;", "return;"),
        src.replace(
            "requires{true} ensures{result==-1111}",
            "requires{1==1} ensures{result==-1111}",
        ),
        src.replace("fn main()", "fn main(unused:i16)"),
        src.replace(
            "->Fields ensures{",
            "->Fields requires{true && true} ensures{",
        ),
    ] {
        let p = proof(&src);
        fs::write(dir.path().join("invalid.rb"), &src).unwrap();
        assert!(prepare_experimental_own_o0_mixed_build(&p, &root, "invalid.rb").is_err());
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 4);
}
