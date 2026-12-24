#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_codegen::{emit_elf, emit_freestanding_object};
use rable_mir::{ModuleUnit, Program, resolve_modules};
use std::{fs, path::Path, process::Command};

fn resolve(sources: &[(&[&str], &str)]) -> Result<rable_syntax::Program, String> {
    let mut offset = 0;
    let mut units = Vec::new();
    for (path, source) in sources {
        let file = rable_syntax::parse_module(source).map_err(|e| format!("{path:?}: {e:?}"))?;
        units.push(ModuleUnit {
            path: path.iter().map(|name| name.to_string()).collect(),
            file,
            offset,
        });
        offset += source.len() + 1;
    }
    resolve_modules(&units).map_err(|e| format!("{e:?}"))
}

fn lower(sources: &[(&[&str], &str)]) -> Program {
    rable_mir::lower(&resolve(sources).unwrap()).unwrap()
}

fn run(cmd: &mut Command) {
    let output = cmd.output().unwrap();
    assert!(
        output.status.success(),
        "{cmd:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
}
fn check_return(p: &Program, entry: &str, file: &Path, want: u64) {
    let model = rable_semantics::model_linux_elf(&fs::read(file).unwrap(), 100000).unwrap();
    let expected = rable_semantics::execute(p, entry, &[], 100000);
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, want);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(file).status().unwrap().code().unwrap(),
    )
    .unwrap();
}

#[test]
fn same_name_private_helpers_and_nested_imports_keep_distinct_native_symbols() {
    let root = "
      mod left; mod right;
      use crate::left::answer as read_left;
      use crate::right::answer as read_right;
      #[total] fn helper()->i64 ensures{result==5} {return 5;}
      fn main()->i64 ensures{result==-301} {return read_left()+read_right()+helper();}
      #[verified] #[total] fn selected()->i64 ensures{result==-301} {
        return read_left()+read_right()+helper();
      }
    ";
    let left = "
      mod detail;
      use crate::left::detail::delta;
      #[total] fn helper()->i64 ensures{result==-300} {return -300;}
      #[total] pub fn answer()->i64 ensures{result==-299} {return helper()+delta();}
      #[verified] #[total] pub fn main()->i64 ensures{result==99} {return 99;}
    ";
    let detail = "#[total] pub fn delta()->i64 ensures{result==1} {return 1;}";
    let right = "
      #[total] fn helper()->i64 ensures{result==-7} {return -7;}
      #[total] pub fn answer()->i64 ensures{result==-7} {return helper();}
    ";
    let sources: &[(&[&str], &str)] = &[
        (&[], root),
        (&["left"], left),
        (&["left", "detail"], detail),
        (&["right"], right),
    ];
    let p = lower(sources);
    let helper_names = p
        .functions
        .iter()
        .filter(|f| f.name.ends_with("helper"))
        .map(|f| f.name.as_str())
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(helper_names.len(), 3);
    let child_main = p
        .functions
        .iter()
        .find(|f| f.name.starts_with("__rable_module_") && f.name.ends_with("_main"))
        .unwrap();
    let report = rable_logic::verify(&p);
    let admitted = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let linux = tmp.path().join("main");
    emit_elf(&admitted, &linux).unwrap();
    check_return(&p, "main", &linux, (-301i64) as u64);
    assert!(
        emit_freestanding_object(&admitted, &child_main.name, &tmp.path().join("forbidden.o"))
            .is_err()
    );
    assert!(!tmp.path().join("forbidden.o").exists());

    let object = tmp.path().join("entry.o");
    emit_freestanding_object(&admitted, "selected", &object).unwrap();
    let syms = Command::new("nm")
        .args(["-g", "--defined-only"])
        .arg(&object)
        .output()
        .unwrap();
    assert!(syms.status.success());
    let syms = String::from_utf8_lossy(&syms.stdout);
    assert_eq!(syms.lines().count(), 1, "{syms}");
    assert!(syms.ends_with(" T rable_entry\n"), "{syms}");
    let imports = Command::new("nm").arg("-u").arg(&object).output().unwrap();
    assert!(imports.status.success() && imports.stdout.is_empty());

    const HOST: &str = r#"
.section .text.start,"ax",@progbits
.globl _start
.type _start,@function
_start:
    call rable_entry
    mov %rax,%rdi
    mov $60,%eax
    syscall
    ud2
.size _start,.-_start
.section .note.GNU-stack,"",@progbits
"#;
    fs::write(tmp.path().join("host.s"), HOST).unwrap();
    run(Command::new("as")
        .current_dir(tmp.path())
        .args(["--64", "-o", "host.o", "host.s"]));
    run(Command::new("ld").current_dir(tmp.path()).args([
        "-m",
        "elf_x86_64",
        "-static",
        "-z",
        "noexecstack",
        "-e",
        "_start",
        "-o",
        "host",
        "host.o",
        "entry.o",
    ]));
    check_return(&p, "selected", &tmp.path().join("host"), (-301i64) as u64);
}

#[test]
fn module_aliases_preserve_generic_nominal_and_function_instances() {
    let root = "
      mod a; mod b;
      use crate::a::Box as LeftBox;
      use crate::b::Box as RightBox;
      use crate::a::wrap as left_wrap;
      use crate::b::wrap as right_wrap;
      use crate::a::Tag as LeftTag;
      use crate::a::tag as left_tag;
      fn main()->u64 ensures{result==18446744073709551615} {
        let left:LeftBox<i16> = left_wrap::<i16>(-301);
        let right:RightBox<u64> = right_wrap::<u64>(18446744073709551615);
        let same:RightBox<i16> = right_wrap::<i16>(7);
        let flag:LeftTag=left_tag();
        if left.value==-301 && same.value==7 && flag==LeftTag::Ready {return right.value;}
        return 0;
      }
    ";
    let a = "
      pub struct Box<T>{value:T}
      pub enum Tag{Ready,Waiting}
      #[total] pub fn wrap<T>(x:T)->Box<T> ensures{result.value==x} {return new Box<T>{value:x};}
      #[total] pub fn tag()->Tag ensures{result==Tag::Ready} {return Tag::Ready;}
    ";
    let b = "
      pub struct Box<T>{value:T}
      #[total] pub fn wrap<T>(x:T)->Box<T> ensures{result.value==x} {return new Box<T>{value:x};}
    ";
    let p = lower(&[(&[], root), (&["a"], a), (&["b"], b)]);
    let mono = p
        .functions
        .iter()
        .filter(|f| f.name.starts_with("__rable_mono_fn_"))
        .collect::<Vec<_>>();
    assert_eq!(mono.len(), 3);
    let same_shape=mono.iter().filter(|f| matches!(&f.ret,rable_mir::Ty::Record{fields,..} if fields==&vec![("value".to_owned(),rable_mir::Ty::I16)])).collect::<Vec<_>>();
    assert_eq!(same_shape.len(), 2);
    assert_ne!(same_shape[0].name, same_shape[1].name);
    assert_ne!(same_shape[0].ret, same_shape[1].ret);
    let report = rable_logic::verify(&p);
    let admitted = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("main");
    emit_elf(&admitted, &file).unwrap();
    check_return(&p, "main", &file, u64::MAX);
}

#[test]
fn child_named_main_cannot_replace_missing_root_entry() {
    let p = lower(&[
        (&[], "mod child;"),
        (
            &["child"],
            "#[verified] #[total] pub fn main()->i64 ensures{result==42} {return 42;}",
        ),
    ]);
    let child = p
        .functions
        .iter()
        .find(|f| f.name.ends_with("_main"))
        .unwrap();
    let report = rable_logic::verify(&p);
    let admitted = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let native = tmp.path().join("main");
    let object = tmp.path().join("entry.o");
    assert!(
        emit_elf(&admitted, &native)
            .unwrap_err()
            .contains("missing main")
    );
    assert!(emit_freestanding_object(&admitted, "main", &object).is_err());
    assert!(emit_freestanding_object(&admitted, &child.name, &object).is_err());
    assert!(!native.exists() && !object.exists());
}

#[test]
fn namespace_collisions_and_cross_module_private_imports_do_not_reach_codegen() {
    let child = "#[total] fn secret()->i64 {return 1;} #[total] pub fn visible()->i64 {return 42;}";
    for root in [
        "mod child; use crate::child::secret; fn main()->i64{return secret();}",
        "mod child; use crate::child::visible as local; #[total] fn local()->i64{return 2;} fn main()->i64{return local();}",
        "mod child; use crate::child::visible as same; use crate::child::visible as same; fn main()->i64{return same();}",
        "mod child; fn main()->i64 {return 0;} fn __rable_module_5_child_6_secret()->i64{return 2;}",
    ] {
        assert!(
            resolve(&[(&[], root), (&["child"], child)]).is_err(),
            "{root}"
        );
    }
}
