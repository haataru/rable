#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_mir::{ModuleUnit, Program, resolve_modules};
use std::{fs, path::Path, process::Command};

fn compile_source(source: &str) -> Program {
    rable_mir::lower(&rable_syntax::parse(source).unwrap_or_else(|e| panic!("{source}: {e:?}")))
        .unwrap_or_else(|e| panic!("{source}: {e:?}"))
}
fn compare(p: &Program, entry: &str, file: &Path, want: u64) {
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
fn native(p: &Program, want: u64) {
    let report = rable_logic::verify(p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("main");
    rable_codegen::emit_elf(&sealed, &file).unwrap();
    compare(p, "main", &file, want);
}
fn run(cmd: &mut Command) {
    let out = cmd.output().unwrap();
    assert!(
        out.status.success(),
        "{cmd:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}
fn freestanding(p: &Program, want: u64) {
    let report = rable_logic::verify(p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("entry.o");
    rable_codegen::emit_freestanding_object(&sealed, "selected", &file).unwrap();
    let exports = Command::new("nm")
        .args(["-g", "--defined-only"])
        .arg(&file)
        .output()
        .unwrap();
    assert!(exports.status.success());
    let symbols = String::from_utf8_lossy(&exports.stdout);
    assert_eq!(symbols.lines().count(), 1, "{symbols}");
    assert!(symbols.ends_with(" T rable_entry\n"));
    let imports = Command::new("nm").arg("-u").arg(&file).output().unwrap();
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
    compare(p, "selected", &tmp.path().join("host"), want);
}

#[test]
fn specialized_result_alternatives_and_option_tags_have_canonical_native_snapshots() {
    let sources=[
        ("
          enum Result<T,E>{Ok(T),Err(E)}
          #[total] fn ok(x:i16)->Result<i16,bool>
            ensures{is_variant(result,Result::<i16,bool>::Ok) && payload(result,Result::<i16,bool>::Ok,0)==x}
          {return Result::<i16,bool>::Ok(x);}
          #[total] fn copy<T,E>(v:Result<T,E>)->Result<T,E> ensures{result==old(v)} {return v;}
          fn main()->i16 ensures{result==-301} {
            let mut r:Result<i16,bool> = ok(-301);
            let saved:Result<i16,bool> = copy::<i16,bool>(r);
            r=Result::<i16,bool>::Err(true);
            r=Result::<i16,bool>::Ok(-301);
            if r==saved {
              match saved {
                Result::<i16,bool>::Ok(value)=>{return value;},
                Result::<i16,bool>::Err(flag)=>{return 0;},
              }
            }
            return 1;
          }
        ",(-301i64) as u64),
        ("
          enum Result<T,E>{Ok(T),Err(E)}
          #[total] fn err(flag:bool)->Result<u64,bool>
            ensures{is_variant(result,Result::<u64,bool>::Err) && payload(result,Result::<u64,bool>::Err,0)==flag}
          {return Result::<u64,bool>::Err(flag);}
          fn main()->bool ensures{result} {
            let mut r:Result<u64,bool> = Result::<u64,bool>::Ok(18446744073709551615);
            r=err(true);
            let saved:Result<u64,bool> = r;
            r=Result::<u64,bool>::Ok(123);
            r=Result::<u64,bool>::Err(true);
            if r==saved {return payload(r,Result::<u64,bool>::Err,0);}
            return false;
          }
        ",1),
        ("
          enum Option<T>{None,Some(T)}
          #[total] fn some(x:u64)->Option<u64> ensures{is_variant(result,Option::<u64>::Some) && payload(result,Option::<u64>::Some,0)==x}
          {return Option::<u64>::Some(x);}
          fn main()->u64 ensures{result==18446744073709551615} {
            let mut o:Option<u64> = some(18446744073709551615);
            let saved:Option<u64> = o;
            o=Option::<u64>::None;
            if o==Option::<u64>::None {
              match saved {
                Option::<u64>::None => {return 0;},
                Option::<u64>::Some(value)=>{return value;},
              }
            }
            return 1;
          }
        ",u64::MAX),
    ];
    for (source, want) in sources {
        native(&compile_source(source), want);
    }
}

#[test]
fn generic_sum_hidden_return_and_stack_arguments_reach_exact_word_budget() {
    let fields = vec!["T"; 15].join(",");
    let payload = (0..15)
        .map(|i| {
            if i == 14 {
                u64::MAX.to_string()
            } else {
                i.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join(",");
    let vals = (0..15).map(|i| i.to_string()).collect::<Vec<_>>().join(",");
    let source = format!(
        "
      enum Wide<T>{{Empty,V({fields})}}
      #[total] fn pass<T>(a:Wide<T>,b:[i64;15])->Wide<T> ensures{{result==a}} {{return a;}}
      fn main()->u64 ensures{{result==18446744073709551615}} {{
        let a:Wide<u64> = Wide::<u64>::V({payload});
        let b:[i64;15]=[{vals}];
        let out:Wide<u64> = pass::<u64>(a,b);
        return payload(out,Wide::<u64>::V,14);
      }}
    "
    );
    let p = compile_source(&source);
    let pass = p
        .functions
        .iter()
        .find(|f| f.name.starts_with("__rable_mono_fn_"))
        .unwrap();
    assert!(matches!(&pass.ret,rable_mir::Ty::Sum{variants,..} if variants[1].1.len()==15));
    native(&p, u64::MAX);
    let over = source
        .replace("[i64;15]", "[i64;16]")
        .replace(&format!("[{vals}]"), &format!("[{vals},15]"));
    assert!(
        match rable_syntax::parse(&over) {
            Ok(ast) => rable_mir::lower(&ast).is_err(),
            Err(_) => true,
        },
        "33-word private ABI should never lower"
    );
}

#[test]
fn same_physical_generic_sum_layout_does_not_authorize_cross_conversion() {
    let source = "
      enum Result<T,E>{Ok(T),Err(E)}
      #[total] fn take(v:Result<i64,u64>)->i64 ensures{result==0} {return 0;}
      fn main()->i64 {
        let v:Result<u64,i64> = Result::<u64,i64>::Ok(1);
        return take(v);
      }
    ";
    assert!(rable_mir::lower(&rable_syntax::parse(source).unwrap()).is_err());
    let source = "
      enum Result<T,E>{Ok(T),Err(E)}
      fn main()->i64 {
        let mut a:Result<i64,u64> = Result::<i64,u64>::Ok(-10);
        let b:Result<u64,i64> = Result::<u64,i64>::Ok(1);
        a=b;
        return 0;
      }
    ";
    assert!(rable_mir::lower(&rable_syntax::parse(source).unwrap()).is_err());
    // Positive witness: both types coexist; native projection remains typed.
    let source = "
      enum Result<T,E>{Ok(T),Err(E)}
      fn main()->i64 ensures{result==-301} {
        let a:Result<i64,u64> = Result::<i64,u64>::Ok(-301);
        let b:Result<u64,i64> = Result::<u64,i64>::Err(-301);
        if is_variant(a,Result::<i64,u64>::Ok) && is_variant(b,Result::<u64,i64>::Err) {
          if payload(a,Result::<i64,u64>::Ok,0)==payload(b,Result::<u64,i64>::Err,0) {
            return payload(a,Result::<i64,u64>::Ok,0);
          }
        }
        return 0;
      }
    ";
    let p = compile_source(source);
    let names = p
        .functions
        .iter()
        .flat_map(|f| &f.locals)
        .filter_map(|l| match &l.ty {
            rable_mir::Ty::Sum { name, .. } => Some(name),
            _ => None,
        })
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(names.len(), 2);
    native(&p, (-301i64) as u64);
}

#[test]
fn generic_result_option_module_aliases_reach_closed_native_and_freestanding_entry() {
    let types = "
      pub enum Result<T,E>{Ok(T),Err(E)}
      pub enum Option<T>{None,Some(T)}
    ";
    let operations="
      use crate::types::Result as Reply;
      use crate::types::Option as Maybe;
      #[total] pub fn answer(x:u64)->Reply<u64,bool>
        ensures{is_variant(result,Reply::<u64,bool>::Ok) && payload(result,Reply::<u64,bool>::Ok,0)==x}
      {return Reply::<u64,bool>::Ok(x);}
      #[total] pub fn lookup(x:u64)->Maybe<u64>
        ensures{is_variant(result,Maybe::<u64>::Some) && payload(result,Maybe::<u64>::Some,0)==x}
      {return Maybe::<u64>::Some(x);}
    ";
    let root = "
      mod types; mod ops;
      use crate::types::Result as Outcome;
      use crate::types::Option as Optional;
      use crate::ops::answer as read;
      use crate::ops::lookup;
      #[verified] #[total] fn selected()->u64 ensures{result==18446744073709551615} {
        let r:Outcome<u64,bool> = read(18446744073709551615);
        match r {
          Outcome::<u64,bool>::Ok(x)=>{
            let o:Optional<u64> = lookup(x);
            match o {
              Optional::<u64>::Some(y)=>{return y;},
              Optional::<u64>::None=>{return 0;},
            }
          },
          Outcome::<u64,bool>::Err(flag)=>{return 0;},
        }
      }
    ";
    let mut offset = 0;
    let mut modules = Vec::new();
    for (path, source) in [("", root), ("types", types), ("ops", operations)] {
        let file = rable_syntax::parse_module(source).unwrap();
        modules.push(ModuleUnit {
            path: if path.is_empty() {
                vec![]
            } else {
                vec![path.to_owned()]
            },
            file,
            offset,
        });
        offset += source.len() + 1;
    }
    let p = rable_mir::lower(&resolve_modules(&modules).unwrap()).unwrap();
    freestanding(&p, u64::MAX);
}
