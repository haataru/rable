#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_mir::{Program, Statement, decode_program, encode_program};
use std::{fs, path::Path, process::Command};

const SOURCE: &str = r#"
  const TOP:u64=~0;
  #[total] fn start(r:&mut [u64;1])->u64
    requires{(*r)[0]==0}
    ensures{result==4 && (*r)[0]==1}
  {(*r)[0]=1;return 4;}
  #[total] fn end(r:&mut [u64;1])->u64
    requires{(*r)[0]==1}
    ensures{result==7 && (*r)[0]==2}
  {(*r)[0]=2;return 7;}
  #[total] fn ordered()->u64 ensures{result==TOP} {
    let mut trace:[u64;1]=[0];
    let mut count:u64=0;
    for i:u64 in start(&mut trace)..end(&mut trace)
      invariant{i>=4 && i<=7 && count==i-4}
      invariant{trace[0]==2}
    {assert(trace[0]==2);count=count+1;}
    assert(count==3 && trace[0]==2);
    return TOP;
  }
  #[total] fn empty()->u64 ensures{result==2} {
    let mut trace:[u64;1]=[0];
    for i:u64 in end_reversed(&mut trace)..start_reversed(&mut trace) invariant{false} {assert(false);}
    for i:u64 in 2..2 invariant{i==2} {assert(false);}
    return trace[0];
  }
  #[total] fn end_reversed(r:&mut [u64;1])->u64
    requires{(*r)[0]==0} ensures{result==9 && (*r)[0]==1}
  {(*r)[0]=1;return 9;}
  #[total] fn start_reversed(r:&mut [u64;1])->u64
    requires{(*r)[0]==1} ensures{result==2 && (*r)[0]==2}
  {(*r)[0]=2;return 2;}
  #[total] fn maximum()->u64 ensures{result==1} {
    let mut count:u64=0;
    for i:u64 in 18446744073709551614..TOP
      invariant{i>=18446744073709551614 && count==i-18446744073709551614}
    {assert(i==18446744073709551614);count=count+1;}
    return count;
  }
  #[total] fn early()->u64 ensures{result==8} {
    for i:u64 in 8..10 invariant{i==8} {return i;}
    return 0;
  }
  fn main()->u64 ensures{result==TOP} {
    assert(empty()==2 && maximum()==1 && early()==8);
    return ordered();
  }
  #[verified] #[total] fn selected(mode:u8)->u64 {
    if mode==0 {return ordered();}
    if mode==1 {return empty();}
    if mode==2 {return maximum();}
    if mode==3 {return early();}
    return 0;
  }
"#;
fn parse(source: &str) -> Result<Program, String> {
    rable_mir::lower(&rable_syntax::parse(source).map_err(|e| format!("{e:?}"))?)
        .map_err(|e| format!("{e:?}"))
}
fn run(cmd: &mut Command) -> String {
    let output = cmd.output().unwrap();
    assert!(
        output.status.success(),
        "{cmd:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}
fn c_host(p: &Program, dir: &Path) {
    let cases = [
        (0, 0, u64::MAX),
        (1, 0, 2),
        (2, 0, 1),
        (3, 0, 8),
        (4, 0, 0),
        (255, 0, 0),
        (256, 1, 0),
        (u64::MAX, 1, 0),
    ];
    let mut source = String::from(
        "#include <stdint.h>\ntypedef struct {uint64_t status;uint64_t value;} Result;\nextern Result rable_entry_scalar(uint64_t);\nint main(void) {\n",
    );
    for (i, (word, status, value)) in cases.into_iter().enumerate() {
        let observed =
            rable_semantics::execute_scalar_entry(p, "selected", &[word], 100000).unwrap();
        assert_eq!((observed.status, observed.value), (status, value));
        source.push_str(&format!("  {{Result r=rable_entry_scalar(UINT64_C({word})); if(r.status!=UINT64_C({status}) || r.value!=UINT64_C({value})) return {};}}\n",i+1));
    }
    source.push_str("return 0;\n}\n");
    fs::write(dir.join("host.c"), source).unwrap();
    run(Command::new("cc").current_dir(dir).args([
        "-std=c11",
        "-O2",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-Wl,-z,noexecstack",
        "host.c",
        "entry.o",
        "-o",
        "host",
    ]));
    run(&mut Command::new(dir.join("host")));
}

#[test]
fn verified_range_endpoint_effect_order_empty_maximum_and_early_return_match_native() {
    let p = parse(SOURCE).unwrap();
    for (name, expected) in [
        ("ordered", vec!["start", "end"]),
        ("empty", vec!["end_reversed", "start_reversed"]),
    ] {
        let f = p.functions.iter().find(|f| f.name == name).unwrap();
        let calls: Vec<_> = f
            .blocks
            .iter()
            .flat_map(|b| &b.statements)
            .filter_map(|s| match s {
                Statement::Call { function, .. } => Some(function.as_str()),
                _ => None,
            })
            .collect();
        assert_eq!(calls, expected);
    }
    let bytes = encode_program(&p).unwrap();
    let decoded = decode_program(&bytes).unwrap();
    assert_eq!(p, decoded);
    let report = rable_logic::verify(&decoded);
    let token = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("main");
    rable_codegen::emit_elf(&token, &file).unwrap();
    let expected = rable_semantics::execute(&decoded, "main", &[], 100000);
    let actual = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    rable_semantics::compare_model_return(&expected, &actual).unwrap();
    assert_eq!(actual.exit_arg, u64::MAX);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&file).status().unwrap().code().unwrap(),
    )
    .unwrap();
    let obj = dir.path().join("entry.o");
    rable_codegen::build_scalar_object(&token, "selected", &obj).unwrap();
    assert!(
        run(Command::new("nm").args(["-g", "--defined-only"]).arg(&obj))
            .ends_with(" T rable_entry_scalar\n")
    );
    assert!(run(Command::new("nm").arg("-u").arg(&obj)).is_empty());
    c_host(&decoded, dir.path());
}

#[test]
fn invalid_range_type_binder_loan_invariant_and_overflow_do_not_admit_native() {
    for source in [
        "fn main()->u64{for i:bool in false..true {}return 0;}",
        "fn main()->u64{for i:u64 in 0..1 {i=0;}return 0;}",
        "fn main()->u64{let mut a:[u64;1]=[0];let s:&[u64]=&a[0..1];for i:u64 in 0..1{a[i]=1;assert(s[i]==0);}return 0;}",
    ] {
        assert!(parse(source).is_err(), "{source}");
    }
    for source in [
        "#[total] fn bad()->u64{for i:u64 in 1..1 invariant{false}{}return 0;}fn main()->u64{return bad();}",
        "#[total] fn bad()->u64{let mut n:u64=18446744073709551615;for i:u64 in 0..1 invariant{n==18446744073709551615}{n=n+1;}return n;}fn main()->u64{return bad();}",
    ] {
        let p = parse(source).expect("ordinary well-typed but unverifiable body");
        let report = rable_logic::verify(&p);
        assert!(report.verified.is_none(), "{source}");
    }
}
