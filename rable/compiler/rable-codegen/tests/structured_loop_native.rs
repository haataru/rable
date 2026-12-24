#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_mir::{Program, decode_program, encode_program};
use std::{fs, path::Path, process::Command};

const SOURCE: &str = r#"
  const TOP:u64=~0;
  #[total] fn range_control()->u64 ensures{result==3} {
    let mut n:u64=0;
    for i:u64 in 0..6 invariant{i<=4 && n<=4 && ((i<=2 && n==i)||(i>=3 && n+1==i))} {
      if i==2 {continue;}
      if i==4 {break;}
      n=n+1;
    }
    return n;
  }
  #[total] fn while_control()->u64 ensures{result==42} {
    let mut i:u64=0;
    let mut hit:u64=0;
    while i<5 invariant{i<=3 && hit<=3 && ((i<2 && hit==i)||(i>=2 && hit+1==i))} decreases{5-i} {
      i=i+1;
      if i==2 {continue;}
      if i==4 {break;}
      hit=hit+1;
    }
    return i*10+hit;
  }
  #[total] fn nested()->u64 ensures{result==3} {
    let mut visits:u64=0;
    for i:u64 in 0..3 invariant{visits==i} {
      for j:u64 in 0..4 invariant{j<=2 && ((j==0 && visits==i)||(j>=1 && visits==i+1))} {
        if j==1 {continue;}
        if j==2 {break;}
        visits=visits+1;
      }
      if i==1 {continue;}
      assert(visits==i+1);
    }
    return visits;
  }
  #[total] fn max_continue()->u64 ensures{result==1} {
    let mut n:u64=0;
    for i:u64 in 18446744073709551614..TOP invariant{i>=18446744073709551614 && n==i-18446744073709551614} {
      n=n+1;
      continue;
    }
    return n;
  }
  #[total] fn max_break_return()->u64 ensures{result==18446744073709551614} {
    let mut saved:u64=0;
    for i:u64 in 18446744073709551614..TOP invariant{i==18446744073709551614 && saved==0} {
      saved=i;
      break;
    }
    return saved;
  }
  #[total] fn early()->u64 ensures{result==8} {
    for i:u64 in 8..10 invariant{i==8} {return i;}
    return 0;
  }
  #[total] fn loan_control()->u64 ensures{result==1} {
    let mut data:[u64;3]=[0,0,0];
    for i:u64 in 0..3 invariant{forall k:u64 in 0..i {data[k]==1}} {
      let view:&mut [u64]=&mut data[0..3];
      view[i]=1;
      if i<2 {continue;}
      break;
    }
    return data[2];
  }
  fn main()->u64 ensures{result==TOP} {
    assert(range_control()==3 && while_control()==42 && nested()==3);
    assert(max_continue()==1 && max_break_return()==18446744073709551614 && early()==8 && loan_control()==1);
    return TOP;
  }
  #[verified] #[total] fn selected(mode:u8)->u64 {
    if mode==0 {return range_control();}
    if mode==1 {return while_control();}
    if mode==2 {return nested();}
    if mode==3 {return max_continue();}
    if mode==4 {return max_break_return();}
    if mode==5 {return early();}
    if mode==6 {return loan_control();}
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
        (0, 0, 3),
        (1, 0, 42),
        (2, 0, 3),
        (3, 0, 1),
        (4, 0, u64::MAX - 1),
        (5, 0, 8),
        (6, 0, 1),
        (7, 0, 0),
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
fn structured_loop_control_break_continue_and_early_return_match_native() {
    let p = parse(SOURCE).unwrap();
    let decoded = decode_program(&encode_program(&p).unwrap()).unwrap();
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
fn invalid_loop_control_scope_and_unsound_progress_or_break_claims_rejected() {
    for source in [
        "fn main()->u64{break;return 0;}",
        "fn main()->u64{continue;return 0;}",
    ] {
        assert!(parse(source).is_err(), "{source}");
    }
    for source in [
        "#[total] fn bad()->u64{let mut i:u64=0;while i<1 invariant{i==0} decreases{1-i}{continue;}return i;}fn main()->u64{return bad();}",
        "#[total] fn bad()->u64{let mut i:u64=0;while i<10 invariant{i==0} decreases{10-i}{break;}assert(i>=10);return i;}fn main()->u64{return bad();}",
        "#[total] fn bad()->u64{let mut count:u64=0;for i:u64 in 0..3 invariant{count==i}{if i==0{continue;}count=count+1;}return count;}fn main()->u64{return bad();}",
    ] {
        let p = parse(source).expect("ordinary well-typed but unverifiable body");
        assert!(rable_logic::verify(&p).verified.is_none(), "{source}");
    }
}
