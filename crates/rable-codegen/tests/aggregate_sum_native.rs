#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_mir::Program;
use std::{fs, path::Path, process::Command};

fn fixture() -> Program {
    // 27 record-array payload words + 3 alternate payload words + tag = 31.
    // Copy's hidden aggregate return word reaches exactly 32 ABI words.
    let cells = (0..9)
        .map(|i| {
            format!(
                "new Cell{{signed:-301,mark:{},ready:true}}",
                if i == 8 {
                    "TOP".to_owned()
                } else {
                    i.to_string()
                }
            )
        })
        .collect::<Vec<_>>()
        .join(",");
    let source = format!(
        r#"
      const CAP:u64=9;
      const TOP:u64=~0;
      struct Cell{{signed:i16,mark:u64,ready:bool}}
      enum Reply{{Empty,Ready([Cell;CAP],[u64;0]),Rejected(Cell)}}
      #[total] fn copy(a:Reply)->Reply
        requires{{is_variant(a,Reply::Ready)}}
        ensures{{is_variant(result,Reply::Ready) && payload(result,Reply::Ready,0)[8].mark==payload(old(a),Reply::Ready,0)[8].mark}}
        ensures{{payload(result,Reply::Ready,1).len()==0}}
      {{return a;}}
      #[total] fn pick(x:u8)->Reply {{
        if x==129 {{return Reply::Ready([{cells}],[]);}}
        if x==0 {{return Reply::Empty;}}
        return Reply::Rejected(new Cell{{signed:-32768,mark:cast::<u64>(x),ready:false}});
      }}
      fn main()->u64 ensures{{result==TOP}} {{
        let mut a:[Cell;CAP]=[{cells}];
        let out:Reply=copy(Reply::Ready(a,[]));
        a[8]=new Cell{{signed:0,mark:0,ready:false}};
        let saved:[Cell;CAP]=payload(out,Reply::Ready,0);
        assert(payload(out,Reply::Ready,1).len()==0 && a[8].mark==0);
        return saved[8].mark;
      }}
      #[verified] #[total] fn selected(x:u8)->u64 {{
        let reply:Reply=pick(x);
        match reply {{
          Reply::Empty=>{{return 0;}},
          Reply::Ready(cells,empty)=>{{return cells[8].mark;}},
          Reply::Rejected(cell)=>{{return cell.mark;}},
        }}
      }}
    "#
    );
    rable_mir::lower(&rable_syntax::parse(&source).unwrap()).unwrap()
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
        (0, 0, 0),
        (1, 0, 1),
        (128, 0, 128),
        (129, 0, u64::MAX),
        (255, 0, 255),
        (256, 1, 0),
        (u64::MAX, 1, 0),
    ];
    let mut code = String::from(
        "#include <stdint.h>\ntypedef struct {uint64_t status;uint64_t value;} Result;\nextern Result rable_entry_scalar(uint64_t);\nint main(void) {\n",
    );
    for (i, (word, status, value)) in cases.into_iter().enumerate() {
        let observed =
            rable_semantics::execute_scalar_entry(p, "selected", &[word], 100000).unwrap();
        assert_eq!((observed.status, observed.value), (status, value));
        code.push_str(&format!("  {{Result r=rable_entry_scalar(UINT64_C({word})); if(r.status!=UINT64_C({status}) || r.value!=UINT64_C({value})) return {};}}\n",i+1));
    }
    code.push_str("return 0;\n}\n");
    fs::write(dir.join("host.c"), code).unwrap();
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
fn verified_owned_aggregate_sum_contract_copy_and_match_cross_native_word_boundary() {
    let p = fixture();
    let copy = p.functions.iter().find(|f| f.name == "copy").unwrap();
    assert_eq!(copy.ret.sum_layout().unwrap().words, 31);
    let report = rable_logic::verify(&p);
    let token = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("main");
    rable_codegen::emit_elf(&token, &file).unwrap();
    let expected = rable_semantics::execute(&p, "main", &[], 100000);
    let actual = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    rable_semantics::compare_model_return(&expected, &actual).unwrap();
    assert_eq!(actual.exit_arg, u64::MAX);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&file).status().unwrap().code().unwrap(),
    )
    .unwrap();
    let entry = dir.path().join("entry.o");
    rable_codegen::build_scalar_object(&token, "selected", &entry).unwrap();
    assert!(
        run(Command::new("nm")
            .args(["-g", "--defined-only"])
            .arg(&entry))
        .ends_with(" T rable_entry_scalar\n")
    );
    assert!(run(Command::new("nm").arg("-u").arg(&entry)).is_empty());
    c_host(&p, dir.path());
}
