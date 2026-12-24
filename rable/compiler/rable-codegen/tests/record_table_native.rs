#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_mir::Program;
use std::{fs, path::Path, process::Command};

fn fixture() -> Program {
    // Ten three-word records, a scalar argument and an aggregate result
    // pointer exercise exactly the maximum 32-word private calling ABI.
    let elements = (0..10)
        .map(|i| format!("new Cell{{signed:-301,mark:{},ready:false}}", i + 1))
        .collect::<Vec<_>>()
        .join(",");
    let source = format!(
        r#"
      const CAP:u64=10;
      const TOP:u64=~0;
      struct Cell{{signed:i16,mark:u64,ready:bool}}
      #[total] fn replace(a:[Cell;CAP],marker:u64)->[Cell;CAP]
        ensures{{result[9].mark==marker && result[9].ready}}
        ensures{{result[0].mark==old(a)[0].mark && result[0].signed==old(a)[0].signed}}
      {{
        let mut next:[Cell;CAP]=a;
        next[9]=new Cell{{signed:-32768,mark:marker,ready:true}};
        return next;
      }}
      #[total] fn empty()->[Cell;0] {{return [];}}
      fn main()->u64 ensures{{result==TOP}} {{
        let a:[Cell;CAP]=[{elements}];
        let b:[Cell;CAP]=replace(a,TOP);
        assert(a[9].mark==10 && !a[9].ready && b[0].mark==1 && b[9].ready);
        assert(empty().len()==0);
        return b[9].mark;
      }}
      #[verified] #[total] fn selected(x:u8)->u64 {{
        let a:[Cell;CAP]=[{elements}];
        let mut marker:u64=cast::<u64>(x);
        if x==129 {{marker=TOP;}}
        let b:[Cell;CAP]=replace(a,marker);
        return b[9].mark;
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
fn verified_record_table_exact_word_abi_and_empty_result_match_native_and_hosted_c() {
    let p = fixture();
    let replace = p.functions.iter().find(|f| f.name == "replace").unwrap();
    assert_eq!(replace.ret.owned_record_array_layout().unwrap().words, 30);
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
