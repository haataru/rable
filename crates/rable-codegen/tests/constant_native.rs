#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_mir::{
    ModuleUnit, Program, Statement, Ty, decode_program, encode_program, resolve_modules,
};
use std::{fs, path::Path, process::Command};

fn lower_modules(root: &str, config: &str) -> Result<Program, String> {
    let units = [
        ModuleUnit {
            path: vec![],
            file: rable_syntax::parse_module(root).map_err(|e| format!("{e:?}"))?,
            offset: 0,
        },
        ModuleUnit {
            path: vec!["config".into()],
            file: rable_syntax::parse_module(config).map_err(|e| format!("{e:?}"))?,
            offset: root.len() + 1,
        },
    ];
    let flat = resolve_modules(&units).map_err(|e| format!("{e:?}"))?;
    rable_mir::lower(&flat).map_err(|e| format!("{e:?}"))
}

const CONFIG: &str = "
  pub const CAPACITY:u64=BASE+1;
  pub const MASK:u8=(1<<SHIFT)|1;
  pub const INDEX:i64=1;
  pub const TOP:u64=~0;
  const BASE:u64=3;
  const SHIFT:u64=7;
";
const ROOT: &str = "
  mod config;
  use crate::config::CAPACITY as CAP;
  use crate::config::MASK;
  use crate::config::INDEX;
  use crate::config::TOP;
  struct Queue{data:[u8;CAP],marker:u64}
  #[total] fn update(q:Queue,MASK:u8)->Queue
    ensures{result.data[INDEX]==MASK && result.marker==old(q).marker}
    ensures{result.data[0]==old(q).data[0]}
  {
    let mut next:Queue=q;
    next.data[INDEX]=MASK;
    return next;
  }
  fn main()->u64 ensures{result==TOP} {
    let CAP:u8=MASK;
    let data:[u8;CAP]=[0,0,0,0];
    let q:Queue=new Queue{data:data,marker:TOP};
    let next:Queue=update(q,CAP);
    assert(next.data[INDEX]==CAP && next.data[0]==0);
    return next.marker;
  }
  #[verified] #[total] fn selected(CAP:u8)->u64 {
    let MASK:u8=MASK;
    let data:[u8;CAP]=[0,0,0,0];
    let q:Queue=new Queue{data:data,marker:TOP};
    let next:Queue=update(q,CAP);
    if next.data[INDEX]==MASK {return next.marker;}
    return cast::<u64>(next.data[INDEX]);
  }
";
const LITERALS: &str = "
  mod config;
  struct Queue{data:[u8;4],marker:u64}
  #[total] fn update(q:Queue,MASK:u8)->Queue
    ensures{result.data[1]==MASK && result.marker==old(q).marker}
    ensures{result.data[0]==old(q).data[0]}
  {
    let mut next:Queue=q;
    next.data[1]=MASK;
    return next;
  }
  fn main()->u64 ensures{result==18446744073709551615} {
    let CAP:u8=129;
    let data:[u8;4]=[0,0,0,0];
    let q:Queue=new Queue{data:data,marker:18446744073709551615};
    let next:Queue=update(q,CAP);
    assert(next.data[1]==CAP && next.data[0]==0);
    return next.marker;
  }
  #[verified] #[total] fn selected(CAP:u8)->u64 {
    let MASK:u8=129;
    let data:[u8;4]=[0,0,0,0];
    let q:Queue=new Queue{data:data,marker:18446744073709551615};
    let next:Queue=update(q,CAP);
    if next.data[1]==MASK {return next.marker;}
    return cast::<u64>(next.data[1]);
  }
";

fn run(cmd: &mut Command) -> String {
    let out = cmd.output().unwrap();
    assert!(
        out.status.success(),
        "{cmd:?}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

fn compare_linux(p: &Program, file: &Path) {
    let expected = rable_semantics::execute(p, "main", &[], 100000);
    let model = rable_semantics::model_linux_elf(&fs::read(file).unwrap(), 100000).unwrap();
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, u64::MAX);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(file).status().unwrap().code().unwrap(),
    )
    .unwrap();
}

fn actual_scalar_host(p: &Program, dir: &Path, object: &str) {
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
        code.push_str(&format!("  {{ Result r=rable_entry_scalar(UINT64_C({word})); if(r.status!=UINT64_C({status}) || r.value!=UINT64_C({value})) return {}; }}\n",i+1));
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
        object,
        "-o",
        "host",
    ]));
    run(&mut Command::new(dir.join("host")));
}

#[test]
fn imported_constants_fold_to_typed_literals_with_no_runtime_storage_and_same_native_observations()
{
    let p = lower_modules(ROOT, CONFIG).unwrap();
    let literal = lower_modules(LITERALS, "").unwrap();
    // Constant declarations add no runtime functions, slots, or allocation.
    assert_eq!(p.functions.len(), 3);
    assert_eq!(p.functions.len(), literal.functions.len());
    for (a, b) in p.functions.iter().zip(&literal.functions) {
        assert_eq!(a.name, b.name);
        assert_eq!(
            a.locals, b.locals,
            "constant declarations must not add runtime slots"
        );
        assert_eq!(a.params, b.params);
        assert_eq!(a.ret, b.ret);
    }
    let update = p.functions.iter().find(|f| f.name == "update").unwrap();
    assert_eq!(update.ret.record_layout().unwrap().words, 5);
    for name in ["main", "selected"] {
        let f = p.functions.iter().find(|f| f.name == name).unwrap();
        assert_eq!(
            f.locals.iter().find(|l| l.name == "data").unwrap().ty,
            Ty::Array(Box::new(Ty::U8), 4)
        );
    }
    // Distinct source locations survive in diagnostics; discard only those
    // positions before comparing the executable typed program shape.
    let clear_spans = |mut program: Program| {
        for statement in program
            .functions
            .iter_mut()
            .flat_map(|f| &mut f.blocks)
            .flat_map(|b| &mut b.statements)
        {
            if let Statement::Check { span, .. } = statement {
                *span = rable_syntax::Span { start: 0, end: 0 };
            }
        }
        program
    };
    assert_eq!(clear_spans(p.clone()), clear_spans(literal.clone()));
    let bytes = encode_program(&p).unwrap();
    let decoded = decode_program(&bytes).unwrap();
    assert_eq!(p, decoded);
    let dir = tempfile::tempdir().unwrap();
    for (name, program) in [("named", &decoded), ("literal", &literal)] {
        let report = rable_logic::verify(program);
        let token = report
            .verified
            .unwrap_or_else(|| panic!("{:?}", report.findings));
        let file = dir.path().join(name);
        rable_codegen::emit_elf(&token, &file).unwrap();
        compare_linux(program, &file);
        let object = format!("{name}.o");
        rable_codegen::build_scalar_object(&token, "selected", &dir.path().join(&object)).unwrap();
        actual_scalar_host(program, dir.path(), &object);
    }
    assert_eq!(
        fs::read(dir.path().join("named")).unwrap(),
        fs::read(dir.path().join("literal")).unwrap()
    );
    assert_eq!(
        fs::read(dir.path().join("named.o")).unwrap(),
        fs::read(dir.path().join("literal.o")).unwrap()
    );
}

#[test]
fn invalid_constant_programs_fail_before_verification_or_native_admission() {
    let cases = [
        (
            "mod config; fn main()->u64{return 0;}",
            "const BAD:u8=255+1;",
            "overflow",
        ),
        (
            "mod config; fn main()->u64{return 0;}",
            "const A:u64=B; const B:u64=A;",
            "dependency cycle",
        ),
        (
            "mod config; use crate::config::SECRET; fn main()->u64{return SECRET;}",
            "const SECRET:u64=1;",
            "private",
        ),
        (
            "mod config; use crate::config::CAP; fn main()->u64{return 0;} struct Queue{data:[u8;CAP],marker:u64}",
            "pub const CAP:u8=2;",
            "exact u64",
        ),
        (
            "mod config; use crate::config::CAP; fn main()->u64{return 0;} struct Queue{data:[u8;CAP],marker:u64}",
            "pub const CAP:u64=33;",
            "length exceeds 32",
        ),
        (
            "mod config; use crate::config::MASK; fn main()->u16{return MASK;}",
            "pub const MASK:u8=1;",
            "expected U16, found U8",
        ),
    ];
    for (root, config, reason) in cases {
        let error = lower_modules(root, config).unwrap_err();
        assert!(error.contains(reason), "expected {reason:?}: {error}");
    }
}
