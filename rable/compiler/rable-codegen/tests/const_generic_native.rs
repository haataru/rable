#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_mir::{
    ModuleUnit, Program, Statement, Ty, decode_program, encode_program, resolve_modules,
};
use std::{fs, path::Path, process::Command};

const CONFIG: &str = "pub const CAPACITY:u64=BASE+1; pub const EQUAL:u64=1+2; pub const LONG:u64=15*2; const BASE:u64=2;";
const TYPES: &str = "pub struct Buffer<T,const N:u64>{data:[T;N],marker:u64}";
const ROOT_PREFIX: &str = "mod config; mod types; use crate::config::CAPACITY as CAP; use crate::config::EQUAL as SAME; use crate::config::LONG as BIG; use crate::types::Buffer as Buf; const TOP:u64=~0;";

fn lower(root: &str) -> Result<Program, String> {
    let mut offset = 0;
    let mut units = Vec::new();
    for (name, src) in [("", root), ("config", CONFIG), ("types", TYPES)] {
        units.push(ModuleUnit {
            path: if name.is_empty() {
                vec![]
            } else {
                vec![name.to_owned()]
            },
            file: rable_syntax::parse_module(src).map_err(|e| format!("{e:?}"))?,
            offset,
        });
        offset += src.len() + 1;
    }
    let flat = resolve_modules(&units).map_err(|e| format!("{e:?}"))?;
    rable_mir::lower(&flat).map_err(|e| format!("{e:?}"))
}
fn fixtures() -> (Program, Program) {
    let zeros = vec!["0"; 30].join(",");
    let root = format!(
        r#"
      {ROOT_PREFIX}
      #[total] fn fill(b:Buf<u64,const CAP>,x:u64)->Buf<u64,const SAME>
        ensures{{result.data[1]==x && result.marker==old(b).marker}}
      {{let mut out=b;out.data[1]=x;return out;}}
      #[total] fn big_copy(b:Buf<u64,const BIG>)->Buf<u64,const 30>
        ensures{{result.data[29]==old(b).marker && result.marker==old(b).marker}}
      {{let mut out=b;out.data[29]=b.marker;return out;}}
      #[total] fn zero()->Buf<u64,const 0> {{return new Buf<u64,const 0>{{data:[],marker:7}};}}
      #[total] fn two()->Buf<u64,const 2> {{return new Buf<u64,const 2>{{data:[1,2],marker:8}};}}
      fn main()->u64 ensures{{result==TOP}} {{
        let BIG:u64=0;
        let b:Buf<u64,const BIG> =new Buf<u64,const 30>{{data:[{zeros}],marker:TOP}};
        let after=big_copy(b);
        let tiny:Buf<u64,const CAP> =new Buf<u64,const 3>{{data:[1,2,3],marker:4}};
        let other:Buf<u64,const SAME> =fill(tiny,5);
        assert(other.data[1]==5 && BIG==0 && b.data[29]==0);
        assert(zero().data.len()==0 && two().data.len()==2);
        return after.data[29];
      }}
      #[verified] #[total] fn selected(x:u8)->u64 {{
        let CAP:u64=0;
        let b:Buf<u64,const CAP> =new Buf<u64,const 3>{{data:[1,0,3],marker:8}};
        let mut marker:u64=cast::<u64>(x);
        if x==129 {{marker=TOP;}}
        return fill(b,marker).data[1];
      }}
    "#
    );
    let literal = root
        .replace("const CAP>", "const 3>")
        .replace("const SAME>", "const 3>")
        .replace("const BIG>", "const 30>");
    (lower(&root).unwrap(), lower(&literal).unwrap())
}
fn no_spans(mut p: Program) -> Program {
    for s in p
        .functions
        .iter_mut()
        .flat_map(|f| &mut f.blocks)
        .flat_map(|b| &mut b.statements)
    {
        if let Statement::Check { span, .. } = s {
            *span = rable_syntax::Span::default();
        }
    }
    p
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
fn c_host(p: &Program, dir: &Path, obj: &str) {
    let cases = [
        (0, 0, 0),
        (1, 0, 1),
        (128, 0, 128),
        (129, 0, u64::MAX),
        (255, 0, 255),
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
        obj,
        "-o",
        "host",
    ]));
    run(&mut Command::new(dir.join("host")));
}

#[test]
fn const_generic_imported_aliases_and_literal_instances_are_same_native_program() {
    let (p, literal) = fixtures();
    let f = |name: &str| p.functions.iter().find(|f| f.name == name).unwrap();
    assert_eq!(f("fill").ret, f("fill").locals[0].ty);
    assert_eq!(f("big_copy").ret, f("big_copy").locals[0].ty);
    assert_eq!(f("fill").ret.record_layout().unwrap().words, 4);
    assert_eq!(f("big_copy").ret.record_layout().unwrap().words, 31); // + hidden result pointer = 32
    assert_eq!(f("zero").ret.record_layout().unwrap().words, 1);
    assert_eq!(f("two").ret.record_layout().unwrap().words, 3);
    assert_ne!(f("two").ret, f("fill").ret);
    assert!(
        matches!(&f("fill").ret,Ty::Record{name,..} if name.starts_with("__rable_mono_record_const_"))
    );
    assert_eq!(no_spans(p.clone()), no_spans(literal.clone()));
    let decoded = decode_program(&encode_program(&p).unwrap()).unwrap();
    assert_eq!(p, decoded);
    let dir = tempfile::tempdir().unwrap();
    for (name, program) in [("named", &decoded), ("literal", &literal)] {
        let report = rable_logic::verify(program);
        let token = report
            .verified
            .unwrap_or_else(|| panic!("{:?}", report.findings));
        let file = dir.path().join(name);
        rable_codegen::emit_elf(&token, &file).unwrap();
        let expected = rable_semantics::execute(program, "main", &[], 100000);
        let actual = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
        rable_semantics::compare_model_return(&expected, &actual).unwrap();
        assert_eq!(actual.exit_arg, u64::MAX);
        rable_semantics::compare_linux_exit(
            &expected,
            Command::new(&file).status().unwrap().code().unwrap(),
        )
        .unwrap();
        let object = format!("{name}.o");
        rable_codegen::build_scalar_object(&token, "selected", &dir.path().join(&object)).unwrap();
        c_host(program, dir.path(), &object);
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
fn const_generic_wrong_nominal_kind_capacity_or_private_abi_denied_before_native() {
    for src in [
        "fn main()->u64{let a:Buf<u64,const 2> =new Buf<u64,const 2>{data:[1,2],marker:0};let b:Buf<u64,const 3> =a;return 0;}",
        "fn main()->u64{let a=new Buf<u64,const 32>{data:[],marker:0};return 0;}",
        "#[total] fn huge(b:Buf<u64,const 31>)->Buf<u64,const 31>{return b;} fn main()->u64{return 0;}",
        "const BAD:u8=3; fn main()->u64{let a=new Buf<u64,const BAD>{data:[1,2,3],marker:0};return 0;}",
        "fn main()->u64{let a=new Buf<u64, u64>{data:[],marker:0};return 0;}",
    ] {
        assert!(lower(&format!("{ROOT_PREFIX}{src}")).is_err(), "{src}");
    }
}
