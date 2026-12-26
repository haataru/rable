#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_mir::{ModuleUnit, Program, Ty, decode_program, encode_program, resolve_modules};
use std::{fs, path::Path, process::Command};

const TYPES: &str = "pub enum Option<T>{None,Some(T)} pub enum Result<T,E>{Ok(T),Err(E)}";
const LEFT: &str = "pub struct Slot{mark:u64,signed:i16}";
const RIGHT: &str = "pub struct Slot{mark:u64,signed:i16}";
const PREFIX: &str = "mod types; mod left; mod right; use crate::types::Option as Maybe; use crate::types::Result as Reply; use crate::left::Slot as Left; use crate::right::Slot as Right; const CAP:u64=3; const TOP:u64=~0;";

fn lower(root: &str) -> Result<Program, String> {
    let mut offset = 0;
    let mut units = Vec::new();
    for (name, src) in [
        ("", root),
        ("types", TYPES),
        ("left", LEFT),
        ("right", RIGHT),
    ] {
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

fn fixture() -> Program {
    let root = format!(
        r#"
      {PREFIX}
      #[total] fn pack(x:Left)->Maybe<Left>
        ensures{{is_variant(result,Maybe::<Left>::Some) && payload(result,Maybe::<Left>::Some,0).mark==old(x).mark}}
      {{return Maybe::<Left>::Some(x);}}
      #[total] fn pack_right(x:Right)->Maybe<Right>
        ensures{{is_variant(result,Maybe::<Right>::Some) && payload(result,Maybe::<Right>::Some,0).signed==old(x).signed}}
      {{return Maybe::<Right>::Some(x);}}
      #[total] fn empty()->Maybe<[Left;0]>
        ensures{{is_variant(result,Maybe::<[Left;0]>::Some) && payload(result,Maybe::<[Left;0]>::Some,0).len()==0}}
      {{return Maybe::<[Left;0]>::Some([]);}}
      #[total] fn choose(x:u8)->Reply<[u64;CAP],bool> {{
        if x==0 {{return Reply::<[u64;CAP],bool>::Err(true);}}
        if x==129 {{return Reply::<[u64;CAP],bool>::Ok([1,TOP,3]);}}
        return Reply::<[u64;CAP],bool>::Ok([1,cast::<u64>(x),3]);
      }}
      fn main()->u64 ensures{{result==TOP}} {{
        let mut slot:Left=new Left{{mark:TOP,signed:-301}};
        let saved=pack(slot);
        slot.mark=0;
        let other=pack_right(new Right{{mark:2,signed:-32768}});
        assert(payload(other,Maybe::<Right>::Some,0).signed==-32768);
        let zero=empty();
        assert(payload(zero,Maybe::<[Left;0]>::Some,0).len()==0 && slot.mark==0);
        return payload(saved,Maybe::<Left>::Some,0).mark;
      }}
      #[verified] #[total] fn selected(x:u8)->u64 {{
        let reply:Reply<[u64;CAP],bool> = choose(x);
        match reply {{
          Reply::<[u64;3],bool>::Ok(a)=>{{return a[1];}},
          Reply::<[u64;CAP],bool>::Err(flag)=>{{return 0;}},
        }}
      }}
    "#
    );
    lower(&root).unwrap()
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
    let mut source = String::from(
        "#include <stdint.h>\ntypedef struct {uint64_t status;uint64_t value;} Result;\nextern Result rable_entry_scalar(uint64_t);\nint main(void) {\n",
    );
    for (i, (word, status, value)) in cases.into_iter().enumerate() {
        let o = rable_semantics::execute_scalar_entry(p, "selected", &[word], 100000).unwrap();
        assert_eq!((o.status, o.value), (status, value));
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
fn generic_owned_payloads_modules_aliases_and_named_array_instances_match_native_and_c() {
    let p = fixture();
    let ty = |name: &str| &p.functions.iter().find(|f| f.name == name).unwrap().ret;
    assert_ne!(ty("pack"), ty("pack_right"));
    assert_eq!(
        ty("pack").sum_layout().unwrap().words,
        ty("pack_right").sum_layout().unwrap().words
    );
    assert_eq!(ty("empty").sum_layout().unwrap().words, 1);
    assert_eq!(ty("choose").sum_layout().unwrap().words, 5);
    assert!(matches!(ty("pack"),Ty::Sum{name,..} if name.starts_with("__rable_mono_enum_agg_")));
    let bytes = encode_program(&p).unwrap();
    let decoded = decode_program(&bytes).unwrap();
    assert_eq!(decoded, p);
    let report = rable_logic::verify(&decoded);
    let token = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("main");
    rable_codegen::emit_elf(&token, &file).unwrap();
    let expected = rable_semantics::execute(&decoded, "main", &[], 100000);
    let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, u64::MAX);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&file).status().unwrap().code().unwrap(),
    )
    .unwrap();
    let object = dir.path().join("entry.o");
    rable_codegen::build_scalar_object(&token, "selected", &object).unwrap();
    assert!(
        run(Command::new("nm")
            .args(["-g", "--defined-only"])
            .arg(&object))
        .ends_with(" T rable_entry_scalar\n")
    );
    assert!(run(Command::new("nm").arg("-u").arg(&object)).is_empty());
    c_host(&decoded, dir.path());
}

#[test]
fn direct_nested_copy_sum_preserves_nominal_payload_native_and_model() {
    // Retain the former rejected source verbatim: a direct nested Copy sum
    // is now legal. Also exercise both tags and the active record payload.
    for (source, expected_bits) in [
        (
            "fn main()->u64 {let a=Maybe::<Maybe<Left>>::None;return 0;}",
            0,
        ),
        (
            r#"
            #[total] fn nested(tag:u8,x:Left)->Maybe<Maybe<Left>>
            ensures{
                (tag==0 && is_variant(result,Maybe::<Maybe<Left>>::None)) ||
                (tag==1 && is_variant(result,Maybe::<Maybe<Left>>::Some) &&
                    is_variant(payload(result,Maybe::<Maybe<Left>>::Some,0),Maybe::<Left>::None)) ||
                (tag>1 && is_variant(result,Maybe::<Maybe<Left>>::Some) &&
                    is_variant(payload(result,Maybe::<Maybe<Left>>::Some,0),Maybe::<Left>::Some) &&
                    payload(payload(result,Maybe::<Maybe<Left>>::Some,0),Maybe::<Left>::Some,0).mark==x.mark)
            } {
                if tag==0 {return Maybe::<Maybe<Left>>::None;}
                if tag==1 {return Maybe::<Maybe<Left>>::Some(Maybe::<Left>::None);}
                return Maybe::<Maybe<Left>>::Some(Maybe::<Left>::Some(x));
            }
            #[total] fn selected(tag:u8,x:Left)->u64
            ensures{(tag==0 && result==0) || (tag==1 && result==1) || (tag>1 && result==x.mark)} {
                let a=nested(tag,x);
                match a {
                    Maybe::<Maybe<Left>>::None=>{return 0;},
                    Maybe::<Maybe<Left>>::Some(b)=>{
                        match b {
                            Maybe::<Left>::None=>{return 1;},
                            Maybe::<Left>::Some(c)=>{return c.mark;},
                        }
                    },
                }
            }
            fn main()->u64 ensures{result==TOP} {
                let x=new Left{mark:TOP,signed:-301};
                assert(selected(0,x)==0);
                assert(selected(1,x)==1);
                return selected(2,x);
            }
            "#,
            u64::MAX,
        ),
    ] {
        let program = lower(&format!("{PREFIX}{source}")).unwrap();
        let decoded = decode_program(&encode_program(&program).unwrap()).unwrap();
        assert_eq!(decoded, program);
        let report = rable_logic::verify(&decoded);
        let token = report
            .verified
            .unwrap_or_else(|| panic!("{:?}", report.findings));
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("nested");
        rable_codegen::emit_elf(&token, &file).unwrap();
        let expected = rable_semantics::execute(&decoded, "main", &[], 100000);
        let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
        rable_semantics::compare_model_return(&expected, &model).unwrap();
        assert_eq!(model.exit_arg, expected_bits);
        rable_semantics::compare_linux_exit(
            &expected,
            Command::new(&file).status().unwrap().code().unwrap(),
        )
        .unwrap();
    }
}

#[test]
fn wrong_nominal_array_instance_or_unsupported_owned_payload_never_reaches_native() {
    for source in [
        "fn main()->u64 {let a=Maybe::<Left>::Some(new Left{mark:1,signed:0});let b:Maybe<Right> = a;return 0;}",
        "fn main()->u64 {let a=Maybe::<Left>::Some(new Left{mark:1,signed:0});return payload(a,Maybe::<Right>::Some,0).mark;}",
        "fn main()->u64 {let a=Reply::<[u64;CAP],bool>::Ok([1,2,3]);match a{Reply::<[u64;2],bool>::Ok(v)=>{return v[0];},Reply::<[u64;2],bool>::Err(flag)=>{return 0;},}}",
        "fn main()->u64 {let a=Maybe::<[Left;0]>::Some([]);let b:Maybe<[Right;0]> = a;return 0;}",
        "fn main()->u64 {let a=Maybe::<[u64;33]>::None;return 0;}",
        "fn main()->u64 {let a=Maybe::<Maybe<Left>>::None;let b:Maybe<Maybe<Right>> = a;return 0;}",
        "fn main()->u64 {let a=Maybe::<[Maybe<Left>;0]>::None;return 0;}",
        "enum Unit{Only} fn main()->u64 {let a=Maybe::<Unit>::None;return 0;}",
        "enum Recursive{Next(Recursive)} fn main()->u64 {return 0;}",
    ] {
        assert!(lower(&format!("{PREFIX}{source}")).is_err(), "{source}");
    }
}
