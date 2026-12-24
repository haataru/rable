#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_mir::{
    CheckKind, Expr, ExprKind, ModuleUnit, Place, Program, Statement, Ty, decode_program,
    encode_program, resolve_modules,
};
use std::{fs, path::Path, process::Command};

fn artifact_program() -> Program {
    let types = "
      pub struct Buffer{ data:[u16;4], head:u64 }
      pub struct State{ buffer:Buffer, marker:u64 }
    ";
    let ops = "
      use crate::types::Buffer;
      use crate::types::State;
      #[total] pub fn apply(s:State,idx:u64,count:u64,mask:u16)->State
        requires{idx==1 && count==3}
        ensures{result.buffer.data[idx]==(old(s).buffer.data[idx] ^ (mask << count))}
        ensures{result.buffer.data[0]==old(s).buffer.data[0]}
        ensures{result.buffer.head==old(s).buffer.head && result.marker==old(s).marker}
      {
        let mut next:State=s;
        next.buffer.data[idx]=next.buffer.data[idx] ^ (mask << count);
        return next;
      }
    ";
    let root="
      mod types; mod ops;
      use crate::types::State;
      use crate::types::Buffer;
      use crate::ops::apply;
      fn main()->u64 ensures{result==18446744073709551615} {
        let state:State=new State{buffer:new Buffer{data:[1,2,3,4],head:2},marker:18446744073709551615};
        let updated:State=apply(state,1,3,1);
        assert(updated.buffer.data[1]==10 && updated.buffer.data[0]==1 && updated.buffer.head==2);
        return updated.marker;
      }
      #[verified] #[total] fn selected(mask:u16,count:u64)->u64 {
        if count<16 {
          let bits:u16=mask << count;
          if bits>=32768 {return 18446744073709551615;}
          return cast::<u64>(bits);
        }
        return 0;
      }
    ";
    let mut offset = 0;
    let mut units = Vec::new();
    for (name, source) in [("", root), ("types", types), ("ops", ops)] {
        units.push(ModuleUnit {
            path: if name.is_empty() {
                vec![]
            } else {
                vec![name.to_owned()]
            },
            file: rable_syntax::parse_module(source).unwrap(),
            offset,
        });
        offset += source.len() + 1;
    }
    rable_mir::lower(&resolve_modules(&units).unwrap()).unwrap()
}

fn run(cmd: &mut Command) -> String {
    let output = cmd.output().unwrap();
    assert!(
        output.status.success(),
        "{cmd:?} returned {:?}: {}",
        output.status.code(),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

fn actual_scalar_host(p: &Program, dir: &Path, object: &str) {
    // All candidates are exact 64-bit transported words. Independently
    // verify the model's status/value and compare the real C caller to it.
    let cases = [
        ([1, 15], 0, u64::MAX),
        ([65535, 0], 0, u64::MAX),
        ([7, 1], 0, 14),
        ([0, 15], 0, 0),
        ([1, 16], 0, 0),
        ([1, u64::MAX], 0, 0),
        ([65536, 0], 1, 0),
        ([u64::MAX, 0], 1, 0),
    ];
    let mut code = String::from(
        "
#include <stdint.h>
typedef struct {uint64_t status;uint64_t value;} Result;
_Static_assert(sizeof(Result)==16,\"unexpected transport size\");
extern Result rable_entry_scalar(uint64_t,uint64_t);
int main(void) {
",
    );
    for (i, (words, status, value)) in cases.into_iter().enumerate() {
        let observed =
            rable_semantics::execute_scalar_entry(p, "selected", &words, 100000).unwrap();
        assert_eq!((observed.status, observed.value), (status, value));
        code.push_str(&format!("  {{ Result r=rable_entry_scalar(UINT64_C({}),UINT64_C({})); if(r.status!=UINT64_C({status}) || r.value!=UINT64_C({value})) return {}; }}\n",words[0],words[1],i+1));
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
fn canonical_typed_mir_roundtrip_reverifies_to_identical_native_and_scalar_objects() {
    let p = artifact_program();
    assert!(
        p.functions
            .iter()
            .any(|f| f.name.starts_with("__rable_module_") && f.name.ends_with("_apply"))
    );
    let statements = p
        .functions
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.statements)
        .collect::<Vec<_>>();
    assert!(statements.iter().any(|s| matches!(
        s,
        Statement::Assign {
            place: Place::FieldIndex { .. },
            ..
        }
    )));
    assert!(statements.iter().any(|s| matches!(
        s,
        Statement::Check {
            kind: CheckKind::Shift,
            ..
        }
    )));
    let encoded = encode_program(&p).unwrap();
    assert!(encoded.starts_with(b"RABLEMIR"));
    let decoded = decode_program(&encoded).unwrap();
    assert_eq!(decoded, p);
    assert_eq!(encode_program(&decoded).unwrap(), encoded);
    assert_eq!(encode_program(&artifact_program()).unwrap(), encoded);

    // Independent ordinary verification of both identical typed programs,
    // never deserializing a VerifiedProgram or bypassing the proof gate.
    let original = rable_logic::verify(&p);
    let sealed_original = original
        .verified
        .unwrap_or_else(|| panic!("{:?}", original.findings));
    let replay = rable_logic::verify(&decoded);
    let sealed_replay = replay
        .verified
        .unwrap_or_else(|| panic!("{:?}", replay.findings));
    let dir = tempfile::tempdir().unwrap();
    let first = dir.path().join("first");
    let second = dir.path().join("second");
    rable_codegen::emit_elf(&sealed_original, &first).unwrap();
    rable_codegen::emit_elf(&sealed_replay, &second).unwrap();
    let original_elf = fs::read(&first).unwrap();
    let decoded_elf = fs::read(&second).unwrap();
    assert_eq!(
        original_elf, decoded_elf,
        "freshly verified same typed MIR must emit deterministic Linux executable"
    );
    let expected = rable_semantics::execute(&decoded, "main", &[], 100000);
    let model = rable_semantics::model_linux_elf(&decoded_elf, 100000).unwrap();
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, u64::MAX);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&second).status().unwrap().code().unwrap(),
    )
    .unwrap();

    let original_object = dir.path().join("first.o");
    let decoded_object = dir.path().join("second.o");
    rable_codegen::build_scalar_object(&sealed_original, "selected", &original_object).unwrap();
    rable_codegen::build_scalar_object(&sealed_replay, "selected", &decoded_object).unwrap();
    assert_eq!(
        fs::read(&original_object).unwrap(),
        fs::read(&decoded_object).unwrap(),
        "scalar wrapper object must also be deterministic"
    );
    let symbols = run(Command::new("nm")
        .args(["-g", "--defined-only"])
        .arg(&decoded_object));
    assert_eq!(symbols.lines().count(), 1);
    assert!(symbols.ends_with(" T rable_entry_scalar\n"));
    assert!(run(Command::new("nm").arg("-u").arg(&decoded_object)).is_empty());
    actual_scalar_host(&decoded, dir.path(), "second.o");
}

fn bool_false() -> Expr {
    Expr {
        ty: Ty::Bool,
        kind: ExprKind::Bool(false),
    }
}

#[test]
fn structurally_encoded_changed_contract_guard_and_typed_place_do_not_get_admission() {
    let p = artifact_program();
    let canonical = encode_program(&p).unwrap();
    assert!(rable_logic::verify(&p).verified.is_some());

    let mut changed_contract = p.clone();
    changed_contract
        .functions
        .iter_mut()
        .find(|f| f.name == "main")
        .unwrap()
        .ensures
        .push(bool_false());

    let mut changed_guard = p.clone();
    let shift = changed_guard
        .functions
        .iter_mut()
        .find(|f| f.name.ends_with("_apply"))
        .unwrap()
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.statements)
        .find_map(|s| match s {
            Statement::Check {
                kind: CheckKind::Shift,
                predicate,
                ..
            } => Some(predicate),
            _ => None,
        })
        .unwrap();
    *shift = bool_false();

    let mut changed_shape = p.clone();
    let path = changed_shape
        .functions
        .iter_mut()
        .find(|f| f.name.ends_with("_apply"))
        .unwrap()
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.statements)
        .find_map(|s| match s {
            Statement::Assign {
                place: Place::FieldIndex { path, .. },
                ..
            } => Some(path),
            _ => None,
        })
        .unwrap();
    path.push(9); // Nonempty representation-valid but invalid typed declaration path.

    for (name, changed) in [
        ("false postcondition", changed_contract),
        ("false shift guard", changed_guard),
        ("invalid record array path", changed_shape),
    ] {
        let bytes = encode_program(&changed).unwrap();
        assert_ne!(bytes, canonical, "{name} must change artifact identity");
        let decoded = decode_program(&bytes).unwrap();
        assert_eq!(
            decoded, changed,
            "codec accepts structurally exact typed trees, not proof authority"
        );
        let report = rable_logic::verify(&decoded);
        assert!(report.verified.is_none(), "{name}: {:?}", report.findings);
        // No VerifiedProgram means no native emission API is reachable.
    }
}
