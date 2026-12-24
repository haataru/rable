#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_logic::portable::{PortableProof, QueryEvidence, check_portable, generate_portable};
use rable_mir::{Expr, ExprKind, Program, Ty, decode_program, encode_program};
use std::{fs, path::Path, process::Command};

fn parsed(source: &str) -> Program {
    rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap()
}
fn linear_program() -> Program {
    parsed(
        "
      struct Inner{x:i64,marker:u64}
      struct State{inner:Inner,frame:u64}
      #[total] fn advance(s:State,delta:i64)->State
        requires{s.inner.x>=-1000 && s.inner.x<=1000 && delta>=0 && delta<=5}
        ensures{result.inner.x==old(s).inner.x+delta}
        ensures{result.inner.marker==old(s).inner.marker && result.frame==old(s).frame}
      {
        let mut next:State=s;
        next.inner.x=next.inner.x+delta;
        return next;
      }
      fn main()->u64 ensures{result==18446744073709551615} {
        let input:State=new State{inner:new Inner{x:40,marker:18446744073709551615},frame:7};
        let updated:State=advance(input,2);
        if updated.inner.x==42 && updated.frame==7 {return updated.inner.marker;}
        return 0;
      }
      #[verified] #[total] fn selected(x:i16)->i16 {
        if x>=0 && x<127 {return x+1;}
        return x;
      }
    ",
    )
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

fn compare_linux(p: &Program, path: &Path, want: u64) {
    let expected = rable_semantics::execute(p, "main", &[], 100000);
    let observed = rable_semantics::model_linux_elf(&fs::read(path).unwrap(), 100000).unwrap();
    rable_semantics::compare_model_return(&expected, &observed).unwrap();
    assert_eq!(observed.exit_arg, want);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(path).status().unwrap().code().unwrap(),
    )
    .unwrap();
}

fn scalar_host(p: &Program, dir: &Path, object: &str) {
    let struc = [
        (0, 0, 1),
        (126, 0, 127),
        (127, 0, 127),
        ((-1i64) as u64, 0, u64::MAX),
        ((-32768i64) as u64, 0, (-32768i64) as u64),
        (32767, 0, 32767),
        (32768, 1, 0),
        (65536, 1, 0),
    ];
    let mut source = String::from(
        "
#include <stdint.h>
typedef struct {uint64_t status;uint64_t value;} Result;
_Static_assert(sizeof(Result)==16,\"unexpected transport size\");
extern Result rable_entry_scalar(uint64_t);
int main(void) {
",
    );
    for (i, (word, status, value)) in struc.into_iter().enumerate() {
        let observation =
            rable_semantics::execute_scalar_entry(p, "selected", &[word], 100000).unwrap();
        assert_eq!((observation.status, observation.value), (status, value));
        source.push_str(&format!("  {{ Result r=rable_entry_scalar(UINT64_C({word})); if(r.status!=UINT64_C({status}) || r.value!=UINT64_C({value})) return {}; }}\n",i+1));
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
        object,
        "-o",
        "host",
    ]));
    run(&mut Command::new(dir.join("host")));
}

#[test]
fn portable_linear_replay_admits_exact_mir_and_same_native_and_scalar_objects() {
    let p = linear_program();
    let ordinary = rable_logic::verify(&p);
    let sealed = ordinary
        .verified
        .unwrap_or_else(|| panic!("{:?}", ordinary.findings));
    let proof = generate_portable(&p)
        .expect("portable linear evidence for calls, branches and nested field updates");
    assert_eq!(proof.program, encode_program(&p).unwrap());
    assert!(
        proof
            .queries
            .iter()
            .any(|q| matches!(q.evidence, QueryEvidence::Unsat(_)))
    );
    assert!(
        proof
            .queries
            .iter()
            .any(|q| matches!(&q.evidence,QueryEvidence::Sat(args) if !args.is_empty()))
    );
    let decoded = decode_program(&proof.program).unwrap();
    assert_eq!(decoded, p);
    // The independently replayed token is issued only after reconstructing
    // every query from this exact typed program and checking its evidence.
    let replayed = check_portable(&decoded, &proof).unwrap();
    assert_eq!(replayed.program(), &p);

    let dir = tempfile::tempdir().unwrap();
    let ordinary_elf = dir.path().join("ordinary");
    let portable_elf = dir.path().join("portable");
    rable_codegen::emit_elf(&sealed, &ordinary_elf).unwrap();
    rable_codegen::emit_elf(&replayed, &portable_elf).unwrap();
    assert_eq!(
        fs::read(&ordinary_elf).unwrap(),
        fs::read(&portable_elf).unwrap()
    );
    compare_linux(&decoded, &portable_elf, u64::MAX);

    let ordinary_object = dir.path().join("ordinary.o");
    let portable_object = dir.path().join("portable.o");
    rable_codegen::build_scalar_object(&sealed, "selected", &ordinary_object).unwrap();
    rable_codegen::build_scalar_object(&replayed, "selected", &portable_object).unwrap();
    assert_eq!(
        fs::read(&ordinary_object).unwrap(),
        fs::read(&portable_object).unwrap()
    );
    let symbols = run(Command::new("nm")
        .args(["-g", "--defined-only"])
        .arg(&portable_object));
    assert_eq!(symbols.lines().count(), 1);
    assert!(symbols.ends_with(" T rable_entry_scalar\n"));
    assert!(run(Command::new("nm").arg("-u").arg(&portable_object)).is_empty());
    scalar_host(&decoded, dir.path(), "portable.o");
}

fn deny(p: &Program, proof: &PortableProof, name: &str) {
    assert!(
        check_portable(p, proof).is_err(),
        "replay admitted tampering: {name}"
    );
}

#[test]
fn changed_program_query_sequence_and_independent_evidence_never_get_a_token() {
    let p = linear_program();
    let proof = generate_portable(&p).expect("ordinary linear fixture");
    assert!(check_portable(&p, &proof).is_ok());

    // A changed but still true ordinary contract changes exact canonical MIR.
    // Replacing artifact identity alone cannot turn the old proof into
    // evidence for a new ordered traversal either.
    let mut changed = p.clone();
    let advance = changed
        .functions
        .iter_mut()
        .find(|f| f.name == "advance")
        .unwrap();
    let delta = advance.params[1];
    // Tighten the explicit linear precondition while preserving ordinary
    // correctness of every call. This changes a regenerated SAT query,
    // not merely a tautology the verifier might discard.
    advance.requires.push(Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(
            rable_mir::BinOp::Le,
            Box::new(Expr {
                ty: Ty::I64,
                kind: ExprKind::Local(delta),
            }),
            Box::new(Expr {
                ty: Ty::I64,
                kind: ExprKind::Int(4),
            }),
        ),
    });
    assert!(rable_logic::verify(&changed).verified.is_some());
    deny(&changed, &proof, "changed source-derived program");
    let mut counterfeit = proof.clone();
    counterfeit.program = encode_program(&changed).unwrap();
    deny(&p, &counterfeit, "changed canonical bytes");
    deny(
        &changed,
        &counterfeit,
        "changed canonical bytes and source together, stale query sequence",
    );

    let mut bad = proof.clone();
    bad.queries.swap(0, 1);
    deny(&p, &bad, "query order");
    let mut bad = proof.clone();
    bad.queries.pop().unwrap();
    deny(&p, &bad, "missing query");
    let mut bad = proof.clone();
    bad.queries.push(bad.queries.last().unwrap().clone());
    deny(&p, &bad, "extra query");
    let mut bad = proof.clone();
    bad.queries[0].query.push('\n');
    deny(&p, &bad, "changed exact SMT-LIB query text");

    let mut bad = proof.clone();
    let weight = bad
        .queries
        .iter_mut()
        .find_map(|q| match &mut q.evidence {
            QueryEvidence::Unsat(certificate) => certificate
                .branches
                .iter_mut()
                .find_map(|b| b.multipliers.first_mut()),
            _ => None,
        })
        .expect("at least one nontrivial contradiction certificate");
    weight.1 = 0;
    deny(&p, &bad, "zero UNSAT multiplier");

    let mut bad = proof.clone();
    let assignment = bad
        .queries
        .iter_mut()
        .find_map(|q| match &mut q.evidence {
            QueryEvidence::Sat(args) => args
                .iter_mut()
                .find(|(_, value)| value != "true" && value != "false"),
            _ => None,
        })
        .expect("at least one typed integer SAT assignment");
    assignment.1 = i128::MAX.to_string();
    deny(
        &p,
        &bad,
        "changed typed SAT assignment outside admitted bounds",
    );

    let mut bad = proof.clone();
    let assignment = bad
        .queries
        .iter_mut()
        .find_map(|q| match &mut q.evidence {
            QueryEvidence::Sat(args) if !args.is_empty() => Some(args),
            _ => None,
        })
        .unwrap();
    assignment.pop();
    deny(&p, &bad, "missing typed SAT assignment");
    // All rejected cases produce no VerifiedProgram and do not call the
    // native emitter.
}

#[test]
fn nonlinear_and_bitwise_programs_remain_ordinary_only_without_portable_fallback() {
    let sources = [
        (
            "#[total] fn square(x:i16)->i16 requires{x>=0 && x<=10} ensures{result==old(x)*old(x)} {return x*x;} fn main()->i16 ensures{result==81}{return square(9);}",
            81,
        ),
        (
            "#[total] fn set(x:u8)->u8 ensures{result==(x|1)} {return x|1;} fn main()->u8 ensures{result==9}{return set(8);}",
            9,
        ),
    ];
    for (source, want) in sources {
        let p = parsed(source);
        let ordinary = rable_logic::verify(&p);
        let verified = ordinary
            .verified
            .unwrap_or_else(|| panic!("{:?}", ordinary.findings));
        assert!(
            generate_portable(&p).is_err(),
            "unsupported fragment must not acquire portable proof"
        );
        let empty = PortableProof {
            program: encode_program(&p).unwrap(),
            queries: vec![],
        };
        deny(
            &p,
            &empty,
            "unsupported fragment cannot use empty proof fallback",
        );
        let dir = tempfile::tempdir().unwrap();
        let actual = dir.path().join("ordinary");
        rable_codegen::emit_elf(&verified, &actual).unwrap();
        compare_linux(&p, &actual, want);
    }
}
