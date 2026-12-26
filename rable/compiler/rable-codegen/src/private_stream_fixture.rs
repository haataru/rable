//! Private, model-only regression of the existing owned Copy aggregate
//! calling convention. This module is absent from production builds.
use super::*;
use rable_logic::{StreamScalar, VerifiedStreamTransition, verify_pure_stream_transition};
use rable_mir::{BasicBlock, Local, RawModuleUnit, pure_stream_transition};
use rable_semantics::{
    bounded_multi_line_reference::{LineKind, ReadOutcome, ReadTrace, Stop, WriteReply},
    model_closed_stream_fixture_elf,
};

const SOURCE: &str = r#"
struct State {
    count:u8, signed:i8, small:i16, medium:i32,
    wide:i64, mark:u16, top:u64, flag:bool
}
struct Report {lo:u64,hi:u64,used:u64}
struct Step {next:State,report:Report,status:u8,stop:bool}
#[verified] #[total]
fn stream_init()->State {
    return new State {
        count:0,signed:-128,small:-32768,medium:-2147483648,
        wide:-9223372036854775808,mark:65535,top:18446744073709551615,flag:true
    };
}
#[verified] #[total]
fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step
    requires{s.count<=10}
    requires{used<=16 && kind<=4}
{
    let mut count:u8=s.count;
    if count<10 {count=count+1;}
    let mut next=s;
    next.count=count;
    next.flag=!s.flag;
    return new Step {next,report:new Report{lo,hi,used},status:count,stop:false};
}
"#;

fn packed_word(value: StreamScalar) -> u64 {
    match value {
        StreamScalar::I8(v) => i64::from(v) as u64,
        StreamScalar::I16(v) => i64::from(v) as u64,
        StreamScalar::I32(v) => i64::from(v) as u64,
        StreamScalar::I64(v) => v as u64,
        StreamScalar::U8(v) => u64::from(v),
        StreamScalar::U16(v) => u64::from(v),
        StreamScalar::U32(v) => u64::from(v),
        StreamScalar::U64(v) => v,
        StreamScalar::Bool(v) => u64::from(v),
    }
}

fn state_words(fields: &[StreamScalar]) -> [u64; 8] {
    fields
        .iter()
        .copied()
        .map(packed_word)
        .collect::<Vec<_>>()
        .try_into()
        .unwrap()
}

fn integer(ty: Ty, value: u64) -> Expr {
    Expr {
        ty,
        kind: ExprKind::Int(i128::from(value)),
    }
}
fn local(ty: &Ty, id: usize) -> Expr {
    Expr {
        ty: ty.clone(),
        kind: ExprKind::Local(id),
    }
}
fn decl(name: String, ty: &Ty) -> Local {
    Local {
        name,
        ty: ty.clone(),
        mutable: false,
    }
}

// The only caller is the closed test below; no externally selected entry,
// raw pointer, graph, destination or uncontrolled data can be supplied.
fn fixture_object(
    proof: &VerifiedStreamTransition,
    inputs: &[[u64; 4]; 3],
) -> Result<Vec<u8>, String> {
    let abi = proof.private_abi()?;
    let entries = abi.entries();
    let expected_fields = [
        ("count", Ty::U8),
        ("signed", Ty::I8),
        ("small", Ty::I16),
        ("medium", Ty::I32),
        ("wide", Ty::I64),
        ("mark", Ty::U16),
        ("top", Ty::U64),
        ("flag", Ty::Bool),
    ];
    let state_ty = entries.state_ty;
    let step_ty = entries.transition_ty;
    if abi.state_words() != 8
        || abi.step_argument_words() != 13
        || abi.step_result_words() != 13
        || signature_words(entries.init)? != 1
        || signature_words(entries.step)? != 13
        || aggregate_result_words(&entries.init.ret)? != Some(8)
        || aggregate_result_words(&entries.step.ret)? != Some(13)
        || abi.state_fields().len() != 8
        || !abi
            .state_fields()
            .iter()
            .zip(expected_fields)
            .all(|((name, ty), (n, t))| name == n && *ty == t)
    {
        return Err("private stream fixture shape mismatch".into());
    }
    let source = abi.program();
    if source.functions.get(abi.init_index()) != Some(entries.init)
        || source.functions.get(abi.step_index()) != Some(entries.step)
        || abi.init_index() == abi.step_index()
        || source.functions.iter().any(|f| f.name == "main")
    {
        return Err("private stream fixture source identity mismatch".into());
    }
    // Existing ordinary emitter uses private rable_fn_{index} symbols.
    // Reorder only these two exact declarations to fixed indices, preserving
    // names, bodies and contracts; every ordinary call resolves by name.
    let mut functions = vec![entries.init.clone(), entries.step.clone()];
    functions.extend(
        source
            .functions
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != abi.init_index() && *i != abi.step_index())
            .map(|(_, f)| f.clone()),
    );
    if functions.len() != source.functions.len()
        || !source
            .functions
            .iter()
            .all(|original| functions.iter().find(|f| f.name == original.name) == Some(original))
    {
        return Err("private stream fixture altered an original function".into());
    }
    let mut locals = vec![decl("initial".into(), state_ty)];
    let mut statements = vec![Statement::Call {
        dest: 0,
        function: entries.init.name.clone(),
        args: vec![],
    }];
    for (i, &input) in inputs.iter().enumerate() {
        let state = if i == 0 {
            local(state_ty, 0)
        } else {
            Expr {
                ty: state_ty.clone(),
                kind: ExprKind::Field(Box::new(local(step_ty, i)), 0),
            }
        };
        let mut args = vec![state];
        args.extend(
            input
                .into_iter()
                .zip([Ty::U64, Ty::U64, Ty::U64, Ty::U8])
                .map(|(v, t)| integer(t, v)),
        );
        let dest = locals.len();
        locals.push(decl(format!("step{i}"), step_ty));
        statements.push(Statement::Call {
            dest,
            function: entries.step.name.clone(),
            args,
        });
    }
    functions.push(Function {
        name: "main".into(),
        locals,
        params: vec![],
        ret: Ty::U64,
        entry: 0,
        blocks: vec![BasicBlock {
            statements,
            terminator: Terminator::Return(integer(Ty::U64, 42)),
            invariants: vec![],
            decreases: None,
        }],
        requires: vec![],
        ensures: vec![],
        total: true,
        verified: true,
    });
    let augmented = Program { functions };
    // This verifies the actual added caller's preconditions and initialized
    // aggregate arguments. The scoped stream proof is also still required
    // for every original check and infeasible-block admission.
    let report = rable_logic::verify(&augmented);
    let sealed = report
        .verified
        .ok_or_else(|| format!("private stream fixture verification: {:?}", report.findings))?;
    if sealed.program() != &augmented {
        return Err("private stream fixture proof identity mismatch".into());
    }
    let p = sealed.program();
    object_for_graph(
        p,
        graph(p)?,
        NativeTarget::Linux,
        |name, id| sealed.check_proved(name, id) && (name == "main" || abi.check_proved(name, id)),
        |name, block| {
            sealed.block_unreachable(name, block)
                && (name == "main" || abi.block_unreachable(name, block))
        },
    )
}

#[test]
fn private_stream_aggregate_words_match_exact_independent_reference() {
    let plan = pure_stream_transition::lower_project(vec![RawModuleUnit {
        path: vec![],
        offset: 0,
        file: rable_syntax::parse_project_module(SOURCE).unwrap(),
    }])
    .unwrap();
    let proof = verify_pure_stream_transition(&plan).unwrap();
    // Independently interpret the sealed source on completed mathematical
    // observations. Empty LF, one byte, all sixteen bytes, then empty EOF.
    let reads = b"\nA\n0123456789ABCDEF\n"
        .iter()
        .copied()
        .map(ReadOutcome::Byte)
        .chain([ReadOutcome::Eof])
        .collect::<Vec<_>>();
    let writes = [WriteReply::Progress(1); 17];
    let expected = proof.interpret(&reads, &writes).unwrap();
    assert_eq!(expected.stop, Stop::EmptyEof);
    assert_eq!(expected.lines.len(), 4);
    assert!(expected.unused_reads.is_empty() && expected.unused_writes.is_empty());
    assert_eq!(expected.delivered, b"A0123456789ABCDEF");
    let empty = proof.interpret(&[ReadOutcome::Eof], &[]).unwrap();
    assert_eq!(empty.stop, Stop::EmptyEof);
    let initial = state_words(empty.state.fields());
    let mut inputs = Vec::new();
    let mut outputs = Vec::new();
    for line in &expected.lines[..3] {
        let ReadTrace::Completed(read) = line.read else {
            panic!("expected completed line")
        };
        assert_eq!(read.kind, LineKind::Lf);
        assert!(line.committed);
        let step = line.proposed.unwrap();
        inputs.push([
            read.lo,
            read.hi,
            u64::from(read.used),
            u64::from(read.kind.code()),
        ]);
        let mut words = state_words(step.next.fields()).to_vec();
        words.extend([
            step.lo,
            step.hi,
            step.used,
            u64::from(step.status),
            u64::from(step.stop),
        ]);
        outputs.push(<[u64; 13]>::try_from(words).unwrap());
    }
    let inputs: [[u64; 4]; 3] = inputs.try_into().unwrap();
    let object = fixture_object(&proof, &inputs).unwrap();
    buffer_link::validate_object(&object, &BTreeSet::new(), &["rable_main"].into()).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let image = dir.path().join("closed");
    link(&object, &image).unwrap();
    let bytes = fs::read(&image).unwrap();
    // Only the independent mathematical machine model observes this
    // private image. No host execution or artifact publication.
    let actual = model_closed_stream_fixture_elf(&bytes, 5_000_000).unwrap();
    assert_eq!(actual.elf.exit_arg, 42);
    assert_eq!(actual.initial, initial);
    let mut previous = initial;
    for ((step, want), input) in actual.steps.iter().zip(outputs).zip(inputs) {
        assert_eq!(step.state, previous);
        assert_eq!(step.input, input);
        assert_eq!(step.result, want);
        previous.copy_from_slice(&want[..8]);
    }
    assert_eq!(previous, state_words(expected.state.fields()));
}
