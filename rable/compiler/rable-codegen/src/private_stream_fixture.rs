//! Private, model-only regression of the existing owned Copy aggregate
//! calling convention. This module is absent from production builds.
use super::*;
use cranelift_codegen::{CompiledCode, FinalizedRelocTarget, binemit::Reloc};
use cranelift_object::object::{
    Object, ObjectSection, ObjectSymbol, SymbolKind, read::elf::ElfFile64,
};
use rable_logic::{StreamScalar, VerifiedStreamTransition, verify_pure_stream_transition};
use rable_mir::{BasicBlock, Local, RawModuleUnit, pure_stream_transition};
use rable_semantics::ClosedStreamFixtureFrame;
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

/// Captured only in the same private compiler invocation which emits the
/// ordinary fixture. The descriptor comes from exact CLIF identity and
/// finalized caller metadata; no guessed slot index or host address.
struct CapturedFrame {
    frame: ClosedStreamFixtureFrame,
    caller: Vec<u8>,
}

fn external_id(f: &ir::Function, name: &ir::ExternalName) -> Result<u32, String> {
    let ir::ExternalName::User(id) = name else {
        return Err("fixture call does not name a compiler-owned local function".into());
    };
    let user = f
        .params
        .user_named_funcs()
        .get(*id)
        .ok_or("missing fixture external name")?;
    if user.namespace != 0 {
        return Err("unexpected fixture external name namespace".into());
    }
    Ok(user.index)
}

fn capture_frame(before: &ir::Function, code: &CompiledCode) -> Result<CapturedFrame, String> {
    if !code.dynamic_stackslot_offsets.is_empty()
        || code.sized_stackslot_offsets.len() != before.sized_stack_slots.len()
    {
        return Err("unexpected dynamic or missing fixture frame slots".into());
    }
    // Validate every explicit slot interval, including ordinary locals.
    // The four call result slots must not overlap any other source slot.
    let mut intervals = Vec::new();
    for (slot, data) in before.sized_stack_slots.iter() {
        let start = *code
            .sized_stackslot_offsets
            .get(slot)
            .ok_or("missing compiled fixture slot")?;
        let end = start
            .checked_add(data.size)
            .filter(|n| *n <= code.frame_size)
            .ok_or("fixture slot outside compiled frame")?;
        if data.kind != ir::StackSlotKind::ExplicitSlot
            || data.size == 0
            || !start.is_multiple_of(8)
            || data.align_shift < 3
        {
            return Err("invalid compiled fixture explicit slot".into());
        }
        intervals.push((start, end));
    }
    intervals.sort_unstable();
    if intervals.windows(2).any(|p| p[0].1 > p[1].0) {
        return Err("overlapping fixture slots".into());
    }
    let mut scratch_slots = BTreeSet::new();
    let mut scratch_offsets = Vec::new();
    let mut scratch_sizes = Vec::new();
    for block in before.layout.blocks() {
        for inst in before.layout.block_insts(block) {
            let ir::InstructionData::Call {
                func_ref,
                opcode: ir::Opcode::Call,
                ..
            } = before.dfg.insts[inst]
            else {
                continue;
            };
            let index = scratch_offsets.len();
            let wanted = match index {
                0 => 0,
                1..=3 => 1,
                _ => return Err("unexpected additional fixture call".into()),
            };
            let args = before.dfg.inst_args(inst);
            if external_id(before, &before.dfg.ext_funcs[func_ref].name)? != wanted
                || args.len() != if index == 0 { 1 } else { 13 }
            {
                return Err("fixture CLIF call identity or arity mismatch".into());
            }
            let ir::ValueDef::Result(def, _) = before.dfg.value_def(args[0]) else {
                return Err(
                    "fixture result pointer is not a compiler-produced slot address".into(),
                );
            };
            let ir::InstructionData::StackLoad {
                opcode: ir::Opcode::StackAddr,
                stack_slot,
                offset,
            } = before.dfg.insts[def]
            else {
                return Err("fixture result pointer is not a direct stack_addr".into());
            };
            if i32::from(offset) != 0 || !scratch_slots.insert(stack_slot) {
                return Err(
                    "fixture result pointer has an offset or aliased scratch identity".into(),
                );
            }
            let slot = before
                .sized_stack_slots
                .get(stack_slot)
                .ok_or("missing fixture scratch declaration")?;
            if slot.size != if index == 0 { 64 } else { 104 } {
                return Err("fixture scratch size mismatch".into());
            }
            scratch_offsets.push(
                *code
                    .sized_stackslot_offsets
                    .get(stack_slot)
                    .ok_or("missing fixture scratch metadata")?,
            );
            scratch_sizes.push(slot.size);
        }
    }

    // Finalized x86 relocations independently identify the four direct
    // calls. A PC-relative four-byte displacement begins one byte after
    // the actual CALL opcode. No other relocation may alter caller bytes.
    let mut relocs = code.buffer.relocs().iter().collect::<Vec<_>>();
    relocs.sort_unstable_by_key(|r| r.offset);
    if relocs.len() != 4 || scratch_offsets.len() != 4 {
        return Err("fixture must have exactly four compiler-owned calls".into());
    }
    let caller = code.code_buffer();
    let mut call_sites = Vec::new();
    for (i, reloc) in relocs.into_iter().enumerate() {
        let FinalizedRelocTarget::ExternalName(name) = &reloc.target else {
            return Err("unexpected fixture relocation target".into());
        };
        let site = reloc
            .offset
            .checked_sub(1)
            .ok_or("fixture call relocation lacks opcode")?;
        let at = usize::try_from(site).map_err(|_| "fixture call offset overflow")?;
        if reloc.kind != Reloc::X86CallPCRel4
            || reloc.addend != -4
            || external_id(before, name)? != if i == 0 { 0 } else { 1 }
            || caller
                .get(at..at + 5)
                .is_none_or(|b| b != [0xe8, 0, 0, 0, 0])
            || call_sites.last().is_some_and(|last| site < last + 5)
        {
            return Err("fixture finalized call relocation mismatch".into());
        }
        call_sites.push(site);
    }
    Ok(CapturedFrame {
        frame: ClosedStreamFixtureFrame {
            frame_size: code.frame_size,
            scratch_offsets: scratch_offsets
                .try_into()
                .map_err(|_| "missing scratch offsets")?,
            scratch_sizes: scratch_sizes
                .try_into()
                .map_err(|_| "missing scratch sizes")?,
            call_sites: call_sites.try_into().map_err(|_| "missing call sites")?,
        },
        caller: caller.to_vec(),
    })
}

impl CapturedFrame {
    /// Bind the captured exact caller to the object and subsequently its
    /// linked image. Only the four compiler-identified CALL displacement
    /// immediates may change at link time. The independent model additionally
    /// checks actual resolved local targets, prologue and slot addresses.
    fn bind_caller(&self, image: &[u8], linked: bool) -> Result<(), String> {
        let file = ElfFile64::<cranelift_object::object::Endianness>::parse(image)
            .map_err(|e| e.to_string())?;
        let mut symbols = file.symbols().filter(|s| s.name() == Ok("rable_main"));
        let main = symbols
            .next()
            .ok_or("missing exact fixture caller symbol")?;
        if symbols.next().is_some()
            || !main.is_definition()
            || !main.is_global()
            || main.kind() != SymbolKind::Text
        {
            return Err("fixture caller symbol identity mismatch".into());
        }
        let section = file
            .section_by_index(
                main.section_index()
                    .ok_or("missing fixture caller section")?,
            )
            .map_err(|e| e.to_string())?;
        let actual = section
            .data_range(main.address(), main.size())
            .map_err(|e| e.to_string())?
            .ok_or("fixture caller outside its section")?;
        if actual.len() != self.caller.len() {
            return Err("fixture caller size differs from captured code".into());
        }
        let mut expected = self.caller.clone();
        if linked {
            for site in self.frame.call_sites {
                let start = usize::try_from(site)
                    .map_err(|_| "fixture call offset overflow")?
                    .checked_add(1)
                    .ok_or("fixture call offset overflow")?;
                let end = start.checked_add(4).ok_or("fixture call length overflow")?;
                expected
                    .get_mut(start..end)
                    .ok_or("fixture call outside captured code")?
                    .copy_from_slice(
                        actual
                            .get(start..end)
                            .ok_or("fixture call outside linked code")?,
                    );
            }
        }
        if actual != expected {
            return Err("fixture caller bytes differ from captured compiler output".into());
        }
        Ok(())
    }
}

// The only caller is the closed test below; no externally selected entry,
// raw pointer, graph, destination or uncontrolled data can be supplied.
fn fixture_object(
    proof: &VerifiedStreamTransition,
    inputs: &[[u64; 4]; 3],
) -> Result<(Vec<u8>, CapturedFrame), String> {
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
    let proved = |name: &str, id| {
        sealed.check_proved(name, id) && (name == "main" || abi.check_proved(name, id))
    };
    let unreachable = |name: &str, block| {
        sealed.block_unreachable(name, block)
            && (name == "main" || abi.block_unreachable(name, block))
    };
    let mut captured = None;
    let mut observer = |f: &Function, before: &ir::Function, code: &CompiledCode| {
        if f.name == "main" {
            if captured.is_some() {
                return Err("fixture caller compiled twice".into());
            }
            captured = Some(capture_frame(before, code)?);
        }
        Ok(())
    };
    let object = object_for_graph_impl(
        p,
        graph(p)?,
        NativeTarget::Linux,
        proved,
        unreachable,
        Some(&mut observer),
        None,
    )?;
    let capture = captured.ok_or("fixture caller metadata missing")?;
    // The observed emitter must produce exactly the ordinary emitter's
    // object, not a separately compiled replacement for the fixture.
    if object != object_for_graph(p, graph(p)?, NativeTarget::Linux, proved, unreachable)? {
        return Err("observed fixture differs from ordinary emitted object".into());
    }
    capture.bind_caller(&object, false)?;
    Ok((object, capture))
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
    let (object, capture) = fixture_object(&proof, &inputs).unwrap();
    buffer_link::validate_object(&object, &BTreeSet::new(), &["rable_main"].into()).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let image = dir.path().join("closed");
    link(&object, &image).unwrap();
    let bytes = fs::read(&image).unwrap();
    // Only the independent mathematical machine model observes this
    // private image. No host execution or artifact publication.
    capture.bind_caller(&bytes, true).unwrap();
    let actual = model_closed_stream_fixture_elf(&bytes, 5_000_000, capture.frame).unwrap();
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

    // An aligned location elsewhere in the modeled caller frame is not
    // interchangeable with the exact compiler-declared result slot.
    let mut wrong_slot = capture.frame;
    wrong_slot.scratch_offsets[0] -= 8;
    assert!(model_closed_stream_fixture_elf(&bytes, 5_000_000, wrong_slot).is_err());
    let mut wrong_site = capture.frame;
    wrong_site.call_sites[1] += 1;
    assert!(model_closed_stream_fixture_elf(&bytes, 5_000_000, wrong_site).is_err());
    let mut wrong_capture = capture;
    wrong_capture.caller[0] ^= 1;
    assert!(wrong_capture.bind_caller(&object, false).is_err());
    assert!(wrong_capture.bind_caller(&bytes, true).is_err());
}
