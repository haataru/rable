//! Dedicated native path for the exact proof-admitted typed pure byte call.
//! Only compiler-produced helper/runtime objects enter this fixed linkage.
//! A candidate remains private until every decoded and controlled native
//! observation agrees with the exact source proof.
use super::{buffer_link, freestanding, io_link, *};
use cranelift_codegen::ir::{InstBuilder, TrapCode, Value, condcodes::IntCC, types::I64};
use cranelift_frontend::Variable;
use cranelift_module::FuncId;
use cranelift_object::object::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationTarget, SectionKind,
    SymbolKind, read::elf::ElfFile64,
};
use rable_logic::{
    ProofNormalObservation, ProofReadOutcome, ProofValue, ProofWriteObservation, VerifiedPureByteIo,
};
use rable_mir::byte_buffer::{Exit, LocalType, Operand};
use rable_mir::pure_byte_io::{Op, PureByteIo};
use rable_semantics::{ElfStdioObservation, Stdin, Stdout, model_linux_pure_byte_stdio_elf};
use std::io::Read;
use std::process::Stdio;
use std::time::{Duration, Instant};

const HELPER: &str = "rable_entry_scalar";
const TRAP: TrapCode = TrapCode::unwrap_user(1);
const NATIVE_TIMEOUT: Duration = Duration::from_secs(5);
const MODEL_FUEL: u64 = 5_000_000;
const MAX_ELF_BYTES: usize = 16 * 1024 * 1024;
const CALLER_FRAME_LIMIT: u32 = 64 * 1024;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PureByteIoArtifactReport {
    pub modeled_cases: usize,
    pub native_cases: usize,
    pub modeled_helper_calls: usize,
    pub distinct_observations: usize,
}

fn successors(exit: &Exit) -> Result<[Option<usize>; 2], String> {
    Ok(match *exit {
        Exit::Goto(next) => [Some(next), None],
        Exit::Branch {
            then_block,
            else_block,
            ..
        } => [Some(then_block), Some(else_block)],
        Exit::Return(Some(_)) => [None, None],
        _ => return Err("unsupported pure byte stdio exit".into()),
    })
}

fn order(plan: &PureByteIo) -> Result<Vec<usize>, String> {
    let count = plan.blocks().len();
    let mut incoming = vec![0usize; count];
    for block in plan.blocks() {
        for next in successors(&block.exit)?.into_iter().flatten() {
            *incoming
                .get_mut(next)
                .ok_or("invalid pure byte CFG successor")? += 1;
        }
    }
    let mut pending: VecDeque<_> = incoming
        .iter()
        .enumerate()
        .filter_map(|(id, &n)| (n == 0).then_some(id))
        .collect();
    let mut reachable = BTreeSet::from([plan.entry()]);
    let mut ordered = Vec::new();
    let mut visited = 0;
    while let Some(id) = pending.pop_front() {
        visited += 1;
        let live = reachable.contains(&id);
        if live {
            ordered.push(id);
        }
        for next in successors(&plan.blocks()[id].exit)?.into_iter().flatten() {
            if live {
                reachable.insert(next);
            }
            incoming[next] -= 1;
            if incoming[next] == 0 {
                pending.push_back(next);
            }
        }
    }
    if visited != count || ordered.first() != Some(&plan.entry()) {
        return Err("invalid or cyclic pure byte stdio graph".into());
    }
    Ok(ordered)
}

fn value(b: &mut FunctionBuilder<'_>, v: Operand) -> Value {
    match v {
        Operand::Local(id) => b.use_var(Variable::from_u32(id as u32)),
        Operand::U8(v) => b.ins().iconst(I64, i64::from(v)),
        Operand::U64(v) => b.ins().iconst(I64, v as i64),
        Operand::Bool(v) => b.ins().iconst(I64, i64::from(v)),
    }
}

fn put(b: &mut FunctionBuilder<'_>, dest: usize, v: Value) {
    b.def_var(Variable::from_u32(dest as u32), v);
}

fn import(
    module: &mut ObjectModule,
    name: &str,
    params: usize,
    returns: usize,
) -> Result<FuncId, String> {
    let mut sig = ir::Signature::new(isa::CallConv::SystemV);
    sig.params = vec![ir::AbiParam::new(I64); params];
    sig.returns = vec![ir::AbiParam::new(I64); returns];
    module
        .declare_function(name, Linkage::Import, &sig)
        .map_err(|e| e.to_string())
}

fn require_byte(b: &mut FunctionBuilder<'_>, word: Value) {
    let canonical = b.ins().icmp_imm(IntCC::UnsignedLessThanOrEqual, word, 255);
    b.ins().trapz(canonical, TRAP);
}

fn caller_object(plan: &PureByteIo) -> Result<Vec<u8>, String> {
    if plan
        .locals()
        .iter()
        .any(|t| !matches!(t, LocalType::U8 | LocalType::U64 | LocalType::Bool))
    {
        return Err("unsupported pure byte stdio local".into());
    }
    let order = order(plan)?;
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "rable-pure-byte-stdio", default_libcall_names())
            .map_err(|e| e.to_string())?,
    );
    let read = import(&mut module, io_link::IO_FUNCTIONS[0].0, 0, 1)?;
    let write = import(&mut module, io_link::IO_FUNCTIONS[1].0, 1, 1)?;
    let helper = import(&mut module, HELPER, 1, 2)?;

    let mut ctx = module.make_context();
    ctx.func.signature = ir::Signature::new(isa::CallConv::SystemV);
    ctx.func.signature.returns.push(ir::AbiParam::new(I64));
    let entry = module
        .declare_function("rable_main", Linkage::Export, &ctx.func.signature)
        .map_err(|e| e.to_string())?;
    let read = module.declare_func_in_func(read, &mut ctx.func);
    let write = module.declare_func_in_func(write, &mut ctx.func);
    let helper = module.declare_func_in_func(helper, &mut ctx.func);
    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
    let blocks: BTreeMap<_, _> = order.iter().map(|&id| (id, b.create_block())).collect();
    for id in 0..plan.locals().len() {
        b.declare_var(Variable::from_u32(id as u32), I64);
    }
    for id in order {
        b.switch_to_block(blocks[&id]);
        for op in &plan.blocks()[id].ops {
            match *op {
                Op::Assign {
                    dest,
                    value: operand,
                } => {
                    let v = value(&mut b, operand);
                    put(&mut b, dest, v);
                }
                Op::Eq { dest, left, right } => {
                    let left = value(&mut b, left);
                    let right = value(&mut b, right);
                    let equal = b.ins().icmp(IntCC::Equal, left, right);
                    let word = b.ins().uextend(I64, equal);
                    put(&mut b, dest, word);
                }
                Op::Read { byte, status } => {
                    let inst = b.ins().call(read, &[]);
                    let word = b.inst_results(inst)[0];
                    let valid = b.ins().icmp_imm(IntCC::UnsignedLessThanOrEqual, word, 257);
                    b.ins().trapz(valid, TRAP);
                    let data = b.ins().icmp_imm(IntCC::UnsignedLessThanOrEqual, word, 255);
                    let zero = b.ins().iconst(I64, 0);
                    let initialized = b.ins().select(data, word, zero);
                    let nondata = b.ins().iadd_imm(word, -255);
                    let code = b.ins().select(data, zero, nondata);
                    put(&mut b, byte, initialized);
                    put(&mut b, status, code);
                }
                Op::Call {
                    dest,
                    input,
                    helper: selected,
                } => {
                    if selected != plan.helper_index() {
                        return Err("pure byte call identity mismatch".into());
                    }
                    let word = value(&mut b, Operand::Local(input));
                    require_byte(&mut b, word);
                    // Real runtime call to the compiler-produced scalar
                    // entry. Both full result words are checked, never a
                    // truncation or a fabricated successful return.
                    let inst = b.ins().call(helper, &[word]);
                    let results = b.inst_results(inst);
                    let [status, mapped] = results else {
                        return Err("wrong scalar helper ABI".into());
                    };
                    let (status, mapped) = (*status, *mapped);
                    let ok = b.ins().icmp_imm(IntCC::Equal, status, 0);
                    b.ins().trapz(ok, TRAP);
                    require_byte(&mut b, mapped);
                    put(&mut b, dest, mapped);
                }
                Op::Write { byte, success } => {
                    let word = value(&mut b, Operand::Local(byte));
                    require_byte(&mut b, word);
                    let inst = b.ins().call(write, &[word]);
                    let status = b.inst_results(inst)[0];
                    let ok = b.ins().icmp_imm(IntCC::Equal, status, 0);
                    let failed = b.ins().icmp_imm(IntCC::Equal, status, -1);
                    let known = b.ins().bor(ok, failed);
                    b.ins().trapz(known, TRAP);
                    let word = b.ins().uextend(I64, ok);
                    put(&mut b, success, word);
                }
            }
        }
        match plan.blocks()[id].exit {
            Exit::Goto(next) => {
                b.ins().jump(blocks[&next], &[]);
            }
            Exit::Branch {
                condition,
                then_block,
                else_block,
            } => {
                let condition = value(&mut b, condition);
                b.ins().brif(
                    condition,
                    blocks[&then_block],
                    &[],
                    blocks[&else_block],
                    &[],
                );
            }
            Exit::Return(Some(operand)) => {
                let result = value(&mut b, operand);
                let valid = b.ins().icmp_imm(IntCC::UnsignedLessThanOrEqual, result, 3);
                b.ins().trapz(valid, TRAP);
                b.ins().return_(&[result]);
            }
            _ => return Err("unsupported pure byte stdio exit".into()),
        }
    }
    b.seal_all_blocks();
    b.finalize();
    ctx.verify(module.isa()).map_err(|e| e.to_string())?;
    module
        .define_function(entry, &mut ctx)
        .map_err(|e| e.to_string())?;
    if ctx
        .compiled_code()
        .ok_or("missing pure byte stdio code")?
        .frame_size
        > CALLER_FRAME_LIMIT
    {
        return Err("pure byte stdio caller frame exceeds budget".into());
    }
    let bytes = module.finish().emit().map_err(|e| e.to_string())?;
    buffer_link::validate_object(
        &bytes,
        &[
            io_link::IO_FUNCTIONS[0].0,
            io_link::IO_FUNCTIONS[1].0,
            HELPER,
        ]
        .into(),
        &["rable_main"].into(),
    )?;
    let file = ElfFile64::<cranelift_object::object::Endianness>::parse(&*bytes)
        .map_err(|e| e.to_string())?;
    let helper_relocations = file
        .sections()
        .flat_map(|section| section.relocations())
        .filter(|(_, relocation)| {
            if let RelocationTarget::Symbol(id) = relocation.target() {
                file.symbol_by_index(id)
                    .is_ok_and(|symbol| symbol.name() == Ok(HELPER))
            } else {
                false
            }
        })
        .count();
    if helper_relocations != 1 {
        return Err("pure byte caller must contain exactly one fixed helper relocation".into());
    }
    Ok(bytes)
}

fn helper_object(proof: &VerifiedPureByteIo) -> Result<Vec<u8>, String> {
    let ordinary = proof.ordinary_proof();
    let graph = ordinary.program();
    if graph != proof.plan().ordinary() {
        return Err("pure byte helper proof is not bound to the exact source graph".into());
    }
    let selected = rable_mir::freestanding_scalar_entry(graph, proof.helper_name())?;
    if graph.functions.get(proof.plan().helper_index()) != Some(selected)
        || selected.params.len() != 1
        || selected.ret != Ty::U8
        || selected.locals[selected.params[0]].ty != Ty::U8
    {
        return Err("pure byte helper identity or ABI mismatch".into());
    }
    let bytes = object_for_graph(
        graph,
        graph_for_entry(graph, selected, true)?,
        NativeTarget::ScalarFreestanding,
        |name, id| ordinary.check_proved(name, id),
        |name, id| ordinary.block_unreachable(name, id),
    )?;
    freestanding::validate_scalar(&bytes)?;
    Ok(bytes)
}

fn helper_entry(bytes: &[u8]) -> Result<u64, String> {
    let file = ElfFile64::<cranelift_object::object::Endianness>::parse(bytes)
        .map_err(|e| e.to_string())?;
    if file.kind() != ObjectKind::Executable
        || file.architecture() != Architecture::X86_64
        || !file.is_64()
        || !file.is_little_endian()
        || file.dynamic_symbols().next().is_some()
    {
        return Err("pure byte stdio requires a static x86-64 ELF64 executable".into());
    }
    let mut symbols = file.symbols().filter(|symbol| symbol.name() == Ok(HELPER));
    let selected = symbols.next().ok_or("missing linked scalar helper")?;
    if symbols.next().is_some()
        || !selected.is_global()
        || !selected.is_definition()
        || selected.kind() != SymbolKind::Text
        || selected.address() == 0
        || selected.size() == 0
        || !selected
            .section_index()
            .and_then(|i| file.section_by_index(i).ok())
            .is_some_and(|s| s.kind() == SectionKind::Text)
    {
        return Err("invalid or ambiguous linked scalar helper".into());
    }
    Ok(selected.address())
}

fn proof_observation(model: &ElfStdioObservation) -> Result<ProofNormalObservation, String> {
    let read = model.stdin.map(|outcome| match outcome {
        Stdin::Byte(n) => ProofReadOutcome::Byte(n),
        Stdin::Eof => ProofReadOutcome::Eof,
        Stdin::Error => ProofReadOutcome::Error,
    });
    let write = model.stdout.map(|outcome| ProofWriteObservation {
        byte: outcome.byte,
        success: outcome.outcome == Stdout::Success,
    });
    Ok(ProofNormalObservation {
        read,
        write,
        return_value: ProofValue::U8(
            u8::try_from(model.elf.exit_arg).map_err(|_| "noncanonical native return")?,
        ),
    })
}

#[derive(Clone, Copy)]
struct Case {
    input: Stdin,
    output: Stdout,
    exit: u8,
    delivered: Option<u8>,
}

fn validate_model(
    proof: &VerifiedPureByteIo,
    bytes: &[u8],
) -> Result<(Vec<Case>, PureByteIoArtifactReport), String> {
    let entry = helper_entry(bytes)?;
    let expected: BTreeSet<_> = proof.observations().iter().copied().collect();
    let inputs = (u8::MIN..=u8::MAX)
        .map(Stdin::Byte)
        .chain([Stdin::Eof, Stdin::Error]);
    let mut seen = BTreeSet::new();
    let mut cases = Vec::new();
    let mut calls = 0;
    for input in inputs {
        for output in [Stdout::Success, Stdout::Error] {
            let model = model_linux_pure_byte_stdio_elf(bytes, MODEL_FUEL, input, output)
                .map_err(|e| format!("decoded pure byte stdio {input:?}/{output:?}: {e}"))?;
            let actual = proof_observation(&model.stdio)?;
            if !expected.contains(&actual) {
                return Err(format!(
                    "decoded pure byte stdio {input:?}/{output:?}: observation outside proof: {actual:?}"
                ));
            }
            if model.helper_entry != entry
                || model.stdio.stdin != Some(input)
                || model.stdio.stdout.is_some_and(|w| w.outcome != output)
                || model.helper_calls != u8::from(matches!(input, Stdin::Byte(_)))
            {
                return Err("decoded pure byte stdio changed the supplied response/call".into());
            }
            seen.insert(actual);
            calls += usize::from(model.helper_calls);
            cases.push(Case {
                input,
                output,
                exit: model.stdio.elf.exit,
                delivered: model.stdio.stdout_byte(),
            });
        }
    }
    if expected != seen || seen.len() != 514 || cases.len() != 516 || calls != 512 {
        return Err("decoded pure byte stdio lacks complete proof/call coverage".into());
    }
    Ok((
        cases,
        PureByteIoArtifactReport {
            modeled_cases: 516,
            native_cases: 0,
            modeled_helper_calls: calls,
            distinct_observations: seen.len(),
        },
    ))
}

fn native_case(exe: &Path, dir: &Path, case: Case) -> Result<(), String> {
    let in_path = dir.join("input");
    let out_path = dir.join("output");
    let input = match case.input {
        Stdin::Byte(n) => vec![n],
        _ => vec![],
    };
    fs::write(&in_path, input).map_err(|e| e.to_string())?;
    fs::write(&out_path, []).map_err(|e| e.to_string())?;
    let stdin = match case.input {
        Stdin::Error => fs::OpenOptions::new().write(true).open(&in_path),
        _ => fs::File::open(&in_path),
    }
    .map_err(|e| e.to_string())?;
    let stdout = match case.output {
        Stdout::Success => fs::OpenOptions::new().write(true).open(&out_path),
        Stdout::Error => fs::File::open(&out_path),
    }
    .map_err(|e| e.to_string())?;
    let mut child = Command::new(exe)
        .env_clear()
        .current_dir(dir)
        .stdin(stdin)
        .stdout(stdout)
        .stderr(Stdio::null())
        .spawn()
        .map_err(|e| e.to_string())?;
    let start = Instant::now();
    loop {
        let bounded = fs::metadata(&out_path).is_ok_and(|m| m.len() <= 1);
        match child.try_wait() {
            Ok(Some(status)) if bounded => {
                let output = fs::read(&out_path).map_err(|e| e.to_string())?;
                if status.code() != Some(i32::from(case.exit))
                    || output != case.delivered.into_iter().collect::<Vec<_>>()
                {
                    return Err(format!(
                        "controlled native pure byte stdio {:?}/{:?} differs from decoded observation",
                        case.input, case.output
                    ));
                }
                return Ok(());
            }
            Ok(None) if bounded && start.elapsed() < NATIVE_TIMEOUT => {
                std::thread::sleep(Duration::from_millis(1));
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(
                    "controlled native pure byte stdio failed or exceeded its bounds".into(),
                );
            }
        }
    }
}

fn read_candidate(path: &Path) -> Result<Vec<u8>, String> {
    let file = fs::File::open(path).map_err(|e| e.to_string())?;
    let metadata = file.metadata().map_err(|e| e.to_string())?;
    if !metadata.is_file() || metadata.len() > MAX_ELF_BYTES as u64 {
        return Err("candidate outside the finite ELF validation budget".into());
    }
    let mut bytes = Vec::new();
    file.take((MAX_ELF_BYTES + 1) as u64)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes.len() > MAX_ELF_BYTES {
        return Err("candidate outside the finite ELF validation budget".into());
    }
    Ok(bytes)
}

/// Produce the one private static ELF and publish it only after complete
/// exact proof/reference, decoded helper-call and native observation
/// agreement. No caller-supplied object, helper symbol or candidate enters.
pub fn build_pure_byte_stdio_elf(
    proof: &VerifiedPureByteIo,
    output: &Path,
) -> Result<PureByteIoArtifactReport, String> {
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    if fs::symlink_metadata(output).is_ok() {
        return Err(format!("output already exists: {}", output.display()));
    }
    let temp = tempfile::tempdir_in(parent).map_err(|e| e.to_string())?;
    let path = temp.path().join("candidate");
    let caller = caller_object(proof.plan())?;
    let helper = helper_object(proof)?;
    let io = io_link::compile_runtime()?;
    link_parts_with_helper(&caller, None, Some(&io), Some(&helper), &path)?;
    let exe = fs::canonicalize(&path).map_err(|e| e.to_string())?;
    let bytes = read_candidate(&exe)?;
    // No native run until the exact artifact has passed every decoder case.
    let (cases, mut report) = validate_model(proof, &bytes)?;
    for case in cases {
        if read_candidate(&exe)? != bytes {
            return Err("candidate bytes changed after decoded validation".into());
        }
        native_case(&exe, temp.path(), case)?;
        report.native_cases += 1;
    }
    if report.native_cases != report.modeled_cases || read_candidate(&exe)? != bytes {
        return Err("candidate changed or native validation incomplete".into());
    }
    // Same filesystem, atomic no-clobber publication of the exact tested
    // file. The temporary directory and all controlled inputs are transient.
    fs::hard_link(&exe, output).map_err(|e| format!("cannot publish {}: {e}", output.display()))?;
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::verify_pure_byte_io;

    const SOURCE: &str = include_str!("../../../examples/pure-byte-stdio/main.rb");

    fn checked(source: &str) -> VerifiedPureByteIo {
        let ast = rable_syntax::parse(source).unwrap();
        let plan = rable_mir::pure_byte_io::lower_source(&ast).unwrap();
        verify_pure_byte_io(&plan).unwrap()
    }

    #[test]
    fn decoder_rejects_a_different_compiler_produced_helper_under_same_symbol() {
        let correct = checked(SOURCE);
        let identity = "#[verified] #[total] fn uppercase_ascii(value:u8)->u8 ensures{result==value}{return value;}";
        let wrong = checked(&format!(
            "{identity}\n#[verified]{}",
            SOURCE.split("#[verified]").last().unwrap()
        ));
        let dir = tempfile::tempdir().unwrap();
        let exe = dir.path().join("candidate");
        // This negative fixture is deliberately misbound *only* in the
        // private decoder test. The public builder never accepts a raw
        // object or separate helper token from any caller.
        link_parts_with_helper(
            &caller_object(correct.plan()).unwrap(),
            None,
            Some(&io_link::compile_runtime().unwrap()),
            Some(&helper_object(&wrong).unwrap()),
            &exe,
        )
        .unwrap();
        let bytes = fs::read(&exe).unwrap();
        let failure = validate_model(&correct, &bytes).err().unwrap();
        assert!(
            failure.contains("observation outside proof") && failure.contains("Byte(97)"),
            "{failure}"
        );
    }

    #[test]
    fn matching_output_and_linked_helper_symbol_are_not_evidence_of_a_call() {
        let identity = "#[verified] #[total] fn uppercase_ascii(value:u8)->u8 ensures{result==value}{return value;}";
        let proof = checked(&format!(
            "{identity}\n#[verified]{}",
            SOURCE.split("#[verified]").last().unwrap()
        ));
        let dir = tempfile::tempdir().unwrap();
        let exe = dir.path().join("candidate");
        // The preexisting echo fixture does not call the ordinary helper.
        // On this data schedule its output nonetheless matches the identity
        // function. A linked symbol alone must not satisfy the call gate.
        link_parts_with_helper(
            &io_link::fixture().unwrap(),
            None,
            Some(&io_link::compile_runtime().unwrap()),
            Some(&helper_object(&proof).unwrap()),
            &exe,
        )
        .unwrap();
        let bytes = fs::read(&exe).unwrap();
        assert!(helper_entry(&bytes).is_ok());
        let ordinary_stdio = rable_semantics::model_linux_stdio_elf(
            &bytes,
            MODEL_FUEL,
            rable_semantics::StdioPolicy {
                stdin: Stdin::Byte(97),
                stdout: Stdout::Success,
                allow_mmap_at_most: None,
            },
        )
        .unwrap();
        assert_eq!(ordinary_stdio.stdout_byte(), Some(97));
        assert_eq!(ordinary_stdio.elf.exit_arg, 0);
        let failure =
            model_linux_pure_byte_stdio_elf(&bytes, MODEL_FUEL, Stdin::Byte(97), Stdout::Success)
                .unwrap_err();
        assert!(failure.contains("helper call count"), "{failure}");
    }

    #[test]
    fn missing_fixed_helper_symbol_is_inconclusive_before_native_execution() {
        let proof = checked(SOURCE);
        let dir = tempfile::tempdir().unwrap();
        let exe = dir.path().join("candidate");
        link_parts_with_helper(
            &caller_object(proof.plan()).unwrap(),
            None,
            Some(&io_link::compile_runtime().unwrap()),
            Some(&helper_object(&proof).unwrap()),
            &exe,
        )
        .unwrap();
        let mut bytes = fs::read(&exe).unwrap();
        let matching: Vec<_> = bytes
            .windows(HELPER.len())
            .enumerate()
            .filter_map(|(i, part)| (part == HELPER.as_bytes()).then_some(i))
            .collect();
        assert!(!matching.is_empty());
        for i in matching {
            bytes[i] = b'_';
        }
        assert!(helper_entry(&bytes).is_err());
        assert!(
            model_linux_pure_byte_stdio_elf(&bytes, MODEL_FUEL, Stdin::Byte(97), Stdout::Success)
                .is_err()
        );
    }
}
