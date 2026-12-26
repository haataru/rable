//! Bounded repeated line loop with a private proof-bound ELF candidate.
//! Only the exact generated image can pass the source/model/controlled
//! gate, and only its successful result can be published.
use super::*;
use cranelift_codegen::{CompiledCode, FinalizedRelocTarget, binemit::Reloc};
use rable_logic::VerifiedStreamTransition;
use rable_semantics::{
    RepeatedStreamFixtureFrame, RepeatedStreamFixtureObservation, RepeatedStreamModelError,
    StreamFixtureScalar, bounded_multi_line_reference::WriteReply,
    model_repeated_stream_fixture_elf_checked,
};

#[cfg(test)]
#[path = "private_stream_candidate_cases.rs"]
mod cases;
#[path = "private_stream_model_compare.rs"]
mod compare;

#[path = "stream_report_gate.rs"]
mod gate;
pub use gate::StreamReportArtifactReport;

const WRITE: &str = "rable_io_write_byte";
const MAX_LINES: i64 = 32;
// Fixed stream process-stop observations; application status is independent
// u8 data, including 255, and is never substituted for the process code.
const EMPTY_EOF: i64 = 0;
const PARTIAL_EOF: i64 = 1;
const OVERFLOW: i64 = 2;
const READ_ERROR: i64 = 3;
const APPLICATION_STOP: i64 = 4;
const LINE_LIMIT: i64 = 5;
const WRITE_FAILURE: i64 = 6;

fn result_word(b: &FunctionBuilder<'_>, call: ir::Inst) -> Result<Value, String> {
    let [word] = b.inst_results(call) else {
        return Err("invalid private stream call ABI".into());
    };
    Ok(*word)
}
fn stop(b: &mut FunctionBuilder<'_>, reason: i64) {
    let code = b.ins().iconst(I64, reason);
    b.ins().return_(&[code]);
}
fn scalar(t: &Ty) -> Result<StreamFixtureScalar, String> {
    Ok(match t {
        Ty::I8 => StreamFixtureScalar::I8,
        Ty::I16 => StreamFixtureScalar::I16,
        Ty::I32 => StreamFixtureScalar::I32,
        Ty::I64 => StreamFixtureScalar::I64,
        Ty::U8 => StreamFixtureScalar::U8,
        Ty::U16 => StreamFixtureScalar::U16,
        Ty::U32 => StreamFixtureScalar::U32,
        Ty::U64 => StreamFixtureScalar::U64,
        Ty::Bool => StreamFixtureScalar::Bool,
        _ => return Err("non-scalar private stream state".into()),
    })
}

#[derive(Clone, Copy)]
struct Calls {
    init: FuncId,
    step: FuncId,
    read: FuncId,
    write: FuncId,
}

// Actual bounded caller control flow. Its single explicit slot contains
// both committed state and a disjoint proposal. All accesses use statically
// fixed word offsets; the attempt counter never indexes memory.
fn caller_ir(
    module: &mut ObjectModule,
    ctx: &mut cranelift_codegen::Context,
    calls: Calls,
    n: usize,
) -> Result<(), String> {
    if !(1..=8).contains(&n) || profile::MAX_READS != 17 || profile::CAPACITY != 16 {
        return Err("unsupported fixed stream candidate bounds".into());
    }
    let init = module.declare_func_in_func(calls.init, &mut ctx.func);
    let step = module.declare_func_in_func(calls.step, &mut ctx.func);
    let read = module.declare_func_in_func(calls.read, &mut ctx.func);
    let write = module.declare_func_in_func(calls.write, &mut ctx.func);
    // The two fixed support routines are linked into this same private static
    // model image. Select the backend's direct PC-relative call form here
    // rather than accepting arbitrary absolute-address/indirect calls.
    ctx.func.dfg.ext_funcs[read].colocated = true;
    ctx.func.dfg.ext_funcs[write].colocated = true;
    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
    let slot = b.create_sized_stack_slot(ir::StackSlotData::new(
        ir::StackSlotKind::ExplicitSlot,
        ((2 * n + 5) * 8) as u32,
        3,
    ));
    let entry = b.create_block();
    let line_start = b.create_block();
    b.append_block_param(line_start, I64);
    b.switch_to_block(entry);
    let committed_ptr = b.ins().stack_addr(I64, slot, 0);
    let call = b.ins().call(init, &[committed_ptr]);
    let sentinel = result_word(&b, call)?;
    check_equal(&mut b, sentinel, 0);
    let zero = b.ins().iconst(I64, 0);
    b.ins().jump(line_start, &[zero]);

    let attempts = b.block_params(line_start)[0];
    let tuple = framed_line_from(&mut b, read, line_start)?;
    let [lo, hi, used, kind] = tuple.as_slice() else {
        return Err("invalid bounded stream input tuple".into());
    };
    let do_step = b.create_block();
    let empty_eof = b.create_block();
    let empty = b
        .ins()
        .icmp_imm(IntCC::Equal, *kind, i64::from(profile::EMPTY_EOF));
    b.ins().brif(empty, empty_eof, &[], do_step, &[]);
    b.switch_to_block(empty_eof);
    stop(&mut b, EMPTY_EOF);
    b.switch_to_block(do_step);

    let proposal_ptr = b.ins().stack_addr(I64, slot, (n * 8) as i32);
    let mut args = vec![proposal_ptr];
    for i in 0..n {
        args.push(b.ins().stack_load(I64, slot, (8 * i) as i32));
    }
    args.extend([*lo, *hi, *used, *kind]);
    let call = b.ins().call(step, &args);
    let sentinel = result_word(&b, call)?;
    check_equal(&mut b, sentinel, 0);
    let out_lo = b.ins().stack_load(I64, slot, (16 * n) as i32);
    let out_hi = b.ins().stack_load(I64, slot, (16 * n + 8) as i32);
    let extent = b.ins().stack_load(I64, slot, (16 * n + 16) as i32);
    let status = b.ins().stack_load(I64, slot, (16 * n + 24) as i32);
    let source_stop = b.ins().stack_load(I64, slot, (16 * n + 32) as i32);
    for (word, max) in [(extent, 16), (status, 255), (source_stop, 1)] {
        let ok = b.ins().icmp_imm(IntCC::UnsignedLessThanOrEqual, word, max);
        b.ins().trapz(ok, TRAP);
    }

    // Same exact byte extraction protocol as the one-line report. A
    // completed failed write stops before touching the committed region.
    let complete = b.create_block();
    let failure = b.create_block();
    b.append_block_param(failure, I64);
    for i in 0..16 {
        let write_byte = b.create_block();
        let active = b.ins().icmp_imm(IntCC::UnsignedGreaterThan, extent, i);
        b.ins().brif(active, write_byte, &[], complete, &[]);
        b.switch_to_block(write_byte);
        let word = if i < 8 { out_lo } else { out_hi };
        let shift = (i % 8) * 8;
        let shifted = if shift == 0 {
            word
        } else {
            b.ins().ushr_imm(word, shift)
        };
        let byte = b.ins().band_imm(shifted, 255);
        let call = b.ins().call(write, &[byte]);
        let result = result_word(&b, call)?;
        let ok = b.ins().icmp_imm(IntCC::Equal, result, 0);
        let next = if i == 15 { complete } else { b.create_block() };
        b.ins().brif(ok, next, &[], failure, &[result]);
        if i != 15 {
            b.switch_to_block(next);
        }
    }
    b.switch_to_block(failure);
    let result = b.block_params(failure)[0];
    check_equal(&mut b, result, -1);
    stop(&mut b, WRITE_FAILURE);

    b.switch_to_block(complete);
    // Physically commit every state word only after all active output
    // has been accepted (including empty output). Proposal storage itself
    // is never the committed state, even on the final iteration.
    for i in 0..n {
        let value = b.ins().stack_load(I64, slot, ((n + i) * 8) as i32);
        b.ins().stack_store(value, slot, (i * 8) as i32);
    }
    let lf = b.create_block();
    let non_lf = b.create_block();
    let is_lf = b
        .ins()
        .icmp_imm(IntCC::Equal, *kind, i64::from(profile::LF));
    b.ins().brif(is_lf, lf, &[], non_lf, &[]);
    b.switch_to_block(non_lf);
    let partial = b
        .ins()
        .icmp_imm(IntCC::Equal, *kind, i64::from(profile::PARTIAL_EOF));
    let overlong = b
        .ins()
        .icmp_imm(IntCC::Equal, *kind, i64::from(profile::OVERLONG));
    let read_error = b
        .ins()
        .icmp_imm(IntCC::Equal, *kind, i64::from(profile::READ_ERROR));
    let valid = b.ins().bor(partial, overlong);
    let valid = b.ins().bor(valid, read_error);
    b.ins().trapz(valid, TRAP);
    let partial_code = b.ins().iconst(I64, PARTIAL_EOF);
    let overflow_code = b.ins().iconst(I64, OVERFLOW);
    let error_code = b.ins().iconst(I64, READ_ERROR);
    let non_partial = b.ins().select(overlong, overflow_code, error_code);
    let reason = b.ins().select(partial, partial_code, non_partial);
    b.ins().return_(&[reason]);

    b.switch_to_block(lf);
    let app_stop = b.create_block();
    let check_cap = b.create_block();
    b.ins().brif(source_stop, app_stop, &[], check_cap, &[]);
    b.switch_to_block(app_stop);
    stop(&mut b, APPLICATION_STOP);
    b.switch_to_block(check_cap);
    let next = b.ins().iadd_imm(attempts, 1);
    let cap = b.ins().icmp_imm(IntCC::Equal, next, MAX_LINES);
    let limited = b.create_block();
    b.ins().brif(cap, limited, &[], line_start, &[next]);
    b.switch_to_block(limited);
    stop(&mut b, LINE_LIMIT);

    b.seal_all_blocks();
    b.finalize();
    Ok(())
}

struct Captured {
    frame: RepeatedStreamFixtureFrame,
    caller: Vec<u8>,
}
fn target_id(f: &ir::Function, name: &ir::ExternalName) -> Result<u32, String> {
    let ir::ExternalName::User(name) = name else {
        return Err("non-user private stream call symbol".into());
    };
    let id = f
        .params
        .user_named_funcs()
        .get(*name)
        .ok_or("missing private stream call symbol")?;
    if id.namespace != 0 {
        return Err("private stream call namespace mismatch".into());
    }
    Ok(id.index)
}

fn capture(
    before: &ir::Function,
    code: &CompiledCode,
    calls: Calls,
    state_types: Vec<StreamFixtureScalar>,
) -> Result<Captured, String> {
    let n = state_types.len();
    let mut slots = before.sized_stack_slots.iter();
    let (slot, slot_data) = slots.next().ok_or("missing sole private stream slot")?;
    let slot_size = ((2 * n + 5) * 8) as u32;
    if slots.next().is_some()
        || slot_data.kind != ir::StackSlotKind::ExplicitSlot
        || slot_data.size != slot_size
        || slot_data.align_shift < 3
        || !code.dynamic_stackslot_offsets.is_empty()
        || code.sized_stackslot_offsets.len() != 1
        || code.frame_size > CALLER_FRAME_LIMIT
    {
        return Err("unsupported private stream caller frame".into());
    }
    let slot_offset = *code
        .sized_stackslot_offsets
        .get(slot)
        .ok_or("missing compiled sole stream slot")?;
    if !slot_offset.is_multiple_of(8)
        || slot_offset
            .checked_add(slot_size)
            .is_none_or(|end| end > code.frame_size)
    {
        return Err("private stream slot outside bounded frame".into());
    }
    let mut clif_counts = [0usize; 4];
    let ids = [
        calls.init.as_u32(),
        calls.step.as_u32(),
        calls.read.as_u32(),
        calls.write.as_u32(),
    ];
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
            let id = target_id(before, &before.dfg.ext_funcs[func_ref].name)?;
            let index = ids
                .iter()
                .position(|v| *v == id)
                .ok_or("unexpected private stream CLIF call")?;
            clif_counts[index] += 1;
            let args = before.dfg.inst_args(inst);
            match index {
                0 | 1 => {
                    if args.len() != if index == 0 { 1 } else { n + 5 } {
                        return Err("private stream aggregate ABI arity mismatch".into());
                    }
                    let ir::ValueDef::Result(def, _) = before.dfg.value_def(args[0]) else {
                        return Err("result pointer is not a slot address".into());
                    };
                    let ir::InstructionData::StackLoad {
                        opcode: ir::Opcode::StackAddr,
                        stack_slot,
                        offset,
                    } = before.dfg.insts[def]
                    else {
                        return Err("result pointer is not direct stack_addr".into());
                    };
                    if stack_slot != slot
                        || i32::from(offset) != if index == 0 { 0 } else { (n * 8) as i32 }
                    {
                        return Err("private stream result slot identity mismatch".into());
                    }
                }
                2 if args.is_empty() => (),
                3 if args.len() == 1 => (),
                _ => return Err("invalid fixed stream runtime call arity".into()),
            }
        }
    }
    if clif_counts != [1, 1, 17, 16] {
        return Err("private stream CLIF call count mismatch".into());
    }
    let mut sites: [Vec<u32>; 4] = std::array::from_fn(|_| Vec::new());
    let caller = code.code_buffer();
    let mut relocs = code.buffer.relocs().iter().collect::<Vec<_>>();
    relocs.sort_unstable_by_key(|r| r.offset);
    let mut previous = None;
    for reloc in relocs {
        let FinalizedRelocTarget::ExternalName(name) = &reloc.target else {
            return Err("unexpected private stream relocation target".into());
        };
        let id = target_id(before, name)?;
        let index = ids
            .iter()
            .position(|v| *v == id)
            .ok_or("unknown private stream relocation symbol")?;
        let site = reloc
            .offset
            .checked_sub(1)
            .ok_or("private stream relocation lacks opcode")?;
        let at = usize::try_from(site).map_err(|_| "private stream call offset overflow")?;
        let direct = reloc.kind == Reloc::X86CallPCRel4
            || (index >= 2 && reloc.kind == Reloc::X86CallPLTRel4);
        if !direct
            || reloc.addend != -4
            || caller
                .get(at..at + 5)
                .is_none_or(|b| b != [0xe8, 0, 0, 0, 0])
            || previous.is_some_and(|last| site < last + 5)
        {
            return Err(format!(
                "invalid private stream direct call relocation: {reloc:?}, symbol index {index}, caller bytes {:?}",
                caller.get(at..at + 5)
            ));
        }
        previous = Some(site);
        sites[index].push(site);
    }
    let [init, step, reads, writes] = sites;
    let [init_site]: [u32; 1] = init.try_into().map_err(|_| "missing exact init site")?;
    let [step_site]: [u32; 1] = step.try_into().map_err(|_| "missing exact step site")?;
    Ok(Captured {
        frame: RepeatedStreamFixtureFrame {
            state_types,
            frame_size: code.frame_size,
            slot_offset,
            slot_size,
            init_site,
            step_site,
            read_sites: reads.try_into().map_err(|_| "missing fixed read sites")?,
            write_sites: writes.try_into().map_err(|_| "missing fixed write sites")?,
        },
        caller: caller.to_vec(),
    })
}

impl Captured {
    fn bind(&self, image: &[u8], linked: bool) -> Result<(), String> {
        let file = ElfFile64::<cranelift_object::object::Endianness>::parse(image)
            .map_err(|e| e.to_string())?;
        let mut symbols = file.symbols().filter(|s| s.name() == Ok("rable_main"));
        let main = symbols
            .next()
            .ok_or("missing exact private stream caller")?;
        if symbols.next().is_some()
            || !main.is_definition()
            || !main.is_global()
            || main.kind() != cranelift_object::object::SymbolKind::Text
        {
            return Err("private stream caller symbol identity mismatch".into());
        }
        let section = file
            .section_by_index(
                main.section_index()
                    .ok_or("missing stream caller section")?,
            )
            .map_err(|e| e.to_string())?;
        let actual = section
            .data_range(main.address(), main.size())
            .map_err(|e| e.to_string())?
            .ok_or("stream caller outside section")?;
        if actual.len() != self.caller.len() {
            return Err("private stream caller size mismatch".into());
        }
        let mut expected = self.caller.clone();
        if linked {
            for site in [self.frame.init_site, self.frame.step_site]
                .into_iter()
                .chain(self.frame.read_sites)
                .chain(self.frame.write_sites)
            {
                let start = usize::try_from(site)
                    .map_err(|_| "call offset overflow")?
                    .checked_add(1)
                    .ok_or("call offset overflow")?;
                let end = start.checked_add(4).ok_or("call length overflow")?;
                expected
                    .get_mut(start..end)
                    .ok_or("call outside captured caller")?
                    .copy_from_slice(actual.get(start..end).ok_or("call outside linked caller")?);
            }
        }
        if actual != expected {
            return Err("private stream caller bytes differ from captured compiler output".into());
        }
        Ok(())
    }
}

fn object(proof: &VerifiedStreamTransition) -> Result<(Vec<u8>, Captured), String> {
    let abi = proof.private_abi()?;
    let entries = abi.entries();
    let n = abi.state_words();
    if !(1..=8).contains(&n)
        || signature_words(entries.init)? != 1
        || signature_words(entries.step)? != abi.step_argument_words()
        || abi.step_argument_words() != n + 5
        || abi.step_result_words() != n + 5
        || aggregate_result_words(&entries.init.ret)? != Some(n)
        || aggregate_result_words(&entries.step.ret)? != Some(n + 5)
    {
        return Err("private stream ABI shape mismatch".into());
    }
    let state_types = abi
        .state_fields()
        .iter()
        .map(|(_, ty)| scalar(ty))
        .collect::<Result<Vec<_>, _>>()?;
    let source = abi.program();
    if source.functions.get(abi.init_index()) != Some(entries.init)
        || source.functions.get(abi.step_index()) != Some(entries.step)
        || abi.init_index() == abi.step_index()
        || source.functions.iter().any(|f| f.name == "main")
    {
        return Err("private stream source identity mismatch".into());
    }
    // Same exact ordinary functions; two fixed local identities are assigned
    // first so the independent decoder need not accept arbitrary symbols.
    let mut functions = vec![entries.init.clone(), entries.step.clone()];
    functions.extend(
        source
            .functions
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != abi.init_index() && *i != abi.step_index())
            .map(|(_, f)| f.clone()),
    );
    let p = Program { functions };
    if p.functions.len() != source.functions.len()
        || !source
            .functions
            .iter()
            .all(|f| p.functions.iter().find(|other| other.name == f.name) == Some(f))
    {
        return Err("private stream changed an original function".into());
    }
    let init_graph = graph_for_entry(&p, &p.functions[0], true)?;
    let step_graph = graph_for_entry(&p, &p.functions[1], true)?;
    if init_graph.edges != step_graph.edges || init_graph.order != step_graph.order {
        return Err("private stream graph identity mismatch".into());
    }
    let reachable = init_graph
        .reachable
        .union(&step_graph.reachable)
        .copied()
        .collect::<BTreeSet<_>>();
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(
            isa,
            "rable-private-repeated-stream",
            default_libcall_names(),
        )
        .map_err(|e| e.to_string())?,
    );
    let mut declared = BTreeMap::new();
    for &i in &reachable {
        let f = &p.functions[i];
        let mut sig = ir::Signature::new(isa::CallConv::SystemV);
        sig.params = vec![ir::AbiParam::new(I64); signature_words(f)?];
        sig.returns.push(ir::AbiParam::new(I64));
        let id = module
            .declare_function(&format!("rable_fn_{i}"), Linkage::Local, &sig)
            .map_err(|e| e.to_string())?;
        declared.insert(i, (id, sig));
    }
    let calls = Calls {
        init: declared[&0].0,
        step: declared[&1].0,
        read: import(&mut module, READ, 0, 1)?,
        write: import(&mut module, WRITE, 1, 1)?,
    };
    // Keep the existing ordinary function emitter, proof check callbacks,
    // frame bound, and exact immutable callee bodies. This bounded profile
    // constructs no general effectful entry or foreign pointer transport.
    let mut stack_budget = vec![0usize; p.functions.len()];
    for i in step_graph.order {
        if !reachable.contains(&i) {
            continue;
        }
        let f = &p.functions[i];
        let (id, sig) = &declared[&i];
        let mut ctx = module.make_context();
        ctx.func =
            ir::Function::with_name_signature(ir::UserFuncName::user(0, id.as_u32()), sig.clone());
        let refs = step_graph.edges[i]
            .iter()
            .map(|j| {
                (
                    p.functions[*j].name.as_str(),
                    module.declare_func_in_func(declared[j].0, &mut ctx.func),
                )
            })
            .collect::<BTreeMap<_, _>>();
        let mut fctx = FunctionBuilderContext::new();
        lower::function_with_admission(
            FunctionBuilder::new(&mut ctx.func, &mut fctx),
            f,
            |check| abi.check_proved(&f.name, check),
            |block| abi.block_unreachable(&f.name, block),
            &refs,
        )?;
        ctx.verify(module.isa()).map_err(|e| e.to_string())?;
        module
            .define_function(*id, &mut ctx)
            .map_err(|e| e.to_string())?;
        let frame = ctx
            .compiled_code()
            .ok_or("missing private stream callee code")?
            .frame_size as usize;
        let child = step_graph.edges[i]
            .iter()
            .map(|j| stack_budget[*j])
            .max()
            .unwrap_or(0);
        stack_budget[i] = frame
            .checked_add(256)
            .and_then(|n| n.checked_add(child))
            .filter(|n| *n <= 2 * 1024 * 1024)
            .ok_or("private stream callee exceeds frame budget")?;
    }
    let mut ctx = module.make_context();
    let mut sig = ir::Signature::new(isa::CallConv::SystemV);
    sig.returns.push(ir::AbiParam::new(I64));
    let main = module
        .declare_function("rable_main", Linkage::Export, &sig)
        .map_err(|e| e.to_string())?;
    ctx.func = ir::Function::with_name_signature(ir::UserFuncName::user(0, main.as_u32()), sig);
    caller_ir(&mut module, &mut ctx, calls, n)?;
    let before = ctx.func.clone();
    ctx.verify(module.isa()).map_err(|e| e.to_string())?;
    module
        .define_function(main, &mut ctx)
        .map_err(|e| e.to_string())?;
    let code = ctx
        .compiled_code()
        .ok_or("missing private stream caller code")?;
    (code.frame_size as usize)
        .checked_add(256)
        .and_then(|n| n.checked_add(stack_budget[0].max(stack_budget[1])))
        .filter(|n| *n <= 2 * 1024 * 1024)
        .ok_or("private stream call chain exceeds frame budget")?;
    let captured = capture(&before, code, calls, state_types)?;
    let object = module.finish().emit().map_err(|e| e.to_string())?;
    buffer_link::validate_object(&object, &[READ, WRITE].into(), &["rable_main"].into())?;
    captured.bind(&object, false)?;
    Ok((object, captured))
}

// Sealed proof/object pairing. No caller-supplied candidate path or ELF;
// the original linked file stays in its own temporary directory. The
// source/model/controlled gate can only use that exact immutable candidate.
struct PreparedCandidate<'p> {
    proof: &'p VerifiedStreamTransition,
    bytes: Vec<u8>,
    frame: RepeatedStreamFixtureFrame,
    directory: tempfile::TempDir,
    path: PathBuf,
}
#[cfg(test)]
fn prepare_candidate(proof: &VerifiedStreamTransition) -> Result<PreparedCandidate<'_>, String> {
    prepare_candidate_in(proof, tempfile::tempdir().map_err(|e| e.to_string())?)
}

fn prepare_candidate_in(
    proof: &VerifiedStreamTransition,
    dir: tempfile::TempDir,
) -> Result<PreparedCandidate<'_>, String> {
    let (object, captured) = object(proof)?;
    let runtime = io_link::compile_runtime()?;
    let output = dir.path().join("model-only");
    link_parts(&object, None, Some(&runtime), &output)?;
    let path = fs::canonicalize(&output).map_err(|e| e.to_string())?;
    if path.parent()
        != Some(
            fs::canonicalize(dir.path())
                .map_err(|e| e.to_string())?
                .as_path(),
        )
        || !fs::symlink_metadata(&output)
            .map_err(|e| e.to_string())?
            .is_file()
    {
        return Err("private candidate is not the fixed linked file".into());
    }
    let bytes = read_candidate(&path)?;
    captured.bind(&bytes, true)?;
    Ok(PreparedCandidate {
        proof,
        bytes,
        frame: captured.frame,
        directory: dir,
        path,
    })
}
impl PreparedCandidate<'_> {
    fn check_bytes(&self) -> Result<(), String> {
        if !fs::symlink_metadata(&self.path)
            .map_err(|e| e.to_string())?
            .is_file()
            || fs::canonicalize(&self.path).map_err(|e| e.to_string())? != self.path
            || self.path.parent()
                != Some(
                    fs::canonicalize(self.directory.path())
                        .map_err(|e| e.to_string())?
                        .as_path(),
                )
            || read_candidate(&self.path)? != self.bytes
        {
            return Err(
                "private linked candidate changed or escaped its temporary directory".into(),
            );
        }
        Ok(())
    }
    // The production finite gate can distinguish only the decoder's typed,
    // actually observed schedule exhaustion from any other rejection.
    fn observe_checked(
        &self,
        reads: &[ReadOutcome],
        writes: &[WriteReply],
    ) -> Result<RepeatedStreamFixtureObservation, RepeatedStreamModelError> {
        let modeled_reads = reads
            .iter()
            .copied()
            .map(compare::model_read)
            .collect::<Vec<_>>();
        let modeled_writes = writes
            .iter()
            .copied()
            .map(compare::model_write)
            .collect::<Result<Vec<_>, _>>()
            .map_err(RepeatedStreamModelError::Rejected)?;
        model_repeated_stream_fixture_elf_checked(
            &self.bytes,
            MODEL_FUEL,
            self.frame.clone(),
            &modeled_reads,
            &modeled_writes,
        )
    }

    // Preserve the private fixture's original diagnostic surface.
    #[cfg(test)]
    fn observe(
        &self,
        reads: &[ReadOutcome],
        writes: &[WriteReply],
    ) -> Result<RepeatedStreamFixtureObservation, String> {
        self.observe_checked(reads, writes)
            .map_err(RepeatedStreamModelError::into_diagnostic)
    }

    #[cfg(test)]
    fn compare(&self, reads: &[ReadOutcome], writes: &[WriteReply]) -> Result<(), String> {
        let actual = self.observe(reads, writes)?;
        compare::compare_stream_model(self.proof, reads, writes, &actual)
    }
}

/// Compile an exact sealed, bounded stream transition into a freestanding ELF
/// with the fixed stdin/stdout byte runtime. Publication requires all finite
/// source-derived decoded and controlled native regressions to pass on that
/// same generated candidate. No caller-supplied object, runtime, descriptor,
/// schedule, or initial state participates in artifact validation. The finite
/// gate is not a general machine-code equivalence proof or security audit.
///
/// Only the output path is supplied by the caller. An existing output
/// (including a dangling symlink) is never replaced; the privately linked
/// image is published atomically without clobbering after validation.
pub fn build_stream_report_elf(
    proof: &VerifiedStreamTransition,
    output: &Path,
) -> Result<StreamReportArtifactReport, String> {
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let name = output.file_name().ok_or("stream output must name a file")?;
    let parent = fs::canonicalize(parent).map_err(|e| e.to_string())?;
    let output = parent.join(name);
    match fs::symlink_metadata(&output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    // Same filesystem as the requested destination; no public output is
    // created during compilation, model validation, or controlled execution.
    let directory = tempfile::tempdir_in(&parent).map_err(|e| e.to_string())?;
    let candidate = prepare_candidate_in(proof, directory)?;
    candidate.check_bytes()?;
    let report = gate::validate(&candidate)?;
    candidate.check_bytes()?;
    fs::hard_link(&candidate.path, &output)
        .map_err(|e| format!("cannot publish {}: {e}", output.display()))?;
    Ok(report)
}

#[test]
fn public_stream_rejects_existing_output_before_compilation() {
    let proof = cases::proof("one");
    let directory = tempfile::tempdir().unwrap();
    let output = directory.path().join("existing");
    fs::write(&output, b"existing bytes").unwrap();
    assert!(
        build_stream_report_elf(&proof, &output)
            .unwrap_err()
            .contains("output already exists")
    );
    assert_eq!(fs::read(&output).unwrap(), b"existing bytes");

    let target = directory.path().join("absent");
    let output = directory.path().join("dangling");
    std::os::unix::fs::symlink(&target, &output).unwrap();
    assert!(
        build_stream_report_elf(&proof, &output)
            .unwrap_err()
            .contains("output already exists")
    );
    assert_eq!(fs::read_link(&output).unwrap(), target);
    assert!(!target.exists());
    assert_eq!(fs::read_dir(directory.path()).unwrap().count(), 2);
}

#[cfg(test)]
#[path = "private_stream_native.rs"]
mod native;

#[cfg(test)]
#[path = "private_stream_width_cases.rs"]
mod width_cases;
