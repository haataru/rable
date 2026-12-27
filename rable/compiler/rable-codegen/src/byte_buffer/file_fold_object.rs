use super::*;
use cranelift_codegen::{CompiledCode, FinalizedRelocTarget, binemit::Reloc};
use rable_logic::file_fold::{FileFoldRootIndices, PrivateFileFoldReportAbi};
use rable_semantics::StreamFixtureScalar;

#[derive(Debug)]
pub(super) struct Frame {
    pub frame_size: u32,
    pub slot_offset: u32,
    pub state_types: Vec<StreamFixtureScalar>,
    pub read_site: Option<u32>,
    pub init_site: u32,
    pub step_site: Option<u32>,
    pub finish_site: u32,
    pub report_sites: Option<[u32; 2]>,
}

#[derive(Clone, Copy)]
struct ReportCalls {
    formatter: FuncId,
    write: FuncId,
    slot_bytes: u32,
}

type Helpers = ([FuncId; 3], BTreeMap<String, bool>, usize);

fn emit_helpers(
    abi: &PrivateFileFoldAbi<'_>,
    module: &mut ObjectModule,
) -> Result<Helpers, String> {
    let source = abi.program();
    let entries = abi.entries();
    let FileFoldRootIndices { init, step, finish } = abi.roots();
    if [init, step, finish].map(|i| source.functions.get(i))
        != [Some(entries.init), Some(entries.step), Some(entries.finish)]
        || [
            signature_words(entries.init)?,
            signature_words(entries.step)?,
            signature_words(entries.finish)?,
        ] != [1, abi.step_argument_words(), abi.finish_argument_words()]
        || aggregate_result_words(&entries.init.ret)? != Some(abi.state_result_words())
        || aggregate_result_words(&entries.step.ret)? != Some(abi.state_result_words())
        || aggregate_result_words(&entries.finish.ret)?.is_some()
    {
        return Err("file fold exact function roles or signatures differ".into());
    }
    let indices = [init, step, finish];
    let functions = indices
        .into_iter()
        .chain((0..source.functions.len()).filter(|i| !indices.contains(i)))
        .map(|i| source.functions[i].clone())
        .collect();
    let p = Program { functions };
    let (funcs, names, stack) = emit_closure(
        &p,
        &[0, 1, 2],
        module,
        "rable_fn_",
        |name| abi.reachable_function(name),
        |name, id| abi.check_proved(name, id),
        |name, id| abi.block_unreachable(name, id),
    )?;
    Ok(([funcs[&0], funcs[&1], funcs[&2]], names, stack))
}

type Closure = (BTreeMap<usize, FuncId>, BTreeMap<String, bool>, usize);
fn emit_closure(
    p: &Program,
    roots: &[usize],
    module: &mut ObjectModule,
    namespace: &str,
    admitted: impl Fn(&str) -> bool,
    check: impl Fn(&str, rable_mir::CheckId) -> bool,
    unreachable: impl Fn(&str, rable_mir::BlockId) -> bool,
) -> Result<Closure, String> {
    let graph = graph_for_entry(p, &p.functions[roots[0]], true)?;
    let mut reachable = BTreeSet::new();
    for &i in roots {
        let g = graph_for_entry(p, &p.functions[i], true)?;
        if g.edges != graph.edges || g.order != graph.order {
            return Err("file fold inconsistent call graph".into());
        }
        reachable.extend(g.reachable);
    }
    let mut funcs = BTreeMap::new();
    let mut names = BTreeMap::new();
    for (i, f) in p.functions.iter().enumerate() {
        if reachable.contains(&i) != admitted(&f.name) {
            return Err("file fold machine closure differs from proof".into());
        }
        if !reachable.contains(&i) {
            continue;
        }
        let mut sig = ir::Signature::new(isa::CallConv::SystemV);
        sig.params = vec![ir::AbiParam::new(I64); signature_words(f)?];
        sig.returns.push(ir::AbiParam::new(I64));
        let name = format!("{namespace}{i}");
        let id = module
            .declare_function(&name, Linkage::Local, &sig)
            .map_err(|e| e.to_string())?;
        funcs.insert(i, (id, sig));
        names.insert(name, false);
    }
    let mut stack = vec![0usize; p.functions.len()];
    for i in graph.order {
        if !reachable.contains(&i) {
            continue;
        }
        let f = &p.functions[i];
        let (id, sig) = &funcs[&i];
        let mut ctx = module.make_context();
        ctx.func =
            ir::Function::with_name_signature(ir::UserFuncName::user(0, id.as_u32()), sig.clone());
        let refs = graph.edges[i]
            .iter()
            .map(|j| {
                (
                    p.functions[*j].name.as_str(),
                    module.declare_func_in_func(funcs[j].0, &mut ctx.func),
                )
            })
            .collect();
        let mut fctx = FunctionBuilderContext::new();
        lower::function_with_admission(
            FunctionBuilder::new(&mut ctx.func, &mut fctx),
            f,
            |id| check(&f.name, id),
            |id| unreachable(&f.name, id),
            &refs,
        )?;
        ctx.verify(module.isa()).map_err(|e| e.to_string())?;
        module
            .define_function(*id, &mut ctx)
            .map_err(|e| e.to_string())?;
        let frame = ctx
            .compiled_code()
            .ok_or("missing fold callee code")?
            .frame_size as usize;
        let child = graph.edges[i].iter().map(|j| stack[*j]).max().unwrap_or(0);
        stack[i] = frame
            .checked_add(256)
            .and_then(|n| n.checked_add(child))
            .filter(|n| *n <= 2 * 1024 * 1024)
            .ok_or("fold callee stack exceeds budget")?;
    }
    Ok((
        funcs.iter().map(|(i, (id, _))| (*i, *id)).collect(),
        names,
        *stack.iter().max().unwrap_or(&0),
    ))
}

fn emit_formatter(
    abi: &PrivateFileFoldReportAbi<'_>,
    module: &mut ObjectModule,
) -> Result<(FuncId, BTreeMap<String, bool>, usize), String> {
    let source = abi.formatter_program();
    let index = abi.formatter_index();
    if source.functions.get(index) != Some(abi.formatter())
        || signature_words(abi.formatter())? != abi.formatter_argument_words()
        || aggregate_result_words(&abi.formatter().ret)? != Some(abi.formatter_result_words())
        || abi.max_report_bytes() != 16
        || abi.max_write_calls() != 16
        || abi.write_failure_status() != 136
    {
        return Err("file fold report machine projection differs".into());
    }
    let functions = std::iter::once(index)
        .chain((0..source.functions.len()).filter(|i| *i != index))
        .map(|i| source.functions[i].clone())
        .collect();
    let p = Program { functions };
    let (funcs, names, stack) = emit_closure(
        &p,
        &[0],
        module,
        "rable_format_fn_",
        |name| abi.reachable_formatter_function(name),
        |name, id| abi.formatter_check_proved(name, id),
        |name, id| abi.formatter_block_unreachable(name, id),
    )?;
    Ok((funcs[&0], names, stack))
}

// Successful fold has released all acquired resources. The only permitted
// remaining effect is the existing single-byte stdout runtime. Preserve the
// application status until complete, stop immediately on -1, trap otherwise.
fn report(
    lower: &mut Lower<'_, '_>,
    slot: ir::StackSlot,
    s: FileFoldScratch,
    formatter: ir::FuncRef,
    write: ir::FuncRef,
    status: Value,
) {
    let offset = s.slot_bytes as i32;
    let ptr = lower.b.ins().stack_addr(I64, slot, offset);
    let mut args = vec![ptr];
    args.extend(committed(lower, slot, s));
    let sentinel = direct(lower, formatter, &args);
    let ok = lower.eq(sentinel, 0);
    lower.require(ok);
    let used = lower.b.ins().stack_load(I64, slot, offset + 16);
    let within = lower
        .b
        .ins()
        .icmp_imm(IntCC::UnsignedLessThanOrEqual, used, 16);
    lower.require(within);
    let head = lower.b.create_block();
    let body = lower.b.create_block();
    let accepted = lower.b.create_block();
    let failed = lower.b.create_block();
    let done = lower.b.create_block();
    lower.b.append_block_param(head, I64);
    let zero = lower.b.ins().iconst(I64, 0);
    lower.b.ins().jump(head, &[zero]);
    lower.b.switch_to_block(head);
    let i = lower.b.block_params(head)[0];
    let active = lower.b.ins().icmp(IntCC::UnsignedLessThan, i, used);
    lower.b.ins().brif(active, body, &[], done, &[]);
    lower.b.switch_to_block(body);
    // Inspect exactly the active byte in the packed result slot. The
    // observer confirms a fresh formatter result and the exact addressed
    // byte, never a speculative load from an uninitialized region.
    let address = lower.b.ins().iadd(ptr, i);
    let byte = lower.b.ins().uload8(I64, ir::MemFlags::new(), address, 0);
    let reply = direct(lower, write, &[byte]);
    let ok = lower.eq(reply, 0);
    lower.b.ins().brif(ok, accepted, &[], failed, &[]);
    lower.b.switch_to_block(accepted);
    let next = lower.b.ins().iadd_imm(i, 1);
    lower.b.ins().jump(head, &[next]);
    lower.b.switch_to_block(failed);
    let error = lower.eq(reply, -1);
    lower.require(error);
    let code = lower.b.ins().iconst(I64, 136);
    lower.b.ins().return_(&[code]);
    lower.b.switch_to_block(done);
    lower.b.ins().return_(&[status]);
}

fn caller(
    module: &mut ObjectModule,
    ctx: &mut cranelift_codegen::Context,
    abi: &PrivateFileFoldAbi<'_>,
    funcs: [Option<FuncId>; FUNCTION_COUNT],
    roots: [FuncId; 3],
    reporter: Option<ReportCalls>,
) -> Result<(), String> {
    let plan = abi.acquisition();
    let layout = AcquisitionLayout::validator(plan);
    let s = abi.scratch();
    let [init, step, finish] = roots.map(|id| module.declare_func_in_func(id, &mut ctx.func));
    let calls = Calls { init, step, finish };
    let report_refs = reporter.map(|r| {
        (
            module.declare_func_in_func(r.formatter, &mut ctx.func),
            module.declare_func_in_func(r.write, &mut ctx.func),
        )
    });
    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
    let slot = b.create_sized_stack_slot(ir::StackSlotData::new(
        ir::StackSlotKind::ExplicitSlot,
        reporter.map_or(s.slot_bytes, |r| r.slot_bytes),
        3,
    ));
    let blocks: Vec<_> = plan.blocks.iter().map(|_| b.create_block()).collect();
    for id in 0..plan.locals.len() {
        b.declare_var(Variable::from_u32(id as u32), I64);
    }
    let mut lower = Lower {
        b,
        module,
        functions: funcs,
    };
    let mut snapshot_sites = 0;
    let mut fold_sites = 0;
    for (id, block) in plan.blocks.iter().enumerate() {
        lower.b.switch_to_block(blocks[id]);
        for (index, op) in block.ops.iter().enumerate() {
            if id == plan.cutpoint.cleanup && index == 2 {
                let i = &plan.ids;
                if !matches!(op,FileValidatorOp::Base(Op::Drop{owner}) if *owner==i.main)
                    || !matches!(&block.ops[0],FileValidatorOp::Base(Op::FileClose{file,success}) if (*file,*success)==(i.file,i.closed))
                    || !matches!(&block.ops[1],FileValidatorOp::Base(Op::Drop{owner}) if *owner==i.probe)
                {
                    return Err("fold acquisition cleanup shape differs".into());
                }
                snapshot_sites += 1;
                snapshot(&mut lower, plan, slot);
            }
            validator_op(&mut lower, &layout, id, op)?;
        }
        match block.exit {
            Exit::Goto(next) => {
                lower.b.ins().jump(blocks[next], &[]);
            }
            Exit::Branch {
                condition,
                then_block,
                else_block,
            } => {
                let v = lower.value(condition);
                let ok = lower.b.ins().icmp_imm(IntCC::UnsignedLessThanOrEqual, v, 1);
                lower.require(ok);
                lower
                    .b
                    .ins()
                    .brif(v, blocks[then_block], &[], blocks[else_block], &[]);
            }
            Exit::TryOpenReadonly {
                path,
                file,
                error,
                ok_block,
                err_block,
            } => open_checked(
                &mut lower,
                &layout,
                path,
                file,
                error,
                blocks[ok_block],
                blocks[err_block],
            )?,
            Exit::Return(Some(status)) => {
                let v = lower.value(status);
                if status == Operand::Local(plan.ids.primary) {
                    if id != 25 {
                        return Err("fold application return outside post-cleanup".into());
                    }
                    fold_sites += 1;
                    let application = lower.b.create_block();
                    let transport = lower.b.create_block();
                    let ok = lower.b.ins().icmp_imm(IntCC::UnsignedLessThanOrEqual, v, 1);
                    lower.b.ins().brif(ok, application, &[], transport, &[]);
                    lower.b.switch_to_block(application);
                    let status = fold(&mut lower, plan, slot, s, calls);
                    if let Some((formatter, write)) = report_refs {
                        report(&mut lower, slot, s, formatter, write, status);
                    } else {
                        lower.b.ins().return_(&[status]);
                    }
                    lower.b.switch_to_block(transport);
                }
                let min = lower
                    .b
                    .ins()
                    .icmp_imm(IntCC::UnsignedGreaterThanOrEqual, v, 2);
                let max = lower.b.ins().icmp_imm(IntCC::UnsignedLessThanOrEqual, v, 7);
                let ok = lower.b.ins().band(min, max);
                lower.require(ok);
                let result = lower.b.ins().iadd_imm(v, 128);
                lower.b.ins().return_(&[result]);
            }
            _ => return Err("unexpected fold acquisition terminator".into()),
        }
    }
    if (snapshot_sites, fold_sites) != (1, 1) {
        return Err("fold cutpoints differ".into());
    }
    for (_, f) in lower.b.func.dfg.ext_funcs.iter_mut() {
        f.colocated = true;
    }
    lower.b.seal_all_blocks();
    lower.b.finalize();
    Ok(())
}

fn capture(
    before: &ir::Function,
    code: &CompiledCode,
    abi: &PrivateFileFoldAbi<'_>,
    roots: [FuncId; 3],
    funcs: [Option<FuncId>; FUNCTION_COUNT],
    reporter: Option<ReportCalls>,
) -> Result<Frame, String> {
    let slots = &before.sized_stack_slots;
    let (slot, data) = slots.iter().next().ok_or("missing fold scratch")?;
    let size = reporter.map_or(abi.scratch().slot_bytes, |r| r.slot_bytes);
    let report_ids = reporter.map(|r| [r.formatter, r.write]);
    if slots.len() != 1
        || data.kind != ir::StackSlotKind::ExplicitSlot
        || data.size != size
        || data.align_shift != 3
        || !code.dynamic_stackslot_offsets.is_empty()
        || code.sized_stackslot_offsets.len() != 1
        || code.frame_size > 64 * 1024
    {
        return Err("unexpected fold machine slot geometry".into());
    }
    let slot_offset = *code
        .sized_stackslot_offsets
        .get(slot)
        .ok_or("no finalized fold slot")?;
    if !slot_offset.is_multiple_of(8)
        || slot_offset
            .checked_add(size)
            .is_none_or(|n| n > code.frame_size)
    {
        return Err("fold scratch outside caller frame".into());
    }

    // Tie source roles to concrete direct CLIF call operands. Hidden return
    // addresses must refer to the one private slot and exact disjoint region.
    let mut counts = [0usize; 3];
    let mut report_counts = [0usize; 2];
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
            let ir::ExternalName::User(key) = &before.dfg.ext_funcs[func_ref].name else {
                return Err("foreign fold CLIF call".into());
            };
            let name = before
                .params
                .user_named_funcs()
                .get(*key)
                .ok_or("no fold CLIF identity")?;
            let id = FuncId::from_u32(name.index);
            if name.namespace != 0
                || (!roots.contains(&id)
                    && !funcs.contains(&Some(id))
                    && !report_ids.is_some_and(|ids| ids.contains(&id)))
            {
                return Err("unbound fold CLIF call".into());
            }
            if let Some(i) = report_ids.and_then(|ids| ids.iter().position(|f| *f == id)) {
                report_counts[i] += 1;
                let args = before.dfg.inst_args(inst);
                if args.len()
                    != if i == 0 {
                        1 + abi.scratch().state_words
                    } else {
                        1
                    }
                {
                    return Err("file fold report CLIF callback arity differs".into());
                }
                if i == 0 {
                    let ir::ValueDef::Result(def, _) = before.dfg.value_def(args[0]) else {
                        return Err("report hidden result operand lacks definition".into());
                    };
                    let ir::InstructionData::StackLoad {
                        opcode: ir::Opcode::StackAddr,
                        stack_slot,
                        offset,
                    } = before.dfg.insts[def]
                    else {
                        return Err(
                            "report hidden result operand not compiler stack address".into()
                        );
                    };
                    if stack_slot != slot || i32::from(offset) != abi.scratch().slot_bytes as i32 {
                        return Err("report hidden result region differs".into());
                    }
                }
            }
            if let Some(i) = roots.iter().position(|f| *f == id) {
                counts[i] += 1;
                let args = before.dfg.inst_args(inst);
                if args.len()
                    != [
                        abi.init_argument_words(),
                        abi.step_argument_words(),
                        abi.finish_argument_words(),
                    ][i]
                {
                    return Err("fold CLIF callback arity differs".into());
                }
                if i < 2 {
                    let ir::ValueDef::Result(def, _) = before.dfg.value_def(args[0]) else {
                        return Err("fold hidden result operand lacks definition".into());
                    };
                    let ir::InstructionData::StackLoad {
                        opcode: ir::Opcode::StackAddr,
                        stack_slot,
                        offset,
                    } = before.dfg.insts[def]
                    else {
                        return Err("fold hidden result operand not compiler stack address".into());
                    };
                    let expected = if i == 0 {
                        abi.scratch().committed_offset
                    } else {
                        abi.scratch().proposal_offset
                    };
                    if stack_slot != slot || i32::from(offset) != expected as i32 {
                        return Err("fold hidden result region differs".into());
                    }
                }
            }
        }
    }
    if counts != [1, usize::from(abi.acquisition().limit > 0), 1] {
        return Err("fold callback CLIF site count differs".into());
    }
    if report_counts != [usize::from(reporter.is_some()); 2] {
        return Err("file fold report CLIF site count differs".into());
    }
    let mut report_sites = [None; 2];
    let mut sites = [None; 4];
    let special = [Some(roots[0]), Some(roots[1]), Some(roots[2]), funcs[READ]];
    for r in code.buffer.relocs() {
        let FinalizedRelocTarget::ExternalName(ir::ExternalName::User(key)) = &r.target else {
            return Err("foreign fold relocation".into());
        };
        let name = before
            .params
            .user_named_funcs()
            .get(*key)
            .ok_or("missing fold relocation name")?;
        let id = FuncId::from_u32(name.index);
        let at = r.offset.checked_sub(1).ok_or("missing fold opcode")?;
        if name.namespace != 0
            || (!roots.contains(&id)
                && !funcs.contains(&Some(id))
                && !report_ids.is_some_and(|ids| ids.contains(&id)))
            || !matches!(r.kind, Reloc::X86CallPCRel4 | Reloc::X86CallPLTRel4)
            || r.addend != -4
            || code.code_buffer().get(at as usize..at as usize + 5) != Some(&[0xe8, 0, 0, 0, 0][..])
        {
            return Err("non-direct fold call".into());
        }
        if let Some(i) = report_ids.and_then(|ids| ids.iter().position(|f| *f == id))
            && report_sites[i].replace(at).is_some()
        {
            return Err("duplicate report machine call site".into());
        }
        if let Some(i) = special.iter().position(|f| *f == Some(id))
            && sites[i].replace(at).is_some()
        {
            return Err("duplicate fold machine call site".into());
        }
    }
    let [init, step, finish, read] = sites;
    let positive = abi.acquisition().limit > 0;
    if step.is_some() != positive || read.is_some() != positive {
        return Err("fold optional machine sites differ".into());
    }

    let state_types = abi
        .state_fields()
        .iter()
        .map(|(_, ty)| {
            Ok(match ty {
                Ty::I8 => StreamFixtureScalar::I8,
                Ty::I16 => StreamFixtureScalar::I16,
                Ty::I32 => StreamFixtureScalar::I32,
                Ty::I64 => StreamFixtureScalar::I64,
                Ty::U8 => StreamFixtureScalar::U8,
                Ty::U16 => StreamFixtureScalar::U16,
                Ty::U32 => StreamFixtureScalar::U32,
                Ty::U64 => StreamFixtureScalar::U64,
                Ty::Bool => StreamFixtureScalar::Bool,
                _ => return Err("unsupported fold state scalar"),
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let report_sites = match (reporter, report_sites) {
        (Some(_), [Some(formatter), Some(write)]) => Some([formatter, write]),
        (None, [None, None]) => None,
        _ => return Err("missing report machine site".into()),
    };
    Ok(Frame {
        report_sites,
        state_types,
        frame_size: code.frame_size,
        slot_offset,
        init_site: init.ok_or("no fold init")?,
        step_site: step,
        finish_site: finish.ok_or("no fold finish")?,
        read_site: read,
    })
}

pub(super) fn link_image(
    proof: &VerifiedFileFold,
    output: &Path,
    mode: u32,
) -> Result<(Vec<u8>, Frame), String> {
    let abi = proof.private_abi()?;
    let candidate = link_inner(&abi, None, output, mode)?;
    if candidate.1.report_sites.is_some() {
        return Err("file-only candidate unexpectedly contains reporter".into());
    }
    Ok(candidate)
}

fn link_inner(
    abi: &PrivateFileFoldAbi<'_>,
    report_abi: Option<&PrivateFileFoldReportAbi<'_>>,
    output: &Path,
    mode: u32,
) -> Result<(Vec<u8>, Frame), String> {
    let plan = abi.acquisition();
    file_validator::check(plan).map_err(|e| format!("fold acquisition: {e:?}"))?;
    if plan.path != file_acquisition_lower::PATH
        || plan.limit > 4096
        || abi.scratch().snapshot_bytes as u64 != plan.limit
    {
        return Err("not fixed bounded file fold".into());
    }
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "rable-private-file-fold", default_libcall_names())
            .map_err(|e| e.to_string())?,
    );
    let (roots, mut names, mut callee_stack) = emit_helpers(abi, &mut module)?;
    let mut imports = vec![
        NEW, PUSH, LEN, CAP, RELEASE, UTF8, FILE_OPEN, FILE_READ, FILE_CLOSE, PATH_VALID,
    ];
    if plan.limit != 0 {
        imports.push(READ)
    }
    let mut funcs = [None; FUNCTION_COUNT];
    let mut import_names = BTreeSet::new();
    for i in imports {
        let (name, n) = runtime_function(i);
        let mut sig = ir::Signature::new(isa::CallConv::SystemV);
        sig.params = vec![ir::AbiParam::new(I64); n];
        sig.returns.push(ir::AbiParam::new(I64));
        funcs[i] = Some(
            module
                .declare_function(name, Linkage::Import, &sig)
                .map_err(|e| e.to_string())?,
        );
        import_names.insert(name);
    }
    let reporter = if let Some(report_abi) = report_abi {
        let (formatter, named, stack) = emit_formatter(report_abi, &mut module)?;
        for (name, local) in named {
            if names.insert(name, local).is_some() {
                return Err("file fold report namespace overlap".into());
            }
        }
        callee_stack = callee_stack.max(stack);
        let mut sig = ir::Signature::new(isa::CallConv::SystemV);
        sig.params.push(ir::AbiParam::new(I64));
        sig.returns.push(ir::AbiParam::new(I64));
        let write_name = "rable_io_write_byte";
        let write = module
            .declare_function(write_name, Linkage::Import, &sig)
            .map_err(|e| e.to_string())?;
        import_names.insert(write_name);
        Some(ReportCalls {
            formatter,
            write,
            slot_bytes: report_abi.scratch().slot_bytes,
        })
    } else {
        None
    };
    let mut ctx = module.make_context();
    let mut sig = ir::Signature::new(isa::CallConv::SystemV);
    sig.returns.push(ir::AbiParam::new(I64));
    let main = module
        .declare_function("rable_main", Linkage::Export, &sig)
        .map_err(|e| e.to_string())?;
    ctx.func = ir::Function::with_name_signature(ir::UserFuncName::user(0, main.as_u32()), sig);
    caller(&mut module, &mut ctx, abi, funcs, roots, reporter)?;
    ctx.verify(module.isa()).map_err(|e| e.to_string())?;
    let before = ctx.func.clone();
    module
        .define_function(main, &mut ctx)
        .map_err(|e| e.to_string())?;
    let code = ctx.compiled_code().ok_or("no finalized fold caller")?;
    let frame = capture(&before, code, abi, roots, funcs, reporter)?;
    if callee_stack + 256 + frame.frame_size as usize > 2 * 1024 * 1024 {
        return Err("fold combined frame exceeds budget".into());
    }
    let bytes = module.finish().emit().map_err(|e| e.to_string())?;
    buffer_link::validate_object(&bytes, &import_names, &["rable_main"].into())?;
    let targets = names
        .keys()
        .cloned()
        .chain(import_names.iter().map(|s| s.to_string()))
        .collect();
    names.insert("rable_main".into(), true);
    let captures = capture_text(&bytes, &names, &targets)?;
    let runtime = buffer_link::compile_buffer_runtime_config(true, false, true, true)?;
    let io = reporter.map(|_| io_link::compile_runtime()).transpose()?;
    link_parts(&bytes, Some(&runtime), io.as_deref(), output)?;
    fs::set_permissions(output, fs::Permissions::from_mode(mode)).map_err(|e| e.to_string())?;
    let image = read_image(output)?;
    bind_text(&image, &captures)?;
    Ok((image, frame))
}

#[cfg(test)]
pub(super) fn image(proof: &VerifiedFileFold) -> Result<(Vec<u8>, Frame), String> {
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let output = dir.path().join("model-only-file-fold");
    link_image(proof, &output, 0o400)
}

/// A private, model-only image with non-executable mode and exact captured
/// report descriptor. No public admission or generated-process path.
#[cfg(test)]
pub(super) fn report_image(
    proof: &rable_logic::file_fold::VerifiedFileFoldReport,
) -> Result<(Vec<u8>, rable_semantics::FileFoldReportFrame), String> {
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let output = dir.path().join("model-only-file-fold-report");
    let abi = proof.private_abi()?;
    let (image, frame) = link_inner(abi.fold(), Some(&abi), &output, 0o400)?;
    Ok((image, report_frame(frame)?))
}

fn report_frame(frame: Frame) -> Result<rable_semantics::FileFoldReportFrame, String> {
    let [formatter_site, write_site] = frame.report_sites.ok_or("missing report descriptor")?;
    Ok(rable_semantics::FileFoldReportFrame {
        fold: rable_semantics::FileFoldFrame {
            frame_size: frame.frame_size,
            slot_offset: frame.slot_offset,
            state_types: frame.state_types,
            read_site: frame.read_site,
            init_site: frame.init_site,
            step_site: frame.step_site,
            finish_site: frame.finish_site,
        },
        formatter_site,
        write_site,
    })
}

/// Fresh proof-bound retained image for sampled build or fixed physical fixture.
/// No API accepts arbitrary input ELF bytes; the proof and original file are
/// kept live for the complete no-launch model gate and optional child test.
pub(super) struct ReportOriginal<'p> {
    pub(super) proof: &'p rable_logic::file_fold::VerifiedFileFoldReport,
    pub(super) image: Vec<u8>,
    pub(super) frame: rable_semantics::FileFoldReportFrame,
    pub(super) directory: tempfile::TempDir,
    pub(super) path: std::path::PathBuf,
    file: fs::File,
    id: (u64, u64),
    mode: u32,
}

impl<'p> ReportOriginal<'p> {
    #[cfg(test)]
    pub(super) fn new(
        proof: &'p rable_logic::file_fold::VerifiedFileFoldReport,
    ) -> Result<Self, String> {
        Self::new_in(
            proof,
            tempfile::tempdir().map_err(|e| e.to_string())?,
            0o500,
        )
    }
    pub(super) fn for_build(
        proof: &'p rable_logic::file_fold::VerifiedFileFoldReport,
        parent: &Path,
    ) -> Result<Self, String> {
        Self::new_in(
            proof,
            tempfile::tempdir_in(parent).map_err(|e| e.to_string())?,
            0o400,
        )
    }
    fn new_in(
        proof: &'p rable_logic::file_fold::VerifiedFileFoldReport,
        directory: tempfile::TempDir,
        mode: u32,
    ) -> Result<Self, String> {
        fs::set_permissions(directory.path(), fs::Permissions::from_mode(0o700))
            .map_err(|e| e.to_string())?;
        let path = directory.path().join("held-file-fold-report");
        let abi = proof.private_abi()?;
        let (image, frame) = link_inner(abi.fold(), Some(&abi), &path, mode)?;
        let path = fs::canonicalize(path).map_err(|e| e.to_string())?;
        let file = fs::File::open(&path).map_err(|e| e.to_string())?;
        let m = file.metadata().map_err(|e| e.to_string())?;
        let original = Self {
            proof,
            image,
            frame: report_frame(frame)?,
            directory,
            path,
            file,
            id: (m.dev(), m.ino()),
            mode,
        };
        original.check()?;
        Ok(original)
    }

    pub(super) fn check(&self) -> Result<(), String> {
        use std::os::unix::fs::FileExt;
        let m = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        let fd = self.file.metadata().map_err(|e| e.to_string())?;
        let parent = fs::canonicalize(self.directory.path()).map_err(|e| e.to_string())?;
        let parent_m = fs::symlink_metadata(self.directory.path()).map_err(|e| e.to_string())?;
        let meta_ok = |m: &fs::Metadata| {
            m.is_file()
                && m.nlink() == 1
                && (m.dev(), m.ino()) == self.id
                && m.len() == self.image.len() as u64
                && m.permissions().mode() & 0o7777 == self.mode
        };
        if !meta_ok(&m)
            || !meta_ok(&fd)
            || !parent_m.is_dir()
            || parent_m.permissions().mode() & 0o7777 != 0o700
            || self.path.parent() != Some(parent.as_path())
            || fs::canonicalize(&self.path).map_err(|e| e.to_string())? != self.path
            || read_image(&self.path)? != self.image
        {
            return Err("retained file fold report path or inode differs".into());
        }
        let mut bytes = vec![0; self.image.len()];
        self.file
            .read_exact_at(&mut bytes, 0)
            .map_err(|e| e.to_string())?;
        if bytes != self.image || !meta_ok(&self.file.metadata().map_err(|e| e.to_string())?) {
            return Err("retained file fold report fd differs".into());
        }
        Ok(())
    }
    pub(super) fn publish(mut self, output: &Path) -> Result<(), String> {
        if self.mode != 0o400 {
            return Err("not a held sampled report candidate".into());
        }
        self.check()?;
        self.file
            .set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(|e| e.to_string())?;
        self.mode = 0o500;
        self.check()?;
        // Never replace an existing file or symlink; candidate directory is
        // inside the canonical output parent for same-filesystem publication.
        fs::hard_link(&self.path, output).map_err(|e| format!("cannot publish file report: {e}"))
    }
}

/// The physical fixture gets one fresh retained original. There is no
/// conversion of model-only bytes or caller-provided image into this type.
use std::os::unix::fs::MetadataExt;
#[cfg(test)]
pub(super) struct Original<'p> {
    proof: &'p VerifiedFileFold,
    bytes: Vec<u8>,
    frame: Frame,
    directory: tempfile::TempDir,
    path: std::path::PathBuf,
    id: (u64, u64),
}
#[cfg(test)]
impl<'p> Original<'p> {
    pub(super) fn new(proof: &'p VerifiedFileFold) -> Result<Self, String> {
        let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
        let output = directory.path().join("held-file-fold");
        let (bytes, frame) = link_image(proof, &output, 0o500)?;
        let path = fs::canonicalize(output).map_err(|e| e.to_string())?;
        let m = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
        let original = Self {
            proof,
            bytes,
            frame,
            directory,
            path,
            id: (m.dev(), m.ino()),
        };
        original.check()?;
        Ok(original)
    }
    pub(super) fn check(&self) -> Result<(), String> {
        let m = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        if !m.is_file()
            || m.nlink() != 1
            || (m.dev(), m.ino()) != self.id
            || m.permissions().mode() & 0o7777 != 0o500
            || fs::canonicalize(&self.path).map_err(|e| e.to_string())? != self.path
            || self.path.parent()
                != Some(
                    fs::canonicalize(self.directory.path())
                        .map_err(|e| e.to_string())?
                        .as_path(),
                )
            || read_image(&self.path)? != self.bytes
        {
            return Err("held file fold identity differs".into());
        }
        Ok(())
    }
    pub(super) fn proof(&self) -> &VerifiedFileFold {
        self.proof
    }
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(super) fn path(&self) -> &Path {
        &self.path
    }
    pub(super) fn directory(&self) -> &Path {
        self.directory.path()
    }
    pub(super) fn descriptor(&self) -> rable_semantics::FileFoldFrame {
        rable_semantics::FileFoldFrame {
            frame_size: self.frame.frame_size,
            slot_offset: self.frame.slot_offset,
            state_types: self.frame.state_types.clone(),
            read_site: self.frame.read_site,
            init_site: self.frame.init_site,
            step_site: self.frame.step_site,
            finish_site: self.frame.finish_site,
        }
    }
}
