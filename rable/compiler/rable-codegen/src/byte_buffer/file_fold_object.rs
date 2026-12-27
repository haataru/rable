use super::*;
use cranelift_codegen::{CompiledCode, FinalizedRelocTarget, binemit::Reloc};
use rable_logic::file_fold::FileFoldRootIndices;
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
    let mut reachable = BTreeSet::new();
    let graph = graph_for_entry(&p, &p.functions[0], true)?;
    for i in 0..3 {
        let g = graph_for_entry(&p, &p.functions[i], true)?;
        if g.edges != graph.edges || g.order != graph.order {
            return Err("file fold inconsistent call graph".into());
        }
        reachable.extend(g.reachable);
    }
    let mut funcs = BTreeMap::new();
    let mut names = BTreeMap::new();
    for (i, f) in p.functions.iter().enumerate() {
        if reachable.contains(&i) != abi.reachable_function(&f.name) {
            return Err("file fold machine closure differs from proof".into());
        }
        if !reachable.contains(&i) {
            continue;
        }
        let mut sig = ir::Signature::new(isa::CallConv::SystemV);
        sig.params = vec![ir::AbiParam::new(I64); signature_words(f)?];
        sig.returns.push(ir::AbiParam::new(I64));
        let name = format!("rable_fn_{i}");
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
        [funcs[&0].0, funcs[&1].0, funcs[&2].0],
        names,
        *stack.iter().max().unwrap_or(&0),
    ))
}

fn caller(
    module: &mut ObjectModule,
    ctx: &mut cranelift_codegen::Context,
    abi: &PrivateFileFoldAbi<'_>,
    funcs: [Option<FuncId>; FUNCTION_COUNT],
    roots: [FuncId; 3],
) -> Result<(), String> {
    let plan = abi.acquisition();
    let layout = AcquisitionLayout::validator(plan);
    let s = abi.scratch();
    let [init, step, finish] = roots.map(|id| module.declare_func_in_func(id, &mut ctx.func));
    let calls = Calls { init, step, finish };
    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
    let slot = b.create_sized_stack_slot(ir::StackSlotData::new(
        ir::StackSlotKind::ExplicitSlot,
        s.slot_bytes,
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
                    fold(&mut lower, plan, slot, s, calls);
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
) -> Result<Frame, String> {
    let slots = &before.sized_stack_slots;
    let (slot, data) = slots.iter().next().ok_or("missing fold scratch")?;
    let size = abi.scratch().slot_bytes;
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
            if name.namespace != 0 || (!roots.contains(&id) && !funcs.contains(&Some(id))) {
                return Err("unbound fold CLIF call".into());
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
            || (!roots.contains(&id) && !funcs.contains(&Some(id)))
            || !matches!(r.kind, Reloc::X86CallPCRel4 | Reloc::X86CallPLTRel4)
            || r.addend != -4
            || code.code_buffer().get(at as usize..at as usize + 5) != Some(&[0xe8, 0, 0, 0, 0][..])
        {
            return Err("non-direct fold call".into());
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
    Ok(Frame {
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
    let (roots, mut names, callee_stack) = emit_helpers(&abi, &mut module)?;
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
    let mut ctx = module.make_context();
    let mut sig = ir::Signature::new(isa::CallConv::SystemV);
    sig.returns.push(ir::AbiParam::new(I64));
    let main = module
        .declare_function("rable_main", Linkage::Export, &sig)
        .map_err(|e| e.to_string())?;
    ctx.func = ir::Function::with_name_signature(ir::UserFuncName::user(0, main.as_u32()), sig);
    caller(&mut module, &mut ctx, &abi, funcs, roots)?;
    ctx.verify(module.isa()).map_err(|e| e.to_string())?;
    let before = ctx.func.clone();
    module
        .define_function(main, &mut ctx)
        .map_err(|e| e.to_string())?;
    let code = ctx.compiled_code().ok_or("no finalized fold caller")?;
    let frame = capture(&before, code, &abi, roots, funcs)?;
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
    link_parts(&bytes, Some(&runtime), None, output)?;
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

/// The physical fixture gets one fresh retained original. There is no
/// conversion of model-only bytes or caller-provided image into this type.
#[cfg(test)]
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
