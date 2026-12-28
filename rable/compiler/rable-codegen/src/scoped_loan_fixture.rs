//! Separate emitter and bounded model gate for the sealed scoped-loan ABI.
//! No generated application is executed by public build.
use super::*;
#[cfg(test)]
#[path = "scoped_loan_fixture_native.rs"]
mod native;
#[path = "scoped_loan_publication.rs"]
mod publication;
pub use publication::{ScopedLoanArtifactReport, build_scoped_loan_elf};
use rable_logic::{
    PreparedScopedLoanMachineLayout, ScopedLoanMachineAbi, ScopedLoanMachineFrame,
    ScopedLoanMachinePhase, ScopedLoanMachineRole, ScopedLoanMachineSite,
};
use rable_semantics::{
    ScopedMachineAccess, ScopedMachineEdge, ScopedMachineHelper, ScopedMachineObservation,
    model_closed_scoped_typed_elf,
};
fn parameters(abi: ScopedLoanMachineAbi) -> usize {
    usize::from(matches!(abi, ScopedLoanMachineAbi::LoanUnit { .. }))
}
fn abi(frame: &ScopedLoanMachineFrame) -> ComposedTypedAbi {
    match frame.abi() {
        ScopedLoanMachineAbi::EntryU8 => ComposedTypedAbi::EntryU8,
        ScopedLoanMachineAbi::LoanUnit { shape, param, .. } => ComposedTypedAbi::TakeReturnOwner {
            shape,
            param,
            return_local: param,
        },
    }
}
fn source_site(
    frame: &ScopedLoanMachineFrame,
    block: usize,
    op: Option<usize>,
) -> Result<ScopedLoanMachineSite, String> {
    Ok(ScopedLoanMachineSite {
        function: frame.function(),
        block: narrow(block)?,
        op: op.map(narrow).transpose()?,
    })
}
fn marker(
    lower: &mut Lower<'_, '_, '_>,
    frame: &ScopedLoanMachineFrame,
    at: ScopedLoanMachineSite,
    p: ScopedLoanMachinePhase,
) -> Result<(), String> {
    let m = frame.marker(at, p).ok_or("missing scoped marker")?;
    let phase = match p {
        ScopedLoanMachinePhase::Enter | ScopedLoanMachinePhase::LoanStart => {
            ComposedTypedPhase::Enter
        }
        ScopedLoanMachinePhase::Local => ComposedTypedPhase::Local,
        ScopedLoanMachinePhase::Call => ComposedTypedPhase::Call,
        ScopedLoanMachinePhase::Return => ComposedTypedPhase::Return,
        ScopedLoanMachinePhase::LoanEnd | ScopedLoanMachinePhase::Resume => {
            ComposedTypedPhase::Resume
        }
    };
    let word = lower.constant(u64::from(m.value));
    lower.source_loc(Tag::ComposedMarker(ComposedTypedMarkerSite {
        start: 0,
        end: 0,
        block: at.block,
        op: at.op,
        phase,
        value: m.value,
    }))?;
    lower
        .b
        .ins()
        .stack_store(word, lower.slot, frame.marker_offset() as i32);
    lower.b.set_srcloc(ir::SourceLoc::default());
    Ok(())
}
fn required(
    plan: &PreparedScopedLoanMachineLayout<'_>,
    live: &BTreeSet<usize>,
) -> Result<BTreeSet<P>, String> {
    let mut set = BTreeSet::new();
    use ByteSequenceInstruction as I;
    for &f in live {
        let body = &plan.graph().frames()[f];
        let frame = &plan.frames()[f];
        for &block in &body.schedule {
            for (op, inst) in body.blocks[block].instructions.iter().enumerate() {
                let ComposedByteInstruction::Local(inst) = inst else {
                    continue;
                };
                match inst {
                    I::Copy { .. } | I::Project { .. } | I::Move { .. } => {}
                    I::Empty { .. } => {
                        set.insert(P::New);
                    }
                    I::Reserve { .. } => {
                        set.insert(P::Cap);
                        if frame
                            .reserve_byte_target(source_site(frame, block, Some(op))?)
                            .ok_or("missing composed reserve target")?
                            > 0
                        {
                            set.insert(P::Grow);
                        }
                    }
                    I::Push { .. } => {
                        set.extend([P::Cap, P::Len, P::Push]);
                    }
                    I::At { .. } => {
                        set.extend([P::Len, P::Read]);
                    }
                    I::Len { .. } => {
                        set.insert(P::Len);
                    }
                    I::Drop { .. } => {
                        set.insert(P::Release);
                    }
                }
            }
        }
    }
    if !set.contains(&P::New) || !set.contains(&P::Release) {
        return Err("composed fixture has no closed owner operations".into());
    }
    Ok(set)
}

fn lower_scoped<'p, 'g>(
    module: &mut ObjectModule,
    ctx: &mut cranelift_codegen::Context,
    plan: &'p PreparedScopedLoanMachineLayout<'g>,
    frame: &'p ScopedLoanMachineFrame,
    functions: &BTreeMap<usize, FuncId>,
    runtime_ids: &'p [Option<FuncId>; 7],
) -> Result<Vec<Tag>, String> {
    let body = &plan.graph().frames()[usize::from(frame.function())];
    let runtime = runtime_ids.map(|id| {
        id.map(|id| {
            let reference = module.declare_func_in_func(id, &mut ctx.func);
            ctx.func.dfg.ext_funcs[reference].colocated = true;
            reference
        })
    });
    let helpers = functions
        .iter()
        .filter(|(function, _)| **function != usize::from(plan.entry()))
        .map(|(&function, &id)| {
            let reference = module.declare_func_in_func(id, &mut ctx.func);
            ctx.func.dfg.ext_funcs[reference].colocated = true;
            (function, (id, reference))
        })
        .collect::<BTreeMap<_, _>>();
    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
    let slot = b.create_sized_stack_slot(ir::StackSlotData::new(
        ir::StackSlotKind::ExplicitSlot,
        frame.explicit_frame_bytes(),
        3,
    ));
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    let blocks = body
        .schedule
        .iter()
        .map(|&id| (id, b.create_block()))
        .collect();
    b.switch_to_block(entry);
    let mut lower = Lower {
        b,
        plan: FramePlan::Scoped {
            graph: plan.graph(),
            frame,
        },
        slot,
        blocks,
        runtime_ids,
        runtime: &runtime,
        tags: Vec::new(),
        block: body.entry,
        op: 0,
        ordinal: 0,
    };
    for (local, s) in frame.slots().iter().enumerate() {
        if matches!(
            s.role(),
            ScopedLoanMachineRole::Owner { .. } | ScopedLoanMachineRole::Holder { .. }
        ) {
            lower.clear(local)?;
        }
    }
    if let ScopedLoanMachineAbi::LoanUnit { shape, param, .. } = frame.abi() {
        let [token] = lower.b.block_params(entry) else {
            return Err("composed formal arity differs".into());
        };
        let token = *token;
        let positive = lower.b.ins().icmp_imm(IntCC::SignedGreaterThan, token, 0);
        lower.require(positive);
        if lower.owner_shape(param as usize, false)? != shape as usize {
            return Err("composed formal shape differs".into());
        }
        lower.owner_store(param as usize, token)?;
        marker(
            &mut lower,
            frame,
            source_site(frame, body.entry, None)?,
            ScopedLoanMachinePhase::LoanStart,
        )?;
    } else if !lower.b.block_params(entry).is_empty() {
        return Err("unexpected composed entry arguments".into());
    }
    marker(
        &mut lower,
        frame,
        source_site(frame, body.entry, None)?,
        ScopedLoanMachinePhase::Enter,
    )?;
    lower.b.ins().jump(lower.blocks[&body.entry], &[]);
    for &block in &body.schedule {
        lower.block = block;
        lower.b.switch_to_block(lower.blocks[&block]);
        let b = &body.blocks[block];
        for (index, instruction) in b.instructions.iter().enumerate() {
            lower.op = index;
            lower.ordinal = 0;
            let at = source_site(frame, block, Some(index))?;
            match instruction {
                ComposedByteInstruction::Local(op) => {
                    lower.local_op(op)?;
                    marker(&mut lower, frame, at, ScopedLoanMachinePhase::Local)?;
                }
                ComposedByteInstruction::OwnerCall { .. } => {
                    return Err("owner call outside scoped ABI".into());
                }
                ComposedByteInstruction::TextLen { .. }
                | ComposedByteInstruction::TextAppend { .. }
                | ComposedByteInstruction::TextAt { .. }
                | ComposedByteInstruction::IntoBytes { .. }
                | ComposedByteInstruction::TextMove { .. }
                | ComposedByteInstruction::TextDrop { .. } => {
                    return Err("text instruction outside composed native vector profile".into());
                }
                ComposedByteInstruction::ScopedCall { callee, args, dest } => {
                    let call = frame.call(at).ok_or("missing scoped call")?;
                    let target = &plan.frames()[*callee];
                    use rable_mir::owned_sequence::{CallDest, LoanMode};
                    let lender = match (call.mode, args.as_slice(), *dest) {
                        (
                            LoanMode::Shared,
                            [rable_logic::ScopedByteCallArg::Share(local)],
                            CallDest::Unit,
                        )
                        | (
                            LoanMode::Exclusive,
                            [rable_logic::ScopedByteCallArg::Mut(local)],
                            CallDest::Unit,
                        ) => *local,
                        _ => return Err("scoped arguments differ".into()),
                    };
                    if usize::from(call.callee) != *callee
                        || usize::from(call.lender) != lender
                        || target.abi()
                            != (ScopedLoanMachineAbi::LoanUnit {
                                mode: call.mode,
                                shape: call.shape,
                                param: call.holder,
                            })
                        || !matches!(frame.slots()[lender].role(),ScopedLoanMachineRole::Owner{shape,mutable} if shape==usize::from(call.shape) && (call.mode==LoanMode::Shared || mutable))
                    {
                        return Err("scoped lender or formal differs".into());
                    }
                    let (id, reference) = *helpers.get(callee).ok_or("missing scoped helper")?;
                    let token = lower.handle(lender, call.mode == LoanMode::Exclusive)?;
                    marker(&mut lower, frame, at, ScopedLoanMachinePhase::Call)?;
                    lower.clear(lender)?;
                    lower.source_loc(Tag::Helper {
                        id,
                        site: ComposedTypedCallSite {
                            offset: 0,
                            block: at.block,
                            op: at.op.ok_or("missing scoped op")?,
                            callee: call.callee,
                            take: Some(call.lender),
                            dest: call.lender,
                        },
                    })?;
                    let inst = lower.b.ins().call(reference, &[token]);
                    lower.b.set_srcloc(ir::SourceLoc::default());
                    let [result] = lower.b.inst_results(inst) else {
                        return Err("scoped hidden token ABI".into());
                    };
                    let result = *result;
                    let identical = lower.b.ins().icmp(IntCC::Equal, result, token);
                    lower.require(identical);
                    lower.vacant(lender)?;
                    lower.owner_store(lender, result)?;
                    marker(&mut lower, frame, at, ScopedLoanMachinePhase::LoanEnd)?;
                    marker(&mut lower, frame, at, ScopedLoanMachinePhase::Resume)?;
                }
            }
        }
        let at = source_site(frame, block, None)?;
        match &b.exit {
            ComposedByteExit::Goto(next) => {
                lower.b.ins().jump(lower.blocks[next], &[]);
            }
            ComposedByteExit::Branch {
                condition,
                then_block,
                else_block,
            } => {
                let (shape, bytes) = lower.operand(condition)?;
                if !lower.shape_is(shape, Ty::Bool) {
                    return Err("composed branch is not Bool".into());
                }
                let [v] = bytes.as_slice() else {
                    return Err("composed branch width differs".into());
                };
                lower.b.ins().brif(
                    *v,
                    lower.blocks[then_block],
                    &[],
                    lower.blocks[else_block],
                    &[],
                );
            }
            ComposedByteExit::ReturnScalar(operand) => {
                if frame.abi() != ScopedLoanMachineAbi::EntryU8 {
                    return Err("composed scalar return outside entry".into());
                }
                let (shape, bytes) = lower.operand(operand)?;
                if !lower.shape_is(shape, Ty::U8) {
                    return Err("composed entry result not u8".into());
                }
                let [v] = bytes.as_slice() else {
                    return Err("composed entry return width differs".into());
                };
                for (i, s) in frame.slots().iter().enumerate() {
                    if matches!(
                        s.role(),
                        ScopedLoanMachineRole::Owner { .. } | ScopedLoanMachineRole::Holder { .. }
                    ) {
                        lower.vacant(i)?;
                    }
                }
                marker(&mut lower, frame, at, ScopedLoanMachinePhase::Return)?;
                lower.b.ins().return_(&[*v]);
            }
            ComposedByteExit::ReturnOwner(_) => {
                return Err("source owner return outside scoped ABI".into());
            }
            ComposedByteExit::TryFromUtf8 { .. } => {
                return Err("text conversion outside composed native vector profile".into());
            }
            ComposedByteExit::Mutation(_) => {
                return Err("mutation outside scoped native profile".into());
            }
            ComposedByteExit::ReturnUnit => {
                let holder = frame
                    .return_holder(at)
                    .ok_or("scoped unit return holder absent")?
                    as usize;
                let token = lower.handle(holder, false)?;
                for (i, s) in frame.slots().iter().enumerate() {
                    if i != holder
                        && matches!(
                            s.role(),
                            ScopedLoanMachineRole::Owner { .. }
                                | ScopedLoanMachineRole::Holder { .. }
                        )
                    {
                        lower.vacant(i)?;
                    }
                }
                marker(&mut lower, frame, at, ScopedLoanMachinePhase::Return)?;
                lower.clear(holder)?;
                lower.b.ins().return_(&[token]);
            }
        }
    }
    lower.b.seal_all_blocks();
    lower.b.finalize();
    Ok(lower.tags)
}

fn object_scoped(
    plan: &PreparedScopedLoanMachineLayout<'_>,
) -> Result<(Vec<u8>, Vec<CapturedFrame>), String> {
    // Emit only the exact reachable closure. The initial fixture profile
    // rejects dormant helpers instead of supplying machine authority for them.
    let mut pending = vec![usize::from(plan.entry())];
    let mut live = BTreeSet::new();
    while let Some(function) = pending.pop() {
        if !live.insert(function) {
            continue;
        }
        let body = plan
            .graph()
            .frames()
            .get(function)
            .ok_or("missing scoped body")?;
        let frame = &plan.frames()[function];
        for &block in &body.schedule {
            for (index, instruction) in body.blocks[block].instructions.iter().enumerate() {
                if let ComposedByteInstruction::ScopedCall { callee, .. } = instruction {
                    let bound = frame
                        .call(source_site(frame, block, Some(index))?)
                        .ok_or("scoped closure call missing")?;
                    if usize::from(bound.callee) != *callee {
                        return Err("scoped closure target changed".into());
                    }
                    pending.push(*callee);
                }
            }
        }
    }
    if live.len() != plan.frames().len() {
        return Err("dormant scoped helper outside private fixture".into());
    }
    let imports = required(plan, &live)?;
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "rable-private-scoped-loan", default_libcall_names())
            .map_err(|e| e.to_string())?,
    );
    let mut functions = BTreeMap::new();
    let mut signatures = BTreeMap::new();
    for &function in &live {
        let frame = &plan.frames()[function];
        let mut sig = ir::Signature::new(isa::CallConv::SystemV);
        sig.params = vec![ir::AbiParam::new(I64); parameters(frame.abi())];
        sig.returns.push(ir::AbiParam::new(I64));
        let id = module
            .declare_function(
                &symbol(frame.function(), plan.entry()),
                if frame.function() == plan.entry() {
                    Linkage::Export
                } else {
                    Linkage::Local
                },
                &sig,
            )
            .map_err(|e| e.to_string())?;
        functions.insert(function, id);
        signatures.insert(function, sig);
    }
    let mut runtime_ids = [None; 7];
    for (index, (op, i)) in PRIMITIVES.into_iter().enumerate() {
        if !imports.contains(&op) {
            continue;
        }
        let (name, arity) = buffer_link::FUNCTIONS[i];
        let mut sig = ir::Signature::new(isa::CallConv::SystemV);
        sig.params = vec![ir::AbiParam::new(I64); arity];
        sig.returns.push(ir::AbiParam::new(I64));
        runtime_ids[index] = Some(
            module
                .declare_function(name, Linkage::Import, &sig)
                .map_err(|e| e.to_string())?,
        );
    }
    let mut captured = Vec::new();
    for &function in &live {
        let id = functions[&function];
        let frame = &plan.frames()[function];
        let mut ctx = module.make_context();
        ctx.func = ir::Function::with_name_signature(
            ir::UserFuncName::user(0, id.as_u32()),
            signatures[&function].clone(),
        );
        let tags = lower_scoped(&mut module, &mut ctx, plan, frame, &functions, &runtime_ids)?;
        let before = ctx.func.clone();
        ctx.verify(module.isa()).map_err(|e| e.to_string())?;
        module
            .define_function(id, &mut ctx)
            .map_err(|e| e.to_string())?;
        captured.push(capture_frame(
            frame.function(),
            frame.explicit_frame_bytes(),
            frame.marker_offset(),
            abi(frame),
            &FramePlan::Scoped {
                graph: plan.graph(),
                frame,
            },
            &before,
            ctx.compiled_code()
                .ok_or("composed compiled frame absent")?,
            &tags,
        )?);
    }
    let bytes = module.finish().emit().map_err(|e| e.to_string())?;
    buffer_link::validate_object(
        &bytes,
        &PRIMITIVES
            .into_iter()
            .filter(|(p, _)| imports.contains(p))
            .map(|(_, i)| buffer_link::FUNCTIONS[i].0)
            .collect(),
        &["rable_main"].into(),
    )?;
    for c in &captured {
        c.bind(&bytes, plan.entry(), false)?;
    }
    Ok((bytes, captured))
}

type ScopedDescriptor = (
    ComposedTypedFixturePlan,
    Vec<ScopedMachineHelper>,
    Vec<ScopedMachineEdge>,
);
fn scoped_descriptor(
    plan: &PreparedScopedLoanMachineLayout<'_>,
    captured: Vec<CapturedFrame>,
) -> Result<ScopedDescriptor, String> {
    let mut shapes = Vec::new();
    for shape in 0..plan.graph().verified_module().module().shapes.len() {
        let l = plan.graph().layout(shape).ok_or("missing composed shape")?;
        shapes.push(TypedGraphShape {
            shape: narrow(shape)?,
            width: narrow(l.stride() as usize)?,
            bool_lanes: l
                .leaves()
                .iter()
                .filter(|leaf| leaf.ty() == &Ty::Bool)
                .map(|leaf| narrow(leaf.offset() as usize))
                .collect::<Result<Vec<_>, _>>()?,
        });
    }
    let mut helpers = Vec::new();
    let mut edges = Vec::new();
    let mut frames = Vec::new();
    for mut c in captured {
        let f = &plan.frames()[usize::from(c.frame.function)];
        if let ScopedLoanMachineAbi::LoanUnit { mode, shape, param } = f.abi() {
            helpers.push(ScopedMachineHelper {
                function: f.function(),
                holder: param,
                shape,
                access: match mode {
                    rable_mir::owned_sequence::LoanMode::Shared => ScopedMachineAccess::Shared,
                    rable_mir::owned_sequence::LoanMode::Exclusive => {
                        ScopedMachineAccess::Exclusive
                    }
                },
            });
        }
        let mut ordinary = Vec::new();
        for m in c.frame.markers {
            let at = ScopedLoanMachineSite {
                function: f.function(),
                block: m.block,
                op: m.op,
            };
            let source = f
                .markers()
                .find(|s| s.site == at && s.value == m.value)
                .ok_or("captured scoped marker source absent")?;
            if !matches!(
                source.phase,
                ScopedLoanMachinePhase::LoanStart | ScopedLoanMachinePhase::LoanEnd
            ) {
                ordinary.push(m);
                continue;
            }
            edges.push(ScopedMachineEdge {
                function: f.function(),
                block: m.block,
                op: m.op,
                start: m.start,
                end: m.end,
                value: m.value,
                begin: source.phase == ScopedLoanMachinePhase::LoanStart,
            });
        }
        c.frame.markers = ordinary;
        frames.push(c.frame);
    }
    Ok((
        ComposedTypedFixturePlan {
            entry: plan.entry(),
            frames,
            shapes,
            max_growth_responses: narrow(plan.max_growth_responses())?,
            event_bound: plan.event_bound(),
            max_depth: plan.max_depth(),
            max_activations: plan.max_activations(),
        },
        helpers,
        edges,
    ))
}

pub(crate) fn compare_complete(
    plan: &PreparedScopedLoanMachineLayout<'_>,
    descriptor: &ComposedTypedFixturePlan,
    report: &rable_logic::ComposedByteReport,
    actual: &ScopedMachineObservation,
    status: u8,
) -> Result<(), String> {
    use rable_logic::ComposedByteEvent as E;
    use rable_semantics::{
        ComposedTypedEvent as M, ResourceGraphEvent as G, ResourceGraphValue as V,
        TypedSampleCopyObservation,
    };
    if actual.machine.elf.exit != status
        || actual.machine.elf.exit_arg != u64::from(status)
        || actual.machine.allocations_consumed != report.responses_consumed
        || actual.machine.unused_allocations != report.unused_responses
    {
        return Err("scoped completion mismatch".into());
    }
    let mut boundaries = actual
        .machine
        .events
        .iter()
        .enumerate()
        .filter_map(|(i, e)| match e {
            M::Boundary(b) => Some((i, b)),
            _ => None,
        });
    let mut loans = actual.loans.iter();
    let mut last_position = 0;
    let mut prior = &[][..];
    let mut expected_primitives = Vec::new();
    let mut copies = BTreeMap::new();
    let module = plan.graph().verified_module().module();
    for step in &report.steps {
        let at = step.site;
        let phase = match &step.event {
            E::LoanStart { binding, before }
            | E::LoanEnd {
                binding,
                after: before,
            } => {
                let edge = loans.next().ok_or("missing actual loan edge")?;
                let b = &edge.binding;
                let start = matches!(step.event, E::LoanStart { .. });
                let physical = if start {
                    ScopedLoanMachineSite {
                        function: narrow(binding.holder.function)?,
                        block: narrow(plan.graph().frames()[binding.holder.function].entry)?,
                        op: None,
                    }
                } else {
                    ScopedLoanMachineSite {
                        function: narrow(at.function)?,
                        block: narrow(at.site.block)?,
                        op: at.site.op.map(narrow).transpose()?,
                    }
                };
                let phase = if start {
                    ScopedLoanMachinePhase::LoanStart
                } else {
                    ScopedLoanMachinePhase::LoanEnd
                };
                let sealed = plan.frames()[usize::from(physical.function)]
                    .marker(physical, phase)
                    .ok_or("missing proof-bound loan marker")?;
                let hidden = if start {
                    actual.machine.resource_events.iter().filter(|e|matches!(e,G::Enter{activation,function,arguments,..} if *activation==b.callee && *function==b.helper.function && arguments.as_slice()==[V::Owner(b.owner)])).count()
                } else {
                    actual.machine.resource_events.iter().filter(|e|matches!(e,G::Return{activation,function,result,..} if *activation==b.callee && *function==b.helper.function && *result==V::Owner(b.owner))).count()
                };
                if hidden != 1
                    || (
                        edge.edge.function,
                        edge.edge.block,
                        edge.edge.op,
                        edge.edge.value,
                    ) != (physical.function, physical.block, physical.op, sealed.value)
                    || edge.edge.begin != start
                    || b.caller != binding.lender.activation as u64
                    || b.callee != binding.holder.activation as u64
                    || usize::from(b.lender) != binding.lender.local
                    || usize::from(b.helper.holder) != binding.holder.local
                    || usize::from(b.helper.function) != binding.holder.function
                    || usize::from(b.helper.shape) != binding.shape
                    || b.owner != binding.identity + 1
                    || b.owner != edge.snapshot.id
                    || b.helper.access
                        != match binding.mode {
                            rable_mir::owned_sequence::LoanMode::Shared => {
                                ScopedMachineAccess::Shared
                            }
                            rable_mir::owned_sequence::LoanMode::Exclusive => {
                                ScopedMachineAccess::Exclusive
                            }
                        }
                    || usize::from(b.call.block) != at.site.block
                    || Some(usize::from(b.call.op)) != at.site.op
                    || edge.snapshot.capacity != before.byte_capacity
                    || edge.snapshot.bytes != before.initialized
                    || edge.ordinary_events_before != last_position
                {
                    return Err("actual scoped edge differs from mathematical history".into());
                }
                last_position = edge.ordinary_events_before;
                prior = &step.live;
                continue;
            }
            E::ScopedEnter { .. } => ComposedTypedPhase::Enter,
            E::ScopedCall { .. } => ComposedTypedPhase::Call,
            E::ScopedReturn { .. } => ComposedTypedPhase::Return,
            E::ScopedResume { .. } => ComposedTypedPhase::Resume,
            E::Operation(_) => ComposedTypedPhase::Local,
            _ => return Err("unexpected scoped byte event".into()),
        };
        let (position, b) = boundaries.next().ok_or("missing actual scoped boundary")?;
        if position < last_position
            || b.activation != at.activation as u64
            || usize::from(b.function) != at.function
            || usize::from(b.site.block) != at.site.block
            || b.site.op.map(usize::from) != at.site.op
            || b.site.phase != phase
            || b.live.len() != step.live.len()
            || b.owners.len() != step.live.len()
        {
            return Err("actual scoped site or owner extent differs".into());
        }

        let frame = descriptor
            .frames
            .iter()
            .find(|f| f.function == b.function)
            .ok_or("missing actual frame descriptor")?;
        if !frame.markers.contains(&b.site) {
            return Err("actual ordinary marker outside descriptor".into());
        }
        let primitives = actual
            .machine
            .events
            .get(last_position..position)
            .ok_or("scoped primitive group chronology differs")?;
        let copy = if let E::Operation(event) = &step.event {
            expected_primitives.extend(crate::composed_typed_compare::compare_scoped_local_group(
                module,
                prior,
                step,
                &frame.primitives,
                event,
                primitives,
            )?);
            crate::composed_typed_compare::copy_write(module, step, event)?
        } else {
            if !primitives.is_empty() {
                return Err("extra primitive at scoped phase".into());
            }
            None
        };
        let destination = copy
            .as_ref()
            .map(|(local, _)| (at.activation as u64, b.function, *local as u16));
        if let Some((_, value)) = copy {
            copies.insert(destination.ok_or("missing Copy destination")?, value);
        }
        let expected_copies = copies
            .iter()
            .map(|(&(activation, function, local), value)| {
                Ok(rable_semantics::ComposedTypedCopyBinding {
                    activation,
                    function,
                    copy: TypedSampleCopyObservation {
                        local,
                        shape: narrow(value.shape)?,
                        bytes: value.bytes.clone(),
                        freshly_written: vec![
                            destination == Some((activation, function, local));
                            value.bytes.len()
                        ],
                    },
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        if b.copies != expected_copies {
            return Err("scoped complete Copy snapshot differs".into());
        }
        if phase == ComposedTypedPhase::Return {
            copies.retain(|(a, _, _), _| *a != at.activation as u64);
        }
        prior = &step.live;
        last_position = position + 1;
        for o in &step.live {
            let id = o.owner.identity + 1;
            if !b.owners.iter().any(|a| {
                a.id == id
                    && a.activation == o.activation as u64
                    && usize::from(a.function) == o.function
                    && usize::from(a.local) == o.owner.local
                    && usize::from(a.shape) == o.owner.shape
            }) || !b.live.iter().any(|a| {
                a.id == id && a.capacity == o.owner.byte_capacity && a.bytes == o.owner.initialized
            }) {
                return Err("actual scoped snapshot differs".into());
            }
        }
    }
    if actual
        .machine
        .resource_events
        .iter()
        .filter(|e| matches!(e, G::Primitive { .. }))
        .ne(expected_primitives.iter())
    {
        return Err("scoped raw primitive history differs".into());
    }
    if boundaries.next().is_some()
        || loans.next().is_some()
        || last_position != actual.machine.events.len()
        || !copies.is_empty()
    {
        return Err("extra scoped markers".into());
    }
    Ok(())
}
// Cross-check the independently executed source reference for every completed
// source transition, including the prefix of each missing-response schedule.
fn compare_reference(
    plan: &PreparedScopedLoanMachineLayout<'_>,
    byte: &rable_logic::ComposedByteReport,
    reference: &rable_semantics::owned_sequence_reference::ModuleReport,
) -> Result<(), String> {
    compare_reference_graph(plan.graph(), byte, reference)
}
pub(crate) fn compare_reference_graph(
    graph: &rable_logic::PreparedScopedLoanByteGraph<'_>,
    byte: &rable_logic::ComposedByteReport,
    reference: &rable_semantics::owned_sequence_reference::ModuleReport,
) -> Result<(), String> {
    use rable_logic::{
        ByteSequenceEvent as B, ComposedByteEvent as E, ComposedByteReturn as BR,
        ScopedByteArgument as BA,
    };
    use rable_semantics::owned_sequence_reference::{
        Event as N, ModuleArgument as RA, ModuleEvent as M, ModuleResult as RR, ModuleSite,
    };
    let module = graph.verified_module().module();
    if reference.steps.len() != byte.steps.len()
        || byte.responses_consumed != reference.reserves_consumed
        || reference.live.len() != byte.live.len()
    {
        return Err("scoped reference prefix extent differs".into());
    }
    let live = |rs: &[rable_semantics::owned_sequence_reference::ModuleSnapshot],
                bs: &[rable_logic::ComposedByteOwner]|
     -> Result<(), String> {
        if rs.len() != bs.len() {
            return Err("independent owner extent differs".into());
        }
        for r in rs {
            let owner = crate::composed_typed_compare::snapshot(module, &r.owner)?;
            if !bs.iter().any(|b| {
                b.function == r.function && b.activation == r.activation && b.owner == owner
            }) {
                return Err("independent owner bytes differ".into());
            }
        }
        Ok(())
    };

    let arguments = |rs: &[RA], bs: &[BA]| -> Result<bool, String> {
        if rs.len() != bs.len() {
            return Ok(false);
        }
        for (r, b) in rs.iter().zip(bs) {
            let found = match (r, b) {
                (RA::Copy(x), BA::Copy(y)) => crate::composed_typed_compare::pack(module, x)? == *y,
                (RA::Take(x), BA::Take(y))
                | (RA::Share(x), BA::Share(y))
                | (RA::Mut(x), BA::Mut(y)) => {
                    crate::composed_typed_compare::snapshot(module, x)? == *y
                }
                _ => false,
            };
            if !found {
                return Ok(false);
            }
        }
        Ok(true)
    };
    let value = |r: &RR, b: &BR| -> Result<bool, String> {
        Ok(match (r, b) {
            (RR::Unit, BR::Unit) => true,
            (RR::Copy(x), BR::Copy(y)) => crate::composed_typed_compare::pack(module, x)? == *y,
            (RR::Owner(x), BR::Owner(y)) => {
                crate::composed_typed_compare::snapshot(module, x)? == *y
            }
            _ => false,
        })
    };
    let caller = |r: Option<ModuleSite>, b: Option<rable_logic::SequenceModuleSite>| {
        r.map(|s| (s.function, s.activation, s.block, s.op))
            == b.map(|s| (s.function, s.activation, s.site.block, s.site.op))
    };
    for (r, b) in reference.steps.iter().zip(&byte.steps) {
        if (r.site.function, r.site.activation, r.site.block, r.site.op)
            != (
                b.site.function,
                b.site.activation,
                b.site.site.block,
                b.site.site.op,
            )
        {
            return Err("scoped reference site differs".into());
        }
        live(&r.live, &b.live)?;
        match (&r.event, &b.event) {
            (
                M::Enter {
                    caller: c,
                    arguments: a,
                },
                E::ScopedEnter {
                    caller: d,
                    arguments: b,
                },
            ) if caller(*c, *d) && arguments(a, b)? => (),
            (
                M::Resume {
                    callee_activation: a,
                    dest: d,
                    value: r,
                },
                E::ScopedResume {
                    callee_activation: b,
                    dest: e,
                    value: y,
                },
            ) if a == b && d == e && value(r, y)? => (),
            (
                M::Call {
                    callee,
                    callee_activation,
                    dest,
                    arguments: a,
                },
                E::ScopedCall {
                    callee: c,
                    callee_activation: b,
                    dest: d,
                    arguments: z,
                },
            ) if (callee, callee_activation, dest) == (c, b, d) && arguments(a, z)? => (),
            (
                M::Return {
                    caller: c,
                    arguments: a,
                    value: r,
                    relation_holds: true,
                },
                E::ScopedReturn {
                    caller: d,
                    arguments: b,
                    value: y,
                },
            ) if caller(*c, *d) && arguments(a, b)? && value(r, y)? => (),
            (
                M::LoanStart { binding, before },
                E::LoanStart {
                    binding: bound,
                    before: bytes,
                },
            )
            | (
                M::LoanEnd {
                    binding,
                    after: before,
                },
                E::LoanEnd {
                    binding: bound,
                    after: bytes,
                },
            ) => {
                let tuple = |p: rable_semantics::owned_sequence_reference::ModuleLoanPlace| {
                    (p.function, p.activation, p.local)
                };
                if tuple(binding.lender)
                    != (
                        bound.lender.function,
                        bound.lender.activation,
                        bound.lender.local,
                    )
                    || tuple(binding.holder)
                        != (
                            bound.holder.function,
                            bound.holder.activation,
                            bound.holder.local,
                        )
                    || binding.shape != bound.shape
                    || binding.mode != bound.mode
                    || binding.identity.generation() != bound.identity
                    || crate::composed_typed_compare::snapshot(module, before)? != *bytes
                {
                    return Err("independent reference loan differs".into());
                }
            }
            (M::Operation(op), E::Operation(value)) => {
                let exact = match (op, value) {
                    (N::Copy { dest: a, value: x }, B::Copy { dest: b, value: y }) => {
                        a == b && crate::composed_typed_compare::pack(module, x)? == *y
                    }
                    (
                        N::Project {
                            source: a,
                            field: f,
                            dest: d,
                            value: x,
                        },
                        B::Project {
                            source: b,
                            field: g,
                            dest: e,
                            value: y,
                        },
                    ) => {
                        (a, f, d) == (b, g, e)
                            && crate::composed_typed_compare::pack(module, x)? == *y
                    }
                    (
                        N::At {
                            owner: a,
                            index: i,
                            dest: d,
                            value: x,
                        },
                        B::At {
                            owner: b,
                            index: j,
                            dest: e,
                            value: y,
                        },
                    ) => {
                        (a, i, d) == (b, j, e)
                            && crate::composed_typed_compare::pack(module, x)? == *y
                    }
                    (N::Empty { owner: a }, B::Empty { owner: b }) => a == b,
                    (
                        N::Reserve {
                            owner: a,
                            target: x,
                            response: r,
                            success: s,
                        },
                        B::Reserve {
                            owner: b,
                            target: y,
                            response: t,
                            success: u,
                        },
                    ) => (a, x, r, s) == (b, y, t, u),
                    (
                        N::Push {
                            owner: a,
                            value: x,
                            success: s,
                        },
                        B::Push {
                            owner: b,
                            value: y,
                            success: t,
                        },
                    ) => a == b && s == t && crate::composed_typed_compare::pack(module, x)? == *y,
                    (
                        N::Len {
                            owner: a,
                            dest: d,
                            length: x,
                        },
                        B::Len {
                            owner: b,
                            dest: e,
                            length: y,
                        },
                    ) => (a, d, x) == (b, e, y),
                    (
                        N::Move {
                            source: a,
                            dest: d,
                            id,
                        },
                        B::Move {
                            source: b,
                            dest: e,
                            identity,
                        },
                    ) => a == b && d == e && id.generation() == *identity,
                    (N::Drop { retired }, B::Drop { retired: bytes }) => {
                        let typed = crate::composed_typed_compare::snapshot(module, retired)?;
                        typed.local == bytes.local
                            && typed.identity == bytes.identity
                            && typed.shape == bytes.shape
                            && typed.byte_capacity == bytes.byte_capacity
                            && typed.initialized == bytes.initialized
                    }
                    _ => false,
                };
                if !exact {
                    return Err("independent reference operation differs".into());
                }
            }
            _ => return Err("independent reference phase differs".into()),
        }
    }
    live(&reference.live, &byte.live)
}
#[cfg(test)]
pub(crate) const SOURCE: &str = r#"
#[verified] fn fill(v:&mut Vec<i16>) effects [Alloc] ensures{true}
{
 let ready:bool=vec_try_reserve(v,2);
 if ready {let appended:bool=vec_try_push(v,-32768);} else {}
 return;
}
#[verified] fn inspect(v:&Vec<i16>) effects [Alloc] ensures{true}
{
 let first:i16=vec_at(v,0);
 let mut temporary:Vec<i16>=vec_empty::<i16>();
 fill(&mut temporary);
 let n:u64=vec_len(&temporary);
 vec_drop(temporary);return;
}
#[verified] fn main()->u8 effects [Alloc] ensures{result==17 || result==42}
{
 let mut values:Vec<i16>=vec_empty::<i16>();
 let peer:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut values,1);
 if ready{} else {vec_drop(peer);vec_drop(values);return 17;}
 let added:bool=vec_try_push(&mut values,32767);
 inspect(&values);
 fill(&mut values);
 let n:u64=vec_len(&values);
 vec_drop(values);vec_drop(peer);return 42;
}
"#;

#[cfg(test)]
#[test]
fn private_scoped_loan_machine_compares_all_histories_without_host_execution() {
    use rable_logic::{
        ComposedByteCompletion, SequenceByteError, evaluate_scoped_loan_byte_graph,
        prepare_scoped_loan_byte_graph, prepare_scoped_loan_machine_layout, verify_sequence_module,
    };
    use rable_semantics::{
        ResourceFixtureAllocation as A,
        owned_sequence_reference::{Incomplete, ModuleCompletion, run_module},
        resource_reference::ReserveResponse as R,
    };
    use std::os::unix::fs::PermissionsExt;
    let module =
        rable_mir::owned_sequence::lower_module(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
    let verified = verify_sequence_module(&module).unwrap();
    let graph = prepare_scoped_loan_byte_graph(&verified).unwrap();
    let plan = prepare_scoped_loan_machine_layout(&graph).unwrap();
    let (obj, captured) = object_scoped(&plan).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("model-only-scoped");
    let runtime = buffer_link::compile_buffer_runtime(false, false).unwrap();
    link_parts(&obj, Some(&runtime), None, &path).unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).unwrap();
    let path = fs::canonicalize(path).unwrap();
    let bytes = read_image(&path).unwrap();
    for frame in &captured {
        frame.bind(&bytes, plan.entry(), true).unwrap();
    }
    let (descriptor, helpers, edges) = scoped_descriptor(&plan, captured).unwrap();
    assert_eq!(plan.max_growth_responses(), 3);
    let mut count = 0;
    for len in 0..=plan.max_growth_responses() {
        for mask in 0..(1usize << len) {
            let choices = (0..len)
                .map(|i| {
                    if mask & (1 << i) == 0 {
                        R::Denied
                    } else {
                        R::Available
                    }
                })
                .collect::<Vec<_>>();
            let alloc = choices
                .iter()
                .map(|r| {
                    if *r == R::Denied {
                        A::Denied
                    } else {
                        A::Available
                    }
                })
                .collect::<Vec<_>>();
            let byte = evaluate_scoped_loan_byte_graph(&graph, &choices);
            let reference = run_module(
                &module,
                &choices,
                rable_mir::owned_sequence::MAX_WORK as u64,
            )
            .unwrap();
            compare_reference(&plan, &byte, &reference).unwrap();
            check_image(&path, &dir, &bytes).unwrap();
            assert_eq!(
                fs::symlink_metadata(&path).unwrap().permissions().mode() & 0o777,
                0o400
            );
            let actual =
                model_closed_scoped_typed_elf(&bytes, FUEL, &descriptor, &helpers, &edges, &alloc);
            check_image(&path, &dir, &bytes).unwrap();
            match byte.completion {
                ComposedByteCompletion::Returned(status) => {
                    assert_eq!(
                        reference.completion,
                        ModuleCompletion::Returned(Some(rable_mir::owned_sequence::Value::U8(
                            status
                        )))
                    );
                    assert_eq!(reference.reserves_consumed, byte.responses_consumed);
                    let observed = actual.unwrap();
                    compare_complete(&plan, &descriptor, &byte, &observed, status).unwrap();
                    if len == 3 && mask == 7 {
                        use rable_semantics::{
                            ComposedTypedEvent as M, ResourceGraphEvent as G,
                            ResourceGraphValue as V,
                        };
                        assert!(!observed.loans.is_empty());
                        let mut wrong = observed.clone();
                        wrong.machine.elf.exit ^= 1;
                        assert!(
                            compare_complete(&plan, &descriptor, &byte, &wrong, status).is_err()
                        );
                        // Same result/snapshot with the wrong byte index is not correspondence.
                        let mut wrong = observed.clone();
                        let p = wrong
                            .machine
                            .events
                            .iter_mut()
                            .find_map(|e| match e {
                                M::Primitive(p) if p.site.operation == P::Read => Some(p),
                                _ => None,
                            })
                            .unwrap();
                        p.argument = Some(p.argument.unwrap() + 1);
                        assert!(
                            compare_complete(&plan, &descriptor, &byte, &wrong, status).is_err()
                        );
                        let mut wrong_reference = reference.clone();
                        use rable_semantics::owned_sequence_reference::{
                            Event as NE, ModuleEvent as ME,
                        };
                        let changed = wrong_reference
                            .steps
                            .iter_mut()
                            .find_map(|s| match &mut s.event {
                                ME::Operation(NE::At { index, .. }) => Some(index),
                                _ => None,
                            })
                            .unwrap();
                        *changed += 1;
                        assert!(compare_reference(&plan, &byte, &wrong_reference).is_err());
                        let mut wrong = observed.clone();
                        // Same values and byte representation are not owner identity.
                        wrong.loans[0].binding.owner += 1;
                        assert!(
                            compare_complete(&plan, &descriptor, &byte, &wrong, status).is_err()
                        );
                        let mut wrong = observed.clone();
                        wrong.loans[0].ordinary_events_before += 1;
                        assert!(
                            compare_complete(&plan, &descriptor, &byte, &wrong, status).is_err()
                        );
                        let mut wrong = observed.clone();
                        let token = wrong.loans[0].binding.owner;
                        let child = wrong.loans[0].binding.callee;
                        let result = wrong
                            .machine
                            .resource_events
                            .iter_mut()
                            .find_map(|e| match e {
                                G::Return {
                                    activation, result, ..
                                } if *activation == child => Some(result),
                                _ => None,
                            })
                            .unwrap();
                        *result = V::Owner(token + 1);
                        assert!(
                            compare_complete(&plan, &descriptor, &byte, &wrong, status).is_err()
                        );
                        let mut wrong = observed.clone();
                        let b = wrong
                            .machine
                            .events
                            .iter_mut()
                            .find_map(|e| match e {
                                M::Boundary(b)
                                    if b.function == descriptor.entry && !b.owners.is_empty() =>
                                {
                                    Some(b)
                                }
                                _ => None,
                            })
                            .unwrap();
                        b.owners.push(b.owners[0]);
                        assert!(
                            compare_complete(&plan, &descriptor, &byte, &wrong, status).is_err()
                        );
                        let mut wrong = edges.clone();
                        wrong[0].value = wrong[1].value;
                        assert!(
                            model_closed_scoped_typed_elf(
                                &bytes,
                                FUEL,
                                &descriptor,
                                &helpers,
                                &wrong,
                                &alloc
                            )
                            .is_err()
                        );
                        let mut wrong = helpers.clone();
                        let exclusive = wrong
                            .iter_mut()
                            .find(|h| h.access == ScopedMachineAccess::Exclusive)
                            .unwrap();
                        exclusive.access = ScopedMachineAccess::Shared;
                        assert!(
                            model_closed_scoped_typed_elf(
                                &bytes,
                                FUEL,
                                &descriptor,
                                &wrong,
                                &edges,
                                &alloc
                            )
                            .is_err()
                        );
                        // Same captured object, no new emission; mutate only the hidden ABI descriptor.
                        let mut wrong = descriptor.clone();
                        let f = wrong
                            .frames
                            .iter_mut()
                            .find(|f| f.function == observed.loans[0].binding.helper.function)
                            .expect("fixture child numeric ID");
                        f.abi = ComposedTypedAbi::FreshOwner {
                            shape: 0,
                            return_local: 0,
                        };
                        assert!(
                            model_closed_scoped_typed_elf(
                                &bytes, FUEL, &wrong, &helpers, &edges, &alloc
                            )
                            .is_err()
                        );
                    }
                }
                ComposedByteCompletion::Stopped {
                    error: SequenceByteError::MissingResponse,
                    ..
                } => {
                    assert!(matches!(
                        reference.completion,
                        ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
                    ));
                    let e = actual.unwrap_err();
                    let expected = "resource fixture allocation schedule exhausted (inconclusive)";
                    assert!(
                        e == expected
                            || e.strip_prefix(expected)
                                .and_then(|s| s.strip_prefix(" at 0x"))
                                .and_then(|s| s.strip_suffix(" (Syscall)"))
                                .is_some_and(
                                    |s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit())
                                ),
                        "{e}"
                    );
                }
                other => panic!("unexpected scoped completion {other:?}"),
            }
            count += 1;
        }
    }
    assert_eq!(count, 15);
}
