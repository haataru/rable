//! Exact pair-loan emitter and byte-for-byte captured model verification.
//! Publication is gated separately; the ignored fixed fixture requires full model admission.
#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
#[path = "scoped_pair_fixture_native.rs"]
mod native;
use super::*;
use rable_logic::{
    PreparedScopedPairMachineLayout, ScopedLoanMachinePhase, ScopedLoanMachineRole,
    ScopedLoanMachineSite, ScopedPairMachineAbi, ScopedPairMachineFrame,
};
use rable_semantics::{
    PairMachineAbi, PairMachineCallSite, PairMachineEdge, PairMachineFrame, PairMachineHolder,
    PairMachineObservation, PairMachinePlan, ScopedMachineAccess,
};
#[cfg(test)]
use rable_semantics::{ResourceFixtureAllocation as A, model_closed_scoped_pair_elf};
fn source_site(
    frame: &ScopedPairMachineFrame,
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
    frame: &ScopedPairMachineFrame,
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
    plan: &PreparedScopedPairMachineLayout<'_>,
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

fn lower_pair<'p, 'g>(
    module: &mut ObjectModule,
    ctx: &mut cranelift_codegen::Context,
    plan: &'p PreparedScopedPairMachineLayout<'g>,
    frame: &'p ScopedPairMachineFrame,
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
        plan: FramePlan::Pair {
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
    if let ScopedPairMachineAbi::UnitPair(formals) = frame.abi() {
        let [a, b] = lower.b.block_params(entry) else {
            return Err("pair formal ABI requires two tokens".into());
        };
        let tokens = [*a, *b];
        let distinct = lower.b.ins().icmp(IntCC::NotEqual, tokens[0], tokens[1]);
        lower.require(distinct);
        for (f, token) in formals.into_iter().zip(tokens) {
            let positive = lower.b.ins().icmp_imm(IntCC::SignedGreaterThan, token, 0);
            lower.require(positive);
            if lower.owner_shape(usize::from(f.local), false)? != usize::from(f.shape) {
                return Err("pair formal nominal shape differs".into());
            }
            lower.owner_store(usize::from(f.local), token)?;
        }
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
                | ComposedByteInstruction::TextAt { .. }
                | ComposedByteInstruction::TextAppend { .. }
                | ComposedByteInstruction::IntoBytes { .. }
                | ComposedByteInstruction::TextMove { .. }
                | ComposedByteInstruction::TextDrop { .. } => {
                    return Err("text instruction outside composed native vector profile".into());
                }
                ComposedByteInstruction::ScopedCall { callee, args, dest } => {
                    use rable_mir::owned_sequence::{CallDest, LoanMode};
                    let call = frame.call(at).ok_or("missing pair call")?;
                    let target = plan.frames().get(*callee).ok_or("missing pair callee")?;
                    let [a, b] = args.as_slice() else {
                        return Err("pair arity differs".into());
                    };
                    if *dest != CallDest::Unit
                        || usize::from(call.callee) != *callee
                        || target.abi()
                            != ScopedPairMachineAbi::UnitPair(call.loans.map(|l| l.holder))
                    {
                        return Err("pair sealed ABI differs".into());
                    }
                    let mut tokens = Vec::new();
                    for (loan, arg) in call.loans.into_iter().zip([a, b]) {
                        let lender = match (loan.holder.mode, arg) {
                            (LoanMode::Shared, rable_logic::ScopedByteCallArg::Share(local))
                            | (LoanMode::Exclusive, rable_logic::ScopedByteCallArg::Mut(local)) => {
                                *local
                            }
                            _ => return Err("pair argument permission differs".into()),
                        };
                        if lender != usize::from(loan.lender)
                            || !matches!(frame.slots()[lender].role(),ScopedLoanMachineRole::Owner{shape,mutable} if shape==usize::from(loan.holder.shape)&&(loan.holder.mode==LoanMode::Shared||mutable))
                        {
                            return Err("pair lender role differs".into());
                        }
                        tokens.push(lower.handle(lender, loan.holder.mode == LoanMode::Exclusive)?);
                    }
                    if call.loans[0].lender == call.loans[1].lender {
                        return Err("pair caller alias".into());
                    }
                    let distinct = lower.b.ins().icmp(IntCC::NotEqual, tokens[0], tokens[1]);
                    lower.require(distinct);
                    marker(&mut lower, frame, at, ScopedLoanMachinePhase::Call)?;
                    for loan in call.loans {
                        lower.clear(usize::from(loan.lender))?;
                    }
                    let (id, reference) = *helpers.get(callee).ok_or("missing pair function")?;
                    lower.source_loc(Tag::PairHelper {
                        id,
                        site: PairMachineCallSite {
                            offset: 0,
                            block: at.block,
                            op: at.op.ok_or("pair op absent")?,
                            callee: call.callee,
                            lenders: call.loans.map(|l| l.lender),
                        },
                    })?;
                    let inst = lower.b.ins().call(reference, &tokens);
                    lower.b.set_srcloc(ir::SourceLoc::default());
                    let [a, b] = lower.b.inst_results(inst) else {
                        return Err("pair requires exact two hidden results".into());
                    };
                    let results = [*a, *b];
                    for (result, token) in results.into_iter().zip(tokens) {
                        let same = lower.b.ins().icmp(IntCC::Equal, result, token);
                        lower.require(same);
                    }
                    for loan in call.loans {
                        lower.vacant(usize::from(loan.lender))?;
                    }
                    for (loan, result) in call.loans.into_iter().zip(results) {
                        lower.owner_store(usize::from(loan.lender), result)?;
                    }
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
                if frame.abi() != ScopedPairMachineAbi::EntryU8 {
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
            ComposedByteExit::TryFromUtf8 { .. } | ComposedByteExit::Mutation(_) => {
                return Err("text conversion outside composed native vector profile".into());
            }
            ComposedByteExit::ReturnUnit => {
                let holders = frame
                    .return_formals(at)
                    .ok_or("pair Unit return holders absent")?;
                let locals = holders.map(|h| usize::from(h.local));
                let tokens = [
                    lower.handle(locals[0], false)?,
                    lower.handle(locals[1], false)?,
                ];
                let distinct = lower.b.ins().icmp(IntCC::NotEqual, tokens[0], tokens[1]);
                lower.require(distinct);
                for (i, s) in frame.slots().iter().enumerate() {
                    if !locals.contains(&i)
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
                for local in locals {
                    lower.clear(local)?;
                }
                lower.b.ins().return_(&tokens);
            }
        }
    }
    lower.b.seal_all_blocks();
    lower.b.finalize();
    Ok(lower.tags)
}

pub(super) fn object_pair(
    plan: &PreparedScopedPairMachineLayout<'_>,
) -> Result<(Vec<u8>, Vec<CapturedPair>), String> {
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
        ObjectBuilder::new(isa, "rable-private-scoped-pair", default_libcall_names())
            .map_err(|e| e.to_string())?,
    );
    let mut functions = BTreeMap::new();
    let mut signatures = BTreeMap::new();
    for &function in &live {
        let frame = &plan.frames()[function];
        let mut sig = ir::Signature::new(isa::CallConv::SystemV);
        let n = if matches!(frame.abi(), ScopedPairMachineAbi::UnitPair(_)) {
            2
        } else {
            0
        };
        sig.params = vec![ir::AbiParam::new(I64); n];
        sig.returns = vec![ir::AbiParam::new(I64); n.max(1)];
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
        let tags = lower_pair(&mut module, &mut ctx, plan, frame, &functions, &runtime_ids)?;
        let before = ctx.func.clone();
        ctx.verify(module.isa()).map_err(|e| e.to_string())?;
        module
            .define_function(id, &mut ctx)
            .map_err(|e| e.to_string())?;
        let geometry = capture_geometry(
            frame.explicit_frame_bytes(),
            frame.marker_offset(),
            &FramePlan::Pair {
                graph: plan.graph(),
                frame,
            },
            &before,
            ctx.compiled_code().ok_or("pair compiled frame absent")?,
            &tags,
        )?;
        #[cfg(test)]
        if !geometry.mutation_calls.is_empty() || !geometry.mutation_markers.is_empty() {
            return Err("mutation call outside pair fixture capture".into());
        }
        captured.push(bind_descriptor(frame, geometry)?);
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

pub(super) struct CapturedPair {
    frame: PairMachineFrame,
    bytes: Vec<u8>,
}
impl CapturedPair {
    pub(super) fn bind(&self, image: &[u8], entry: u16, linked: bool) -> Result<(), String> {
        bind_frame_bytes(
            image,
            entry,
            linked,
            self.frame.function,
            &self.bytes,
            self.frame
                .primitives
                .iter()
                .map(|p| p.offset)
                .chain(self.frame.calls.iter().map(|c| c.offset)),
        )
    }
}
fn bind_descriptor(
    frame: &ScopedPairMachineFrame,
    g: CapturedGeometry,
) -> Result<CapturedPair, String> {
    if !g.calls.is_empty() {
        return Err("single-owner helper tag in pair fixture".into());
    }
    let abi = match frame.abi() {
        ScopedPairMachineAbi::EntryU8 => PairMachineAbi::EntryU8,
        ScopedPairMachineAbi::UnitPair(formals) => {
            PairMachineAbi::UnitPair(formals.map(|h| PairMachineHolder {
                local: h.local,
                shape: h.shape,
                access: match h.mode {
                    rable_mir::owned_sequence::LoanMode::Shared => ScopedMachineAccess::Shared,
                    rable_mir::owned_sequence::LoanMode::Exclusive => {
                        ScopedMachineAccess::Exclusive
                    }
                },
            }))
        }
    };
    let mut markers = Vec::new();
    let mut edges = Vec::new();
    for m in g.markers {
        let at = ScopedLoanMachineSite {
            function: frame.function(),
            block: m.block,
            op: m.op,
        };
        let source = frame
            .markers()
            .find(|s| s.site == at && s.value == m.value)
            .ok_or("pair marker missing exact sealed site")?;
        if matches!(
            source.phase,
            ScopedLoanMachinePhase::LoanStart | ScopedLoanMachinePhase::LoanEnd
        ) {
            edges.push(PairMachineEdge {
                start: m.start,
                end: m.end,
                value: m.value,
                block: m.block,
                op: m.op,
                begin: source.phase == ScopedLoanMachinePhase::LoanStart,
            });
        } else {
            markers.push(m);
        }
    }
    for c in &g.pair_calls {
        let at = ScopedLoanMachineSite {
            function: frame.function(),
            block: c.block,
            op: Some(c.op),
        };
        let call = frame
            .call(at)
            .ok_or("pair call missing exact sealed site")?;
        if c.callee != call.callee || c.lenders != call.loans.map(|l| l.lender) {
            return Err("pair captured helper metadata differs".into());
        }
    }
    Ok(CapturedPair {
        frame: PairMachineFrame {
            function: frame.function(),
            frame_size: g.frame_size,
            slot_offset: g.slot_offset,
            slot_words: g.slot_words,
            marker_slot: g.marker_slot,
            owners: g.owners,
            copies: g.copies,
            markers,
            edges,
            primitives: g.primitives,
            calls: g.pair_calls,
            abi,
        },
        bytes: g.bytes,
    })
}
pub(super) fn descriptor(
    plan: &PreparedScopedPairMachineLayout<'_>,
    captured: Vec<CapturedPair>,
) -> Result<PairMachinePlan, String> {
    let mut shapes = Vec::new();
    for shape in 0..plan.graph().verified_module().module().shapes.len() {
        let l = plan.graph().layout(shape).ok_or("missing pair shape")?;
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
    Ok(PairMachinePlan {
        entry: plan.entry(),
        frames: captured.into_iter().map(|c| c.frame).collect(),
        shapes,
        max_growth_responses: narrow(plan.max_growth_responses())?,
        event_bound: plan.event_bound(),
        max_depth: plan.max_depth(),
        max_activations: plan.max_activations(),
    })
}
pub(super) fn compare_pair(
    plan: &PreparedScopedPairMachineLayout<'_>,
    descriptor: &PairMachinePlan,
    report: &rable_logic::ComposedByteReport,
    actual: &PairMachineObservation,
    status: u8,
) -> Result<(), String> {
    use rable_logic::{ComposedByteEvent as E, LoanBinding, TypedByteOwnerSnapshot};
    use rable_semantics::{
        ComposedTypedEvent as M, ResourceGraphEvent as G, ResourceGraphValue as V,
        TypedSampleCopyObservation,
    };
    if actual.machine.elf.exit != status
        || actual.machine.elf.exit_arg != u64::from(status)
        || actual.machine.allocations_consumed != report.responses_consumed
        || actual.machine.unused_allocations != report.unused_responses
    {
        return Err("pair complete status/growth history differs".into());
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
    let mut packets = actual.packets.iter();
    let mut returns = actual.hidden_returns.iter();
    let mut steps = report.steps.iter();
    let mut position = 0usize;
    let mut prior = &[][..];
    let mut copies = BTreeMap::new();
    let mut resource = Vec::new();
    let module = plan.graph().verified_module().module();
    while let Some(step) = steps.next() {
        let at = step.site;
        let phase = match &step.event {
            E::LoanStart { binding, before }
            | E::LoanEnd {
                binding,
                after: before,
            } => {
                let begin = matches!(step.event, E::LoanStart { .. });
                let next = steps
                    .next()
                    .ok_or("pair logical edge missing second event")?;
                let (second, other) = match &next.event {
                    E::LoanStart { binding, before } if begin => (binding, before),
                    E::LoanEnd { binding, after } if !begin => (binding, after),
                    _ => return Err("pair logical packet phase differs".into()),
                };
                if step.site != next.site || step.live != next.live {
                    return Err("pair logical packet not atomic".into());
                }
                let machine = packets.next().ok_or("actual pair packet edge missing")?;
                let b = &machine.binding;
                let physical = if begin {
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
                let phase = if begin {
                    ScopedLoanMachinePhase::LoanStart
                } else {
                    ScopedLoanMachinePhase::LoanEnd
                };
                let seal = plan.frames()[usize::from(physical.function)]
                    .marker(physical, phase)
                    .ok_or("pair edge missing sealed marker")?;
                if machine.edge.begin != begin
                    || machine.ordinary_events_before != position
                    || (
                        machine.function,
                        machine.edge.block,
                        machine.edge.op,
                        machine.edge.value,
                    ) != (physical.function, physical.block, physical.op, seal.value)
                {
                    return Err("pair decoded packet marker differs".into());
                }
                let expected =
                    |i: usize, loan: &LoanBinding, value: &TypedByteOwnerSnapshot| -> bool {
                        let h = b.holders[i];
                        let snap = &machine.snapshots[i];
                        b.caller == loan.lender.activation as u64
                            && b.caller_function as usize == loan.lender.function
                            && b.callee == loan.holder.activation as u64
                            && usize::from(b.call.callee) == loan.holder.function
                            && usize::from(b.call.lenders[i]) == loan.lender.local
                            && usize::from(h.local) == loan.holder.local
                            && usize::from(h.shape) == loan.shape
                            && h.access
                                == match loan.mode {
                                    rable_mir::owned_sequence::LoanMode::Shared => {
                                        ScopedMachineAccess::Shared
                                    }
                                    rable_mir::owned_sequence::LoanMode::Exclusive => {
                                        ScopedMachineAccess::Exclusive
                                    }
                                }
                            && b.identities[i] == loan.identity + 1
                            && snap.id == b.identities[i]
                            && snap.capacity == value.byte_capacity
                            && snap.bytes == value.initialized
                    };
                if b.identities[0] == b.identities[1]
                    || usize::from(b.call.block) != at.site.block
                    || Some(usize::from(b.call.op)) != at.site.op
                    || !expected(0, binding, before)
                    || !expected(1, second, other)
                {
                    return Err("decoded pair ownership packet differs".into());
                }
                if begin {
                    let args = b.identities.map(V::Owner);
                    if actual.machine.resource_events.iter().filter(|e|matches!(e,G::Enter{activation,function,arguments,..} if *activation==b.callee&&*function==b.call.callee&&arguments.as_slice()==args)).count()!=1{return Err("pair actual CALL tokens differ".into());}
                } else {
                    let ret = returns.next().ok_or("missing pair hidden RET")?;
                    if (ret.activation,ret.function,ret.identities)!=(b.callee,b.call.callee,b.identities)||
                        actual.machine.resource_events.iter().filter(|e|matches!(e,G::Return{activation,function,result:V::Unit,..} if *activation==b.callee&&*function==b.call.callee)).count()!=1{return Err("pair actual RET tokens differ".into());}
                }
                prior = &next.live;
                continue;
            }
            E::ScopedEnter { .. } => ComposedTypedPhase::Enter,
            E::ScopedCall { .. } => ComposedTypedPhase::Call,
            E::ScopedReturn { .. } => ComposedTypedPhase::Return,
            E::ScopedResume { .. } => ComposedTypedPhase::Resume,
            E::Operation(_) => ComposedTypedPhase::Local,
            _ => return Err("unexpected pair source event".into()),
        };
        let (index, b) = boundaries.next().ok_or("missing pair ordinary marker")?;
        let frame = descriptor
            .frames
            .iter()
            .find(|f| f.function == b.function)
            .ok_or("missing pair frame descriptor")?;
        if b.activation != at.activation as u64
            || usize::from(b.function) != at.function
            || usize::from(b.site.block) != at.site.block
            || b.site.op.map(usize::from) != at.site.op
            || b.site.phase != phase
            || !frame.markers.contains(&b.site)
            || b.owners.len() != step.live.len()
            || b.live.len() != step.live.len()
        {
            return Err("pair boundary site/extent differs".into());
        }
        for owner in &step.live {
            let id = owner.owner.identity + 1;
            if !b.owners.iter().any(|o| {
                o.id == id
                    && o.activation == owner.activation as u64
                    && usize::from(o.function) == owner.function
                    && usize::from(o.local) == owner.owner.local
                    && usize::from(o.shape) == owner.owner.shape
            }) || !b.live.iter().any(|o| {
                o.id == id
                    && o.capacity == owner.owner.byte_capacity
                    && o.bytes == owner.owner.initialized
            }) {
                return Err("pair whole owner snapshot differs".into());
            }
        }
        let group = actual
            .machine
            .events
            .get(position..index)
            .ok_or("pair primitive chronology differs")?;
        let copy = if let E::Operation(event) = &step.event {
            resource.extend(crate::composed_typed_compare::compare_scoped_local_group(
                module,
                prior,
                step,
                &frame.primitives,
                event,
                group,
            )?);
            crate::composed_typed_compare::copy_write(module, step, event)?
        } else {
            if !group.is_empty() {
                return Err("extra pair primitive group".into());
            }
            None
        };
        let destination = copy
            .as_ref()
            .map(|(local, _)| (at.activation as u64, b.function, *local as u16));
        if let Some((_, value)) = copy {
            copies.insert(destination.ok_or("pair Copy destination absent")?, value);
        }
        let expected = copies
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
        if expected != b.copies {
            return Err("pair complete Copy frame differs".into());
        }
        if phase == ComposedTypedPhase::Return {
            copies.retain(|(a, _, _), _| *a != at.activation as u64);
        }
        prior = &step.live;
        position = index + 1;
    }
    if position != actual.machine.events.len()
        || boundaries.next().is_some()
        || packets.next().is_some()
        || returns.next().is_some()
        || !copies.is_empty()
        || actual
            .machine
            .resource_events
            .iter()
            .filter(|e| matches!(e, G::Primitive { .. }))
            .ne(resource.iter())
    {
        return Err("pair actual extra event or primitive history differs".into());
    }
    Ok(())
}

#[cfg(test)]
fn exact_shorter(
    plan: &PreparedScopedPairMachineLayout<'_>,
    choices: &[rable_semantics::resource_reference::ReserveResponse],
    short: &rable_logic::ComposedByteReport,
) -> Result<(), String> {
    use rable_logic::{
        ByteSequenceEvent as B, ComposedByteCompletion as C, ComposedByteEvent as E,
        SequenceByteError, evaluate_scoped_loan_byte_graph,
    };
    use rable_semantics::resource_reference::ReserveResponse as R;
    let tail = plan
        .max_growth_responses()
        .checked_sub(choices.len())
        .filter(|n| (1..=3).contains(n))
        .ok_or("pair shorter bound")?;
    let stopped = match &short.completion {
        C::Returned(_) => None,
        C::Stopped {
            site,
            error: SequenceByteError::MissingResponse,
        } => {
            let op = site.site.op.and_then(|i| {
                plan.graph()
                    .frames()
                    .get(site.function)?
                    .blocks
                    .get(site.site.block)?
                    .instructions
                    .get(i)
            });
            if !matches!(
                op,
                Some(ComposedByteInstruction::Local(
                    ByteSequenceInstruction::Reserve { .. }
                ))
            ) || short.responses_consumed != choices.len()
                || short.unused_responses != 0
            {
                return Err("pair missing response not exact Reserve".into());
            }
            Some(*site)
        }
        _ => return Err("pair nonordinary shorter history".into()),
    };
    for mask in 0..(1usize << tail) {
        let mut full = choices.to_vec();
        full.extend((0..tail).map(|i| {
            if mask & (1 << i) == 0 {
                R::Denied
            } else {
                R::Available
            }
        }));
        let complete = evaluate_scoped_loan_byte_graph(plan.graph(), &full);
        if !matches!(complete.completion, C::Returned(_))
            || !complete.steps.starts_with(&short.steps)
            || complete.responses_consumed < short.responses_consumed
        {
            return Err("pair short history not exact full prefix".into());
        }
        if let Some(site) = stopped {
            let next = complete
                .steps
                .get(short.steps.len())
                .ok_or("pair missing continued growth")?;
            if next.site != site
                || !matches!(
                    next.event,
                    E::Operation(B::Reserve {
                        response: Some(_),
                        ..
                    })
                )
                || short.steps.last().is_none_or(|s| s.live != short.live)
            {
                return Err("pair continued Reserve differs".into());
            }
        } else if short.steps != complete.steps
            || short.live != complete.live
            || short.responses_consumed != complete.responses_consumed
            || short.completion != complete.completion
        {
            return Err("pair shorter complete differs".into());
        }
    }
    Ok(())
}
#[cfg(test)]
const SOURCE: &str = r#"
#[verified] fn inspect(first:&Vec<i16>,second:&mut Vec<i16>) effects [Alloc] ensures{true}
{
 let value:i16=vec_at(first,0);
 let room:bool=vec_try_reserve(second,1);
 if room {let added:bool=vec_try_push(second,-123);} else {}
 return;
}
#[verified] fn main()->u8 effects [Alloc] ensures{result==17 || result==42}
{
 let mut first:Vec<i16>=vec_empty::<i16>();
 let mut second:Vec<i16>=vec_empty::<i16>();
 let peer:Vec<u8>=vec_empty::<u8>();
 let enough:bool=vec_try_reserve(&mut first,1);
 if enough {} else {vec_drop(first);vec_drop(second);vec_drop(peer);return 17;}
 let added:bool=vec_try_push(&mut first,321);
 if added {} else {vec_drop(first);vec_drop(second);vec_drop(peer);return 99;}
 inspect(&first,&mut second);
 let count:u64=vec_len(&second);
 vec_drop(first);vec_drop(second);vec_drop(peer);return 42;
}
"#;
#[test]
fn private_scoped_pair_machine_matches_all_histories_without_host_execution() {
    use rable_logic::{
        ComposedByteCompletion, SequenceByteError, evaluate_scoped_loan_byte_graph,
        prepare_scoped_loan_byte_graph, prepare_scoped_loan_machine_layout,
        prepare_scoped_pair_machine_layout, verify_sequence_module,
    };
    use rable_semantics::{
        owned_sequence_reference::{Incomplete, ModuleCompletion, run_module},
        resource_reference::ReserveResponse as R,
    };
    use std::os::unix::fs::PermissionsExt;
    let module =
        rable_mir::owned_sequence::lower_module(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
    let proof = verify_sequence_module(&module).unwrap();
    let graph = prepare_scoped_loan_byte_graph(&proof).unwrap();
    assert!(prepare_scoped_loan_machine_layout(&graph).is_err());
    let plan = prepare_scoped_pair_machine_layout(&graph).unwrap();
    let (obj, captured) = object_pair(&plan).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("model-only-pair");
    let runtime = buffer_link::compile_buffer_runtime(false, false).unwrap();
    link_parts(&obj, Some(&runtime), None, &path).unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).unwrap();
    let path = fs::canonicalize(path).unwrap();
    let bytes = read_image(&path).unwrap();
    for frame in &captured {
        frame.bind(&bytes, plan.entry(), true).unwrap();
    }
    let descriptor = descriptor(&plan, captured).unwrap();
    assert_eq!(plan.max_growth_responses(), 2);
    let mut count = 0usize;
    for len in 0..=2 {
        for mask in 0..(1usize << len) {
            let response = (0..len)
                .map(|i| {
                    if mask & (1 << i) == 0 {
                        R::Denied
                    } else {
                        R::Available
                    }
                })
                .collect::<Vec<_>>();
            let alloc = response
                .iter()
                .map(|r| {
                    if *r == R::Denied {
                        A::Denied
                    } else {
                        A::Available
                    }
                })
                .collect::<Vec<_>>();
            let report = evaluate_scoped_loan_byte_graph(&graph, &response);
            let reference = run_module(
                &module,
                &response,
                rable_mir::owned_sequence::MAX_WORK as u64,
            )
            .unwrap();
            super::scoped_loan_fixture::compare_reference_graph(&graph, &report, &reference)
                .unwrap();
            if len < 2 {
                exact_shorter(&plan, &response, &report).unwrap();
            }
            check_image(&path, &dir, &bytes).unwrap();
            assert_eq!(
                fs::symlink_metadata(&path).unwrap().permissions().mode() & 0o7777,
                0o400
            );
            let actual = model_closed_scoped_pair_elf(&bytes, FUEL, &descriptor, &alloc);
            check_image(&path, &dir, &bytes).unwrap();
            match report.completion {
                ComposedByteCompletion::Returned(status) => {
                    let expected = if response[0] == R::Denied { 17 } else { 42 };
                    assert_eq!(status, expected);
                    assert_eq!(
                        reference.completion,
                        ModuleCompletion::Returned(Some(rable_mir::owned_sequence::Value::U8(
                            status
                        )))
                    );
                    let observed = actual.unwrap();
                    compare_pair(&plan, &descriptor, &report, &observed, status).unwrap();
                    if status == 42 {
                        assert_eq!(observed.packets.len(), 2);
                        assert_eq!(observed.hidden_returns.len(), 1);
                        let start = &observed.packets[0];
                        let end = &observed.packets[1];
                        assert_eq!(start.binding, end.binding);
                        assert_eq!(
                            start.binding.identities,
                            observed.hidden_returns[0].identities
                        );
                        assert_eq!(start.snapshots[0], end.snapshots[0]);
                        if response[1] == R::Available {
                            assert_eq!(end.snapshots[1].bytes, (-123i16).to_le_bytes());
                        } else {
                            assert_eq!(start.snapshots[1], end.snapshots[1]);
                        }
                    }
                    if len == 2 && mask == 3 {
                        use rable_semantics::ComposedTypedEvent as M;
                        let mut wrong = observed.clone();
                        wrong.hidden_returns[0].identities.swap(0, 1);
                        assert!(compare_pair(&plan, &descriptor, &report, &wrong, status).is_err());
                        let mut wrong = observed.clone();
                        wrong.packets[1].binding.call.lenders.swap(0, 1);
                        assert!(compare_pair(&plan, &descriptor, &report, &wrong, status).is_err());
                        let mut wrong = observed.clone();
                        wrong.packets[0].binding.identities[1] =
                            wrong.packets[0].binding.identities[0];
                        assert!(compare_pair(&plan, &descriptor, &report, &wrong, status).is_err());
                        let mut wrong = observed.clone();
                        let b = wrong
                            .machine
                            .events
                            .iter_mut()
                            .find_map(|e| match e {
                                M::Boundary(b) if b.owners.len() == 3 => Some(b),
                                _ => None,
                            })
                            .unwrap();
                        let peer = observed.packets[0].binding.identities;
                        let index = b.owners.iter().position(|o| !peer.contains(&o.id)).unwrap();
                        let id = b.owners.remove(index).id;
                        b.live.retain(|h| h.id != id);
                        assert!(compare_pair(&plan, &descriptor, &report, &wrong, status).is_err());
                        let mut wrong = observed.clone();
                        let read = wrong
                            .machine
                            .events
                            .iter_mut()
                            .find_map(|e| match e {
                                M::Primitive(p) if p.site.operation == P::Read => Some(p),
                                _ => None,
                            })
                            .unwrap();
                        read.argument = Some(read.argument.unwrap() + 1);
                        assert!(compare_pair(&plan, &descriptor, &report, &wrong, status).is_err());
                        let mut wrong_desc = descriptor.clone();
                        let caller = wrong_desc
                            .frames
                            .iter_mut()
                            .find(|f| f.function == descriptor.entry)
                            .unwrap();
                        caller.calls[0].lenders[1] = caller.calls[0].lenders[0];
                        assert!(
                            model_closed_scoped_pair_elf(&bytes, FUEL, &wrong_desc, &alloc)
                                .is_err()
                        );
                        let mut wrong_desc = descriptor.clone();
                        wrong_desc
                            .frames
                            .iter_mut()
                            .find(|f| matches!(f.abi, PairMachineAbi::UnitPair(_)))
                            .unwrap()
                            .edges
                            .clear();
                        assert!(
                            model_closed_scoped_pair_elf(&bytes, FUEL, &wrong_desc, &alloc)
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
                    let actual = actual.unwrap_err();
                    let expected = "resource fixture allocation schedule exhausted (inconclusive)";
                    assert!(
                        actual == expected
                            || actual
                                .strip_prefix(expected)
                                .and_then(|s| s.strip_prefix(" at 0x"))
                                .and_then(|s| s.strip_suffix(" (Syscall)"))
                                .is_some_and(
                                    |s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit())
                                ),
                        "{actual}"
                    );
                }
                other => panic!("unexpected pair completion {other:?}"),
            }
            count += 1;
        }
    }
    assert_eq!(count, 7);
}
