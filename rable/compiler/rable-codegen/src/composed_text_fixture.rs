//! Closed Text emitter. Test fixtures are decoded only; a separate
//! ignored Linux regression gates three fixed sources. Public builds use the independent finite image gate without launching the artifact.
//! Uses the shared local byte lowering; conversion and call captures retain
//! exact source flavors and branch identities for the independent observer.
use super::*;
use rable_logic::{
    ComposedByteExit, ComposedByteInstruction, PreparedComposedTextMachineLayout, TextMachineAbi,
    TextMachineConversion, TextMachineFrame, TextMachinePhase, TextMachineRole, TextMachineSite,
};
use rable_mir::owned_sequence::{OwnerFlavor, OwnerType};
use rable_semantics::{
    ComposedTypedCallSite, TextAppendCallSite, TextAppendLinkedSite, TextTypedAbi,
    TextTypedConversion, TextTypedConversionSite, TextTypedFixtureFrame, TextTypedFixturePlan,
    TextTypedFlavor, TextTypedMarkerSite, TextTypedOwner, TextTypedPhase, TextTypedUtf8CallSite,
};
#[cfg(test)]
use rable_semantics::{
    ResourceFixtureAllocation, TextTypedObservation, model_closed_text_typed_elf,
};

const FUEL: u64 = 5_000_000;

// Ordinary callers retain their old sealed layout. Only the explicit append gate can
// supply the separate append layout; the public route cannot obtain it.
trait MachineView<'g> {
    fn graph(&self) -> &rable_logic::PreparedComposedTextGraph<'g>;
    fn frames(&self) -> &[TextMachineFrame];
    fn entry(&self) -> u16;
    fn capacity_limit(&self) -> u64;
    fn max_growth_responses(&self) -> usize;
    fn event_bound(&self) -> usize;
    fn max_depth(&self) -> usize;
    fn max_activations(&self) -> usize;
    fn append_site(&self, _at: TextMachineSite) -> Option<&rable_logic::TextAppendMachineSite> {
        None
    }
}
macro_rules! common_view {
    () => {
        fn graph(&self) -> &rable_logic::PreparedComposedTextGraph<'g> {
            self.graph()
        }
        fn frames(&self) -> &[TextMachineFrame] {
            self.frames()
        }
        fn entry(&self) -> u16 {
            self.entry()
        }
        fn capacity_limit(&self) -> u64 {
            self.capacity_limit()
        }
        fn max_growth_responses(&self) -> usize {
            self.max_growth_responses()
        }
        fn event_bound(&self) -> usize {
            self.event_bound()
        }
        fn max_depth(&self) -> usize {
            self.max_depth()
        }
        fn max_activations(&self) -> usize {
            self.max_activations()
        }
    };
}
impl<'g> MachineView<'g> for PreparedComposedTextMachineLayout<'g> {
    common_view!();
}
impl<'g> MachineView<'g> for rable_logic::PreparedComposedTextAppendLayout<'g> {
    common_view!();
    fn append_site(&self, at: TextMachineSite) -> Option<&rable_logic::TextAppendMachineSite> {
        self.append().site(at)
    }
}

fn symbol(function: u16, entry: u16) -> String {
    if function == entry {
        "rable_main".into()
    } else {
        format!("rable_resource_fn_{function}")
    }
}
fn parameters(abi: TextMachineAbi) -> usize {
    usize::from(matches!(abi, TextMachineAbi::TakeReturnOwner { .. }))
}
fn abi(frame: &TextMachineFrame) -> Result<TextTypedAbi, String> {
    let return_local = || {
        frame
            .unique_return_owner_local()
            .ok_or("text fixture has multiple returned owner roles".to_owned())
    };
    Ok(match frame.abi() {
        TextMachineAbi::EntryU8 => TextTypedAbi::EntryU8,
        TextMachineAbi::FreshOwner { owner } => TextTypedAbi::FreshOwner {
            shape: narrow(owner.shape)?,
            flavor: flavor(owner.flavor),
            return_local: return_local()?,
        },
        TextMachineAbi::TakeReturnOwner { owner, param } => TextTypedAbi::TakeReturnOwner {
            shape: narrow(owner.shape)?,
            flavor: flavor(owner.flavor),
            param,
            return_local: return_local()?,
        },
    })
}
fn phase(p: TextMachinePhase) -> TextTypedPhase {
    match p {
        TextMachinePhase::Enter => TextTypedPhase::Enter,
        TextMachinePhase::Local => TextTypedPhase::Local,
        TextMachinePhase::Call => TextTypedPhase::Call,
        TextMachinePhase::Return => TextTypedPhase::Return,
        TextMachinePhase::Resume => TextTypedPhase::Resume,
        TextMachinePhase::Utf8Validate => TextTypedPhase::Utf8Validate,
        TextMachinePhase::Utf8Ok => TextTypedPhase::Utf8Ok,
        TextMachinePhase::Utf8Err => TextTypedPhase::Utf8Err,
        TextMachinePhase::IntoBytes => TextTypedPhase::IntoBytes,
    }
}
fn flavor(f: OwnerFlavor) -> TextTypedFlavor {
    match f {
        OwnerFlavor::Vector => TextTypedFlavor::Vector,
        OwnerFlavor::Utf8Text => TextTypedFlavor::Utf8Text,
    }
}
fn owner_type(frame: &TextMachineFrame, local: usize) -> Result<OwnerType, String> {
    match frame.slots().get(local).map(|s| s.role()) {
        Some(TextMachineRole::Owner { owner, .. }) => Ok(owner),
        _ => Err("missing exact text owner role".into()),
    }
}
fn typed_owner(
    frame: &TextMachineFrame,
    local: usize,
    expected: OwnerFlavor,
) -> Result<OwnerType, String> {
    let owner = owner_type(frame, local)?;
    if owner.flavor != expected {
        return Err("unexpected text owner flavor".into());
    }
    Ok(owner)
}
fn vector_op(frame: &TextMachineFrame, op: &ByteSequenceInstruction) -> Result<(), String> {
    use ByteSequenceInstruction as I;
    match op {
        I::Empty { owner }
        | I::Reserve { owner, .. }
        | I::Push { owner, .. }
        | I::At { owner, .. }
        | I::Len { owner, .. }
        | I::Drop { owner } => {
            typed_owner(frame, *owner, OwnerFlavor::Vector)?;
        }
        I::Move { source, dest } => {
            if typed_owner(frame, *source, OwnerFlavor::Vector)?
                != typed_owner(frame, *dest, OwnerFlavor::Vector)?
            {
                return Err("vector move owner type differs".into());
            }
        }
        I::Copy { .. } | I::Project { .. } => (),
    }
    Ok(())
}
fn source_site(
    frame: &TextMachineFrame,
    block: usize,
    op: Option<usize>,
) -> Result<TextMachineSite, String> {
    Ok(TextMachineSite {
        function: frame.function(),
        block: narrow(block)?,
        op: op.map(narrow).transpose()?,
    })
}
fn marker(
    lower: &mut Lower<'_, '_, '_>,
    frame: &TextMachineFrame,
    at: TextMachineSite,
    p: TextMachinePhase,
) -> Result<(), String> {
    let m = frame.marker(at, p).ok_or("missing sealed text marker")?;
    if m.site != at || m.phase != p || m.value == 0 {
        return Err("text marker identity differs".into());
    }
    let word = lower.constant(u64::from(m.value));
    lower.source_loc(Tag::TextMarker(TextTypedMarkerSite {
        start: 0,
        end: 0,
        block: at.block,
        op: at.op,
        phase: phase(p),
        value: m.value,
    }))?;
    lower
        .b
        .ins()
        .stack_store(word, lower.slot, frame.marker_offset() as i32);
    lower.b.set_srcloc(ir::SourceLoc::default());
    Ok(())
}

// Only the checked reachable closure can contribute symbols. Source-level
// bodies remain authenticated by the sealed graph even when unreachable.
fn closure(plan: &dyn MachineView<'_>) -> Result<BTreeSet<usize>, String> {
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
            .ok_or("missing composed body")?;
        let f = plan.frames().get(function).ok_or("missing text frame")?;
        if narrow(function)? != f.function()
            || function >= 64
            || body.schedule.first() != Some(&body.entry)
            || f.explicit_frame_bytes() > 4096
            || !f.explicit_frame_bytes().is_multiple_of(8)
        {
            return Err("unsupported text fixture extent or source order".into());
        }
        abi(f)?;
        for &block in &body.schedule {
            for (op, instruction) in body.blocks[block].instructions.iter().enumerate() {
                if let ComposedByteInstruction::OwnerCall { callee, take, dest } = instruction {
                    let call = f
                        .call(source_site(f, block, Some(op))?)
                        .ok_or("missing sealed text call")?;
                    if usize::from(call.callee) != *callee
                        || call.take.map(usize::from) != *take
                        || usize::from(call.dest) != *dest
                    {
                        return Err("text call differs from source graph".into());
                    }
                    pending.push(*callee);
                }
            }
        }
    }
    if live.is_empty()
        || plan.capacity_limit() != CAP
        || plan.max_growth_responses() > 3
        || plan.event_bound() > MAX_EVENTS
    {
        return Err("text fixture outside sealed bounds".into());
    }
    Ok(live)
}
fn required(plan: &dyn MachineView<'_>, live: &BTreeSet<usize>) -> Result<BTreeSet<P>, String> {
    let mut set = BTreeSet::new();
    use ByteSequenceInstruction as I;
    for &f in live {
        let body = &plan.graph().frames()[f];
        let frame = &plan.frames()[f];
        for &block in &body.schedule {
            for (op, inst) in body.blocks[block].instructions.iter().enumerate() {
                let ComposedByteInstruction::Local(inst) = inst else {
                    match inst {
                        ComposedByteInstruction::TextLen { .. } => {
                            set.insert(P::Len);
                        }
                        ComposedByteInstruction::TextAt { .. } => {
                            set.extend([P::Len, P::Read]);
                        }
                        ComposedByteInstruction::TextAppend { .. } => {
                            plan.append_site(source_site(frame, block, Some(op))?)
                                .ok_or("composed String append has no native admission")?;
                            set.insert(P::Len);
                        }
                        ComposedByteInstruction::TextDrop { .. } => {
                            set.insert(P::Release);
                        }
                        ComposedByteInstruction::TextMove { .. }
                        | ComposedByteInstruction::IntoBytes { .. }
                        | ComposedByteInstruction::OwnerCall { .. } => (),
                        ComposedByteInstruction::ScopedCall { .. } => {
                            return Err("scoped call outside private native text profile".into());
                        }
                        ComposedByteInstruction::Local(_) => unreachable!(),
                    }
                    continue;
                };
                vector_op(frame, inst)?;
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
        return Err("text fixture has no closed owner operations".into());
    }
    Ok(set)
}

fn lower_text<'p, 'g>(
    module: &mut ObjectModule,
    ctx: &mut cranelift_codegen::Context,
    plan: &'p dyn MachineView<'g>,
    frame: &'p TextMachineFrame,
    functions: &BTreeMap<usize, FuncId>,
    runtime_ids: &'p [Option<FuncId>; 7],
    additional_ids: (Option<FuncId>, Option<FuncId>),
) -> Result<Vec<Tag>, String> {
    let body = &plan.graph().frames()[usize::from(frame.function())];
    let runtime = runtime_ids.map(|id| {
        id.map(|id| {
            let reference = module.declare_func_in_func(id, &mut ctx.func);
            ctx.func.dfg.ext_funcs[reference].colocated = true;
            reference
        })
    });
    let (utf8_id, append_id) = additional_ids;
    let utf8 = utf8_id.map(|id| {
        let reference = module.declare_func_in_func(id, &mut ctx.func);
        ctx.func.dfg.ext_funcs[reference].colocated = true;
        (id, reference)
    });
    let append = append_id.map(|id| {
        let reference = module.declare_func_in_func(id, &mut ctx.func);
        ctx.func.dfg.ext_funcs[reference].colocated = true;
        (id, reference)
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
        plan: FramePlan::Text {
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
        if matches!(s.role(), TextMachineRole::Owner { .. }) {
            lower.clear(local)?;
        }
    }
    if let TextMachineAbi::TakeReturnOwner { owner, param } = frame.abi() {
        let [token] = lower.b.block_params(entry) else {
            return Err("composed formal arity differs".into());
        };
        let token = *token;
        let positive = lower.b.ins().icmp_imm(IntCC::SignedGreaterThan, token, 0);
        lower.require(positive);
        if owner_type(frame, param as usize)? != owner {
            return Err("composed formal shape differs".into());
        }
        lower.owner_store(param as usize, token)?;
    } else if !lower.b.block_params(entry).is_empty() {
        return Err("unexpected composed entry arguments".into());
    }
    marker(
        &mut lower,
        frame,
        source_site(frame, body.entry, None)?,
        TextMachinePhase::Enter,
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
                    vector_op(frame, op)?;
                    lower.local_op(op)?;
                    marker(&mut lower, frame, at, TextMachinePhase::Local)?;
                }
                ComposedByteInstruction::OwnerCall { callee, take, dest } => {
                    let call = frame.call(at).ok_or("missing text call binding")?;
                    let callee_frame = plan
                        .frames()
                        .get(*callee)
                        .ok_or("missing text callee frame")?;
                    if call.abi != callee_frame.abi()
                        || usize::from(call.callee) != *callee
                        || call.take.map(usize::from) != *take
                        || usize::from(call.dest) != *dest
                    {
                        return Err("text call binding differs".into());
                    }
                    let (id, reference) = *helpers
                        .get(callee)
                        .ok_or("missing exact composed helper declaration")?;
                    let owner = match call.abi {
                        TextMachineAbi::FreshOwner { owner }
                        | TextMachineAbi::TakeReturnOwner { owner, .. } => owner,
                        _ => return Err("invalid composed helper ABI".into()),
                    };
                    if owner_type(frame, *dest)? != owner {
                        return Err("text call destination shape differs".into());
                    }
                    lower.vacant(*dest)?;
                    let token = match (take, call.abi) {
                        (Some(local), TextMachineAbi::TakeReturnOwner { .. })
                            if *local != *dest && owner_type(frame, *local)? == owner =>
                        {
                            Some(lower.handle(*local, false)?)
                        }
                        (None, TextMachineAbi::FreshOwner { .. }) => None,
                        _ => return Err("text call Take role differs".into()),
                    };
                    marker(&mut lower, frame, at, TextMachinePhase::Call)?;
                    if let Some(local) = take {
                        lower.clear(*local)?;
                    }
                    let args = token.into_iter().collect::<Vec<_>>();
                    lower.source_loc(Tag::Helper {
                        id,
                        site: ComposedTypedCallSite {
                            offset: 0,
                            block: at.block,
                            op: at.op.ok_or("missing call op")?,
                            callee: call.callee,
                            take: call.take,
                            dest: call.dest,
                        },
                    })?;
                    let inst = lower.b.ins().call(reference, &args);
                    lower.b.set_srcloc(ir::SourceLoc::default());
                    let [result] = lower.b.inst_results(inst) else {
                        return Err("composed helper result arity".into());
                    };
                    let result = *result;
                    let valid = lower.b.ins().icmp_imm(IntCC::SignedGreaterThan, result, 0);
                    lower.require(valid);
                    if let Some(token) = token {
                        let same = lower.b.ins().icmp(IntCC::Equal, result, token);
                        lower.require(same);
                    }
                    lower.vacant(*dest)?;
                    lower.owner_store(*dest, result)?;
                    marker(&mut lower, frame, at, TextMachinePhase::Resume)?;
                }
                ComposedByteInstruction::TextLen { owner, dest } => {
                    typed_owner(frame, *owner, OwnerFlavor::Utf8Text)?;
                    lower.len(*owner, *dest)?;
                    marker(&mut lower, frame, at, TextMachinePhase::Local)?;
                }
                ComposedByteInstruction::TextAppend { dst, src, success } => {
                    let meta = plan.append_site(at).ok_or("append site not sealed")?;
                    let (id, reference) = append.ok_or("append runtime not imported")?;
                    if meta.destination.local != narrow(*dst)?
                        || meta.source.local != narrow(*src)?
                        || meta.success.local != narrow(*success)?
                        || meta.max_initialized_bytes != CAP
                        || meta.success_reply != 0
                        || meta.allocation_denial_reply != -7
                        || typed_owner(frame, *dst, OwnerFlavor::Utf8Text)?
                            != typed_owner(frame, *src, OwnerFlavor::Utf8Text)?
                    {
                        return Err("append exact source roles differ".into());
                    }
                    // The sealed TextAppend site, not a raw Vector mutation,
                    // authorizes this exact mutable descriptor role.
                    if !matches!(
                        frame.slots().get(*dst).map(|s| s.role()),
                        Some(TextMachineRole::Owner { mutable: true, .. })
                    ) {
                        return Err("append destination must be mutable".into());
                    }
                    let a = lower.handle(*dst, false)?;
                    let b = lower.handle(*src, false)?;
                    let distinct = lower.b.ins().icmp(IntCC::NotEqual, a, b);
                    lower.require(distinct);
                    let na = lower.primitive(P::Len, *dst, None, &[a])?;
                    let nb = lower.primitive(P::Len, *src, None, &[b])?;
                    lower.upper(na, CAP);
                    lower.upper(nb, CAP);
                    let needed = lower.b.ins().iadd(na, nb);
                    let fits =
                        lower
                            .b
                            .ins()
                            .icmp_imm(IntCC::UnsignedLessThanOrEqual, needed, CAP as i64);
                    let call = lower.b.create_block();
                    let refuse = lower.b.create_block();
                    let join = lower.b.create_block();
                    lower.b.append_block_param(join, I64);
                    lower.b.ins().brif(fits, call, &[], refuse, &[]);
                    lower.b.switch_to_block(refuse);
                    let no = lower.constant(0);
                    lower.b.ins().jump(join, &[no]);
                    lower.b.switch_to_block(call);
                    let zero = lower.constant(0);
                    lower.source_loc(Tag::AppendCall {
                        id,
                        site: TextAppendLinkedSite {
                            offset: 0,
                            role: TextAppendCallSite {
                                function: at.function,
                                block: at.block,
                                op: at.op.ok_or("append op absent")?,
                                dst_local: meta.destination.local,
                                src_local: meta.source.local,
                                success_local: meta.success.local,
                                dst_slot: narrow(meta.destination.offset as usize / 8)?,
                                src_slot: narrow(meta.source.offset as usize / 8)?,
                                success_slot: narrow(meta.success.offset as usize / 8)?,
                                byte_shape: meta.byte_shape,
                            },
                        },
                    })?;
                    let inst = lower.b.ins().call(reference, &[a, b, zero, nb]);
                    lower.b.set_srcloc(ir::SourceLoc::default());
                    let [reply] = lower.b.inst_results(inst) else {
                        return Err("append result arity".into());
                    };
                    let reply = *reply;
                    let yes = lower.equals(reply, 0);
                    let denied = lower.equals(reply, -7);
                    let valid = lower.b.ins().bor(yes, denied);
                    lower.require(valid);
                    let yes = lower.b.ins().uextend(I64, yes);
                    lower.b.ins().jump(join, &[yes]);
                    lower.b.switch_to_block(join);
                    let result = lower.b.block_params(join)[0];
                    let shape = lower.copy_shape(*success)?;
                    if !lower.shape_is(shape, Ty::Bool)
                        || meta.success.width != 1
                        || frame.slots()[*success].reserved_width() != 8
                    {
                        return Err("append Bool slot shape differs".into());
                    }
                    lower.upper(result, 1);
                    lower
                        .b
                        .ins()
                        .stack_store(result, lower.slot, meta.success.offset as i32);
                    marker(&mut lower, frame, at, TextMachinePhase::Local)?;
                }
                ComposedByteInstruction::TextAt { owner, dest, .. } => {
                    typed_owner(frame, *owner, OwnerFlavor::Utf8Text)?;
                    lower.at(*owner, *dest)?;
                    marker(&mut lower, frame, at, TextMachinePhase::Local)?;
                }
                ComposedByteInstruction::TextMove { source, dest } => {
                    if typed_owner(frame, *source, OwnerFlavor::Utf8Text)?
                        != typed_owner(frame, *dest, OwnerFlavor::Utf8Text)?
                        || source == dest
                    {
                        return Err("text move owner type differs".into());
                    }
                    let token = lower.handle(*source, false)?;
                    lower.vacant(*dest)?;
                    lower.clear(*source)?;
                    lower.owner_store(*dest, token)?;
                    marker(&mut lower, frame, at, TextMachinePhase::Local)?;
                }
                ComposedByteInstruction::TextDrop { owner } => {
                    typed_owner(frame, *owner, OwnerFlavor::Utf8Text)?;
                    let token = lower.handle(*owner, false)?;
                    let result = lower.primitive(P::Release, *owner, None, &[token])?;
                    lower.exact(result, 0);
                    lower.clear(*owner)?;
                    marker(&mut lower, frame, at, TextMachinePhase::Local)?;
                }
                ComposedByteInstruction::ScopedCall { .. } => {
                    return Err("scoped call outside private native text profile".into());
                }
                ComposedByteInstruction::IntoBytes { source, dest } => {
                    if frame.conversion(at)
                        != Some(TextMachineConversion::IntoBytes {
                            source: narrow(*source)?,
                            dest: narrow(*dest)?,
                        })
                        || typed_owner(frame, *source, OwnerFlavor::Utf8Text)?.shape
                            != typed_owner(frame, *dest, OwnerFlavor::Vector)?.shape
                        || source == dest
                    {
                        return Err("into_bytes source binding differs".into());
                    }
                    let token = lower.handle(*source, false)?;
                    lower.vacant(*dest)?;
                    lower.clear(*source)?;
                    lower.owner_store(*dest, token)?;
                    marker(&mut lower, frame, at, TextMachinePhase::IntoBytes)?;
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
                if frame.abi() != TextMachineAbi::EntryU8 {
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
                    if matches!(s.role(), TextMachineRole::Owner { .. }) {
                        lower.vacant(i)?;
                    }
                }
                marker(&mut lower, frame, at, TextMachinePhase::Return)?;
                lower.b.ins().return_(&[*v]);
            }
            ComposedByteExit::Mutation(_) => {
                return Err("mutation outside native text profile".into());
            }
            ComposedByteExit::ReturnUnit => {
                return Err("unit return outside private native text profile".into());
            }
            ComposedByteExit::ReturnOwner(local) => {
                if frame.return_owner_local(at) != Some(narrow(*local)?)
                    || frame.unique_return_owner_local() != Some(narrow(*local)?)
                {
                    return Err("composed returned role differs".into());
                }
                let owner = match frame.abi() {
                    TextMachineAbi::FreshOwner { owner }
                    | TextMachineAbi::TakeReturnOwner { owner, .. } => owner,
                    _ => return Err("owner result outside helper ABI".into()),
                };
                if owner_type(frame, *local)? != owner {
                    return Err("text return owner type differs".into());
                }
                let token = lower.handle(*local, false)?;
                for (i, s) in frame.slots().iter().enumerate() {
                    if i != *local && matches!(s.role(), TextMachineRole::Owner { .. }) {
                        lower.vacant(i)?;
                    }
                }
                marker(&mut lower, frame, at, TextMachinePhase::Return)?;
                lower.clear(*local)?;
                lower.b.ins().return_(&[token]);
            }
            ComposedByteExit::TryFromUtf8 {
                source,
                ok_dest,
                err_dest,
                ok_block,
                err_block,
            } => {
                let expected = TextMachineConversion::TryFromUtf8 {
                    source: narrow(*source)?,
                    ok_dest: narrow(*ok_dest)?,
                    err_dest: narrow(*err_dest)?,
                    ok_block: narrow(*ok_block)?,
                    err_block: narrow(*err_block)?,
                };
                let v = frame
                    .utf8_validation(at)
                    .ok_or("missing sealed UTF8 validation obligation")?;
                let raw = typed_owner(frame, *source, OwnerFlavor::Vector)?;
                if frame.conversion(at) != Some(expected)
                    || v.source != narrow(*source)?
                    || v.site != at
                    || v.max_initialized_bytes != CAP
                    || v.invalid_reply != 0
                    || v.valid_reply != 1
                    || raw != typed_owner(frame, *err_dest, OwnerFlavor::Vector)?
                    || raw.shape != typed_owner(frame, *ok_dest, OwnerFlavor::Utf8Text)?.shape
                    || !lower.shape_is(raw.shape, Ty::U8)
                    || source == ok_dest
                    || source == err_dest
                    || ok_dest == err_dest
                    || ok_block == err_block
                {
                    return Err("UTF8 conversion source binding differs".into());
                }
                let token = lower.handle(*source, false)?;
                lower.vacant(*ok_dest)?;
                lower.vacant(*err_dest)?;
                marker(&mut lower, frame, at, TextMachinePhase::Utf8Validate)?;
                let (id, reference) = utf8.ok_or("absent exact UTF8 import")?;
                lower.source_loc(Tag::Utf8Call {
                    id,
                    site: TextTypedUtf8CallSite {
                        offset: 0,
                        block: at.block,
                        source: narrow(*source)?,
                    },
                })?;
                let call = lower.b.ins().call(reference, &[token]);
                lower.b.set_srcloc(ir::SourceLoc::default());
                let [reply] = lower.b.inst_results(call) else {
                    return Err("UTF8 runtime result arity".into());
                };
                let reply = *reply;
                lower.upper(reply, 1);
                let valid = lower.equals(reply, 1);
                let ok = lower.b.create_block();
                let err = lower.b.create_block();
                lower.b.ins().brif(valid, ok, &[], err, &[]);
                for (branch, dest, next, phase) in [
                    (ok, *ok_dest, *ok_block, TextMachinePhase::Utf8Ok),
                    (err, *err_dest, *err_block, TextMachinePhase::Utf8Err),
                ] {
                    lower.b.switch_to_block(branch);
                    lower.clear(*source)?;
                    lower.owner_store(dest, token)?;
                    marker(&mut lower, frame, at, phase)?;
                    lower.b.ins().jump(lower.blocks[&next], &[]);
                }
            }
        }
    }
    lower.b.seal_all_blocks();
    lower.b.finalize();
    Ok(lower.tags)
}

struct CapturedFrame {
    frame: TextTypedFixtureFrame,
    bytes: Vec<u8>,
    append_calls: Vec<TextAppendLinkedSite>,
}
fn capture_text(
    plan: &dyn MachineView<'_>,
    frame: &TextMachineFrame,
    before: &ir::Function,
    code: &CompiledCode,
    tags: &[Tag],
) -> Result<CapturedFrame, String> {
    let extent = frame.explicit_frame_bytes();
    let mut sized = before.sized_stack_slots.iter();
    let (slot, data) = sized.next().ok_or("missing composed explicit slot")?;
    if sized.next().is_some()
        || data.kind != ir::StackSlotKind::ExplicitSlot
        || data.size != extent
        || data.align_shift < 3
        || code.sized_stackslot_offsets.len() != 1
        || !code.dynamic_stackslot_offsets.is_empty()
        || code.frame_size > 4096
        || !code.frame_size.is_multiple_of(16)
    {
        return Err("unsupported compiled text frame".into());
    }
    let slot_offset = *code
        .sized_stackslot_offsets
        .get(slot)
        .ok_or("missing composed compiled stack offset")?;
    if !slot_offset.is_multiple_of(8)
        || slot_offset
            .checked_add(extent)
            .is_none_or(|end| end > code.frame_size)
    {
        return Err("composed slot outside compiled frame".into());
    }
    let mut owners = Vec::new();
    let mut copies = Vec::new();
    for (local, s) in frame.slots().iter().enumerate() {
        let cell = narrow((s.offset() / 8) as usize)?;
        match s.role() {
            TextMachineRole::Owner { owner, .. } => owners.push(TextTypedOwner {
                local: narrow(local)?,
                slot: cell,
                shape: narrow(owner.shape)?,
                flavor: flavor(owner.flavor),
                stride: narrow(
                    plan.graph()
                        .layout(owner.shape)
                        .ok_or("missing composed owner shape")?
                        .stride() as usize,
                )?,
            }),
            TextMachineRole::Copy { shape, .. } => copies.push(TypedSampleCopy {
                local: narrow(local)?,
                slot: cell,
                shape: narrow(shape)?,
                width: narrow(s.width() as usize)?,
            }),
        }
    }
    // Exact independently compiled instruction identities, no inferred source
    // marker range or machine call offset supplied by the fixture caller.
    let mut found = BTreeSet::new();
    for block in before.layout.blocks() {
        for inst in before.layout.block_insts(block) {
            let index = before
                .srcloc(inst)
                .bits()
                .checked_sub(1)
                .map(|v| v as usize);
            let tag = index.and_then(|i| tags.get(i));
            if let ir::InstructionData::Call {
                func_ref,
                opcode: ir::Opcode::Call,
                ..
            } = before.dfg.insts[inst]
            {
                let id = match tag {
                    Some(
                        Tag::Call { id, .. }
                        | Tag::Helper { id, .. }
                        | Tag::Utf8Call { id, .. }
                        | Tag::AppendCall { id, .. },
                    ) => id,
                    _ => return Err("text call lacks exact source tag".into()),
                };
                if target_id(before, &before.dfg.ext_funcs[func_ref].name)? != id.as_u32()
                    || !found.insert(index.ok_or("missing text call index")?)
                {
                    return Err("composed actual call identity differs".into());
                }
            } else if let Some(tag) = tag {
                if !matches!(tag, Tag::TextMarker(_)) {
                    return Err("unexpected composed source tag on instruction".into());
                }
                let ir::InstructionData::StackStore {
                    opcode: ir::Opcode::StackStore,
                    stack_slot,
                    offset,
                    arg,
                } = before.dfg.insts[inst]
                else {
                    return Err("text marker not exact stack store".into());
                };
                if stack_slot != slot
                    || offset != ir::immediates::Offset32::new(frame.marker_offset() as i32)
                    || before.dfg.value_type(arg) != I64
                    || !found.insert(index.ok_or("missing text marker index")?)
                {
                    return Err("text marker slot identity differs".into());
                }
            }
        }
    }
    if found.len() != tags.len() {
        return Err("composed CLIF tag coverage differs".into());
    }
    let bytes = code.code_buffer();
    let locs = code.buffer.get_srclocs_sorted();
    let mut finalized = BTreeSet::new();
    let mut primitives = Vec::new();
    let mut calls = Vec::new();
    let mut utf8_calls = Vec::new();
    let mut append_calls = Vec::new();
    let mut relocs = code.buffer.relocs().iter().collect::<Vec<_>>();
    relocs.sort_unstable_by_key(|r| r.offset);
    for reloc in relocs {
        let FinalizedRelocTarget::ExternalName(name) = &reloc.target else {
            return Err("unexpected composed relocation".into());
        };
        let start = reloc
            .offset
            .checked_sub(1)
            .ok_or("composed relocation lacks opcode")?;
        let end = start.checked_add(5).ok_or("composed relocation overflow")?;
        let mut matches = locs.iter().filter(|l| l.start <= start && end <= l.end);
        let loc = matches
            .next()
            .ok_or("composed relocation lacks compiled source range")?;
        if matches.next().is_some() {
            return Err("ambiguous text call range".into());
        }
        let index = loc
            .loc
            .bits()
            .checked_sub(1)
            .ok_or("missing composed finalized tag")? as usize;
        let id = match tags.get(index) {
            Some(Tag::Call { id, site }) => {
                let mut site = *site;
                site.offset = start;
                primitives.push(site);
                id
            }
            Some(Tag::Helper { id, site }) => {
                let mut site = *site;
                site.offset = start;
                calls.push(site);
                id
            }
            Some(Tag::Utf8Call { id, site }) => {
                let mut site = *site;
                site.offset = start;
                utf8_calls.push(site);
                id
            }
            Some(Tag::AppendCall { id, site }) => {
                let mut site = *site;
                site.offset = start;
                append_calls.push(site);
                id
            }
            _ => return Err("text relocation wrong source tag".into()),
        };
        if reloc.kind != Reloc::X86CallPCRel4
            || reloc.addend != -4
            || target_id(before, name)? != id.as_u32()
            || bytes
                .get(start as usize..end as usize)
                .is_none_or(|b| b != [0xe8, 0, 0, 0, 0])
            || !finalized.insert(index)
        {
            return Err("unsupported composed direct relocation".into());
        }
    }
    let mut markers = Vec::new();
    for (index, tag) in tags.iter().enumerate() {
        let Tag::TextMarker(marker) = tag else {
            continue;
        };
        let mut ranges = locs
            .iter()
            .filter(|l| l.loc.bits() == (index + 1) as u32 && l.start < l.end);
        let l = ranges
            .next()
            .ok_or("text marker lacks actual compiled range")?;
        if ranges.next().is_some() || l.end as usize > bytes.len() || !finalized.insert(index) {
            return Err("ambiguous text marker range".into());
        }
        let mut m = *marker;
        m.start = l.start;
        m.end = l.end;
        markers.push(m);
    }
    if finalized.len() != tags.len() {
        return Err("composed compiled tag coverage differs".into());
    }
    markers.sort_unstable_by_key(|m| m.start);
    let mut ranges = primitives
        .iter()
        .map(|s| (s.offset, s.offset + 5))
        .chain(calls.iter().map(|s| (s.offset, s.offset + 5)))
        .chain(utf8_calls.iter().map(|s| (s.offset, s.offset + 5)))
        .chain(append_calls.iter().map(|s| (s.offset, s.offset + 5)))
        .chain(markers.iter().map(|m| (m.start, m.end)))
        .collect::<Vec<_>>();
    ranges.sort_unstable();
    if ranges.windows(2).any(|p| p[0].1 > p[1].0) {
        return Err("text call/marker ranges overlap".into());
    }
    Ok(CapturedFrame {
        frame: TextTypedFixtureFrame {
            function: frame.function(),
            frame_size: code.frame_size,
            slot_offset,
            slot_words: narrow(extent as usize / 8)?,
            owners,
            copies,
            marker_slot: narrow(frame.marker_offset() as usize / 8)?,
            markers,
            primitives,
            calls,
            utf8_calls,
            conversions: frame
                .conversions()
                .map(|(site, conv)| TextTypedConversionSite {
                    block: site.block,
                    op: site.op,
                    conversion: match *conv {
                        TextMachineConversion::TryFromUtf8 {
                            source,
                            ok_dest,
                            err_dest,
                            ok_block,
                            err_block,
                        } => TextTypedConversion::TryFromUtf8 {
                            source,
                            ok_dest,
                            err_dest,
                            ok_block,
                            err_block,
                        },
                        TextMachineConversion::IntoBytes { source, dest } => {
                            TextTypedConversion::IntoBytes { source, dest }
                        }
                    },
                })
                .collect(),
            abi: abi(frame)?,
        },
        bytes: bytes.to_vec(),
        append_calls,
    })
}
impl CapturedFrame {
    fn bind(&self, image: &[u8], entry: u16, linked: bool) -> Result<(), String> {
        let file = ElfFile64::<cranelift_object::object::Endianness>::parse(image)
            .map_err(|e| e.to_string())?;
        let name = symbol(self.frame.function, entry);
        let mut matches = file.symbols().filter(|s| s.name() == Ok(name.as_str()));
        let f = matches.next().ok_or("missing exact text frame symbol")?;
        if matches.next().is_some()
            || !f.is_definition()
            || f.is_global() != (self.frame.function == entry)
            || f.kind() != SymbolKind::Text
        {
            return Err("text frame symbol differs".into());
        }
        let section = file
            .section_by_index(f.section_index().ok_or("missing text frame section")?)
            .map_err(|e| e.to_string())?;
        let actual = section
            .data_range(f.address(), f.size())
            .map_err(|e| e.to_string())?
            .ok_or("text frame outside section")?;
        if actual.len() != self.bytes.len() {
            return Err("text frame compiled extent differs".into());
        }
        let mut expected = self.bytes.clone();
        // Only exact captured PC-relative immediates may be relocated; the
        // observer checks the actual linked call destinations independently.
        if linked {
            for offset in self
                .frame
                .primitives
                .iter()
                .map(|p| p.offset)
                .chain(self.frame.calls.iter().map(|c| c.offset))
                .chain(self.frame.utf8_calls.iter().map(|c| c.offset))
                .chain(self.append_calls.iter().map(|c| c.offset))
            {
                let start = offset as usize + 1;
                let end = start + 4;
                expected
                    .get_mut(start..end)
                    .ok_or("composed relocation outside captured bytes")?
                    .copy_from_slice(
                        actual
                            .get(start..end)
                            .ok_or("composed relocation outside linked bytes")?,
                    );
            }
        }
        if actual != expected {
            return Err("text frame differs from original compiled bytes".into());
        }
        Ok(())
    }
}
fn object(
    plan: &PreparedComposedTextMachineLayout<'_>,
) -> Result<(Vec<u8>, Vec<CapturedFrame>), String> {
    object_with_layout(plan)
}
fn object_with_layout(plan: &dyn MachineView<'_>) -> Result<(Vec<u8>, Vec<CapturedFrame>), String> {
    let live = closure(plan)?;
    let imports = required(plan, &live)?;
    let needs_utf8 = live.iter().any(|f| {
        plan.frames()[*f]
            .conversions()
            .any(|(_, c)| matches!(c, TextMachineConversion::TryFromUtf8 { .. }))
    });
    if !needs_utf8 {
        return Err("text fixture must have a checked UTF8 conversion".into());
    }
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "rable-private-composed-text", default_libcall_names())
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
    let (utf8_name, arity) = buffer_link::UTF8_FUNCTION;
    if arity != 1 {
        return Err("unexpected UTF8 runtime arity".into());
    }
    let mut utf8_sig = ir::Signature::new(isa::CallConv::SystemV);
    utf8_sig.params.push(ir::AbiParam::new(I64));
    utf8_sig.returns.push(ir::AbiParam::new(I64));
    let utf8_id = module
        .declare_function(utf8_name, Linkage::Import, &utf8_sig)
        .map_err(|e| e.to_string())?;
    let needs_append = live.iter().any(|f| {
        plan.graph().frames()[*f]
            .blocks
            .iter()
            .enumerate()
            .any(|(b, block)| {
                block.instructions.iter().enumerate().any(|(i, _)| {
                    source_site(&plan.frames()[*f], b, Some(i))
                        .ok()
                        .and_then(|at| plan.append_site(at))
                        .is_some()
                })
            })
    });
    let append_id = if needs_append {
        let (name, arity) = buffer_link::APPEND_FUNCTION;
        if arity != 4 {
            return Err("append runtime arity".into());
        }
        let mut sig = ir::Signature::new(isa::CallConv::SystemV);
        sig.params = vec![ir::AbiParam::new(I64); arity];
        sig.returns.push(ir::AbiParam::new(I64));
        Some(
            module
                .declare_function(name, Linkage::Import, &sig)
                .map_err(|e| e.to_string())?,
        )
    } else {
        None
    };
    let mut captured = Vec::new();
    for &function in &live {
        let id = functions[&function];
        let frame = &plan.frames()[function];
        let mut ctx = module.make_context();
        ctx.func = ir::Function::with_name_signature(
            ir::UserFuncName::user(0, id.as_u32()),
            signatures[&function].clone(),
        );
        let tags = lower_text(
            &mut module,
            &mut ctx,
            plan,
            frame,
            &functions,
            &runtime_ids,
            (Some(utf8_id), append_id),
        )?;
        let before = ctx.func.clone();
        ctx.verify(module.isa()).map_err(|e| e.to_string())?;
        module
            .define_function(id, &mut ctx)
            .map_err(|e| e.to_string())?;
        captured.push(capture_text(
            plan,
            frame,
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
            .chain(std::iter::once(utf8_name))
            .chain(needs_append.then_some(buffer_link::APPEND_FUNCTION.0))
            .collect(),
        &["rable_main"].into(),
    )?;
    for c in &captured {
        c.bind(&bytes, plan.entry(), false)?;
    }
    Ok((bytes, captured))
}

// The descriptor is generated from the original compiler capture. It has no
// publication or process authority and is reused for a separately linked
// exact fixed native regression only after independent model validation.
fn descriptor_from_capture(
    plan: &dyn MachineView<'_>,
    captured: Vec<CapturedFrame>,
) -> Result<TextTypedFixturePlan, String> {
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
    Ok(TextTypedFixturePlan {
        entry: plan.entry(),
        frames: captured.into_iter().map(|c| c.frame).collect(),
        shapes,
        max_growth_responses: narrow(plan.max_growth_responses())?,
        event_bound: plan.event_bound(),
        max_depth: plan.max_depth(),
        max_activations: plan.max_activations(),
        byte_shape: narrow(
            plan.graph()
                .verified_module()
                .module()
                .shapes
                .iter()
                .position(|ty| ty == &Ty::U8)
                .ok_or("missing canonical byte shape")?,
        )?,
    })
}

// Retain the one linked image as non-executable private evidence only. No path
// getter, publication conversion, or process authority exists in this module.
#[cfg(test)]
struct PreparedFixture<'p, 'g> {
    plan: &'p PreparedComposedTextMachineLayout<'g>,
    descriptor: TextTypedFixturePlan,
    bytes: Vec<u8>,
    directory: tempfile::TempDir,
    path: std::path::PathBuf,
}
#[cfg(test)]
fn prepare_fixture<'p, 'g>(
    plan: &'p PreparedComposedTextMachineLayout<'g>,
) -> Result<PreparedFixture<'p, 'g>, String> {
    use std::os::unix::fs::PermissionsExt;
    let (object, captured) = object(plan)?;
    let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
    let path = directory.path().join("model-only-composed-text");
    let runtime = buffer_link::compile_buffer_runtime(true, false)?;
    link_parts(&object, Some(&runtime), None, &path)?;
    fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).map_err(|e| e.to_string())?;
    let path = fs::canonicalize(path).map_err(|e| e.to_string())?;
    let bytes = read_image(&path)?;
    for c in &captured {
        c.bind(&bytes, plan.entry(), true)?;
    }
    let descriptor = descriptor_from_capture(plan, captured)?;
    let candidate = PreparedFixture {
        plan,
        descriptor,
        bytes,
        directory,
        path,
    };
    candidate.check_bytes()?;
    Ok(candidate)
}
#[cfg(test)]
impl PreparedFixture<'_, '_> {
    fn check_bytes(&self) -> Result<(), String> {
        use std::os::unix::fs::PermissionsExt;
        check_image(&self.path, &self.directory, &self.bytes)?;
        if fs::symlink_metadata(&self.path)
            .map_err(|e| e.to_string())?
            .permissions()
            .mode()
            & 0o777
            != 0o400
        {
            return Err("text model-only mode changed".into());
        }
        Ok(())
    }
    fn observe(
        &self,
        schedule: &[ResourceFixtureAllocation],
    ) -> Result<TextTypedObservation, String> {
        if self.plan.capacity_limit() != CAP || schedule.len() > self.plan.max_growth_responses() {
            return Err("text model observation outside sealed bound".into());
        }
        self.check_bytes()?;
        let observed = model_closed_text_typed_elf(&self.bytes, FUEL, &self.descriptor, schedule);
        self.check_bytes()?;
        observed
    }
}

#[test]
fn exact_private_text_emission_valid_invalid_and_denied() {
    use rable_logic::{
        prepare_composed_text_graph, prepare_composed_text_machine_layout, verify_sequence_module,
    };
    use rable_semantics::TextTypedEvent;
    const SOURCE: &str = r#"
#[verified] fn keep(t:String)->String effects [Alloc]
ensures{proof_same_owner(result,old(t))}
ensures{proof_cap(result)==proof_cap(old(t)) && proof_prefix(result)==proof_prefix(old(t))}
{let n:u64=string_byte_len(&t);return t;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==42 || result==43}
{
 let mut bytes:Vec<u8>=vec_empty::<u8>();let peer:Vec<u16>=vec_empty::<u16>();
 let ready:bool=vec_try_reserve(&mut bytes,2);
 if ready{}else{vec_drop(bytes);vec_drop(peer);return 20;}
 let a:bool=vec_try_push(&mut bytes,194);let b:bool=vec_try_push(&mut bytes,128);
 match string_try_from_utf8(bytes) {
  Result::<String,Vec<u8>>::Ok(t)=>{
   let returned:String=keep(t);let b:u8=string_byte_at(&returned,1);
   let raw:Vec<u8>=string_into_bytes(returned);vec_drop(raw);vec_drop(peer);return 42;
  },
  Result::<String,Vec<u8>>::Err(v)=>{vec_drop(v);vec_drop(peer);return 43;},
 }
}
"#;
    use ResourceFixtureAllocation as A;
    for (valid, expected) in [(true, 42), (false, 43)] {
        let source = if valid {
            SOURCE.to_owned()
        } else {
            SOURCE.replace(
                "vec_try_push(&mut bytes,128)",
                "vec_try_push(&mut bytes,127)",
            )
        };
        let module =
            rable_mir::owned_sequence::lower_module(&rable_syntax::parse(&source).unwrap())
                .unwrap();
        let proof = verify_sequence_module(&module).unwrap();
        let graph = prepare_composed_text_graph(&proof).unwrap();
        let plan = prepare_composed_text_machine_layout(&graph).unwrap();
        let candidate = prepare_fixture(&plan).unwrap();
        let observation = candidate.observe(&[A::Available]).unwrap();
        assert_eq!(observation.elf.exit, expected);
        let utf8 = observation
            .events
            .iter()
            .filter_map(|e| match e {
                TextTypedEvent::Utf8(v) => Some(v),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(utf8.len(), 1);
        assert_eq!(utf8[0].result, u8::from(valid));
        assert_eq!(utf8[0].before, utf8[0].after);
        let denied = candidate.observe(&[A::Denied]).unwrap();
        assert_eq!(denied.elf.exit, 20);
        assert!(
            !denied
                .events
                .iter()
                .any(|e| matches!(e, TextTypedEvent::Utf8(_)))
        );
    }
}

#[path = "composed_text_differential.rs"]
mod differential;

#[path = "composed_text_compare.rs"]
mod compare;

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
#[path = "composed_text_fixture_native.rs"]
mod native;

#[path = "composed_text_append_build.rs"]
mod append_build;

#[path = "composed_text_build.rs"]
mod build;
pub use build::{TextArtifactReport, build_text_elf};

#[cfg(test)]
const APPEND_GROWTH_SOURCE: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==21 || result==22 || result==42} {
 let mut a:Vec<u8>=vec_empty::<u8>();
 let mut b:Vec<u8>=vec_empty::<u8>();
 let peer:Vec<u16>=vec_empty::<u16>();
 let first:bool=vec_try_reserve(&mut a,2);
 if first{}else{vec_drop(a);vec_drop(b);vec_drop(peer);return 20;}
 let second:bool=vec_try_reserve(&mut b,3);
 if second{}else{vec_drop(a);vec_drop(b);vec_drop(peer);return 21;}
 let a0:bool=vec_try_push(&mut a,194);let a1:bool=vec_try_push(&mut a,128);
 let b0:bool=vec_try_push(&mut b,226);let b1:bool=vec_try_push(&mut b,130);let b2:bool=vec_try_push(&mut b,172);
 match string_try_from_utf8(a) {
 Result::<String,Vec<u8>>::Ok(t)=>{
   let mut dst:String=t;
   match string_try_from_utf8(b) {
   Result::<String,Vec<u8>>::Ok(src)=>{
     let appended:bool=string_try_append(&mut dst,&src);
     if appended {let n:u64=string_byte_len(&dst);let last:u8=string_byte_at(&dst,4);let source_last:u8=string_byte_at(&src,2);string_drop(dst);string_drop(src);vec_drop(peer);return 42;}
     else {let n:u64=string_byte_len(&dst);let last:u8=string_byte_at(&dst,1);let source_last:u8=string_byte_at(&src,2);string_drop(dst);string_drop(src);vec_drop(peer);return 22;}
   },
   Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);string_drop(dst);vec_drop(peer);return 99;},
   }
 },
 Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);vec_drop(b);vec_drop(peer);return 99;},
 }
}
"#;

#[test]
fn private_append_multibyte_model_exact_full_short_histories() {
    evaluate_private_append_histories(ExpectedPrivateAppend::Growth);
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ExpectedPrivateAppend {
    Growth,
    NoGrowth,
    Refusal,
}

#[cfg(test)]
impl ExpectedPrivateAppend {
    fn source(self) -> &'static str {
        match self {
            Self::Growth => APPEND_GROWTH_SOURCE,
            Self::NoGrowth => include_str!("../tests/fixtures/private_text_append_no_growth.rb"),
            Self::Refusal => include_str!("../tests/fixtures/private_text_append_cap_refusal.rb"),
        }
    }
    fn normal(self) -> u8 {
        if self == Self::Refusal { 44 } else { 42 }
    }
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum AppendImageMode {
    ModelOnly,
    Physical,
}
#[cfg(test)]
impl AppendImageMode {
    fn permissions(self) -> u32 {
        match self {
            Self::ModelOnly => 0o400,
            Self::Physical => 0o500,
        }
    }
}
#[cfg(test)]
struct AppendImage<'p, 'g> {
    kind: ExpectedPrivateAppend,
    plan: &'p rable_logic::PreparedComposedTextAppendLayout<'g>,
    mode: AppendImageMode,
    desc: rable_semantics::TextTypedAppendFixturePlan,
    sealed_desc: rable_semantics::TextTypedAppendFixturePlan,
    bytes: Vec<u8>,
    directory: tempfile::TempDir,
    path: std::path::PathBuf,
    original: fs::File,
}
#[cfg(test)]
impl<'p, 'g> AppendImage<'p, 'g> {
    fn new(
        kind: ExpectedPrivateAppend,
        plan: &'p rable_logic::PreparedComposedTextAppendLayout<'g>,
        mode: AppendImageMode,
    ) -> Result<Self, String> {
        use rable_logic::{
            prepare_composed_byte_graph, prepare_composed_text_machine_layout,
            prepare_native_sequence_layout,
        };
        use std::os::unix::fs::PermissionsExt;
        let verified = plan.graph().verified_module();
        let module = differential::lower(kind.source());
        compare::check_scope(&module)?;
        if verified.module() != &module
            || plan.capacity_limit() != CAP
            || plan.max_growth_responses() != 3
            || prepare_composed_text_machine_layout(plan.graph()).is_ok()
            || prepare_native_sequence_layout(verified).is_ok()
            || prepare_composed_byte_graph(verified).is_ok()
        {
            return Err("append exact source/profile differs".into());
        }
        let (obj, captured) = object_with_layout(plan)?;
        let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
        fs::set_permissions(directory.path(), fs::Permissions::from_mode(0o700))
            .map_err(|e| e.to_string())?;
        let path = directory.path().join(match mode {
            AppendImageMode::ModelOnly => "append-model-only",
            AppendImageMode::Physical => "append-fixed-original",
        });
        if !matches!(fs::symlink_metadata(&path),Err(e) if e.kind()==std::io::ErrorKind::NotFound) {
            return Err("append destination already exists".into());
        }
        let runtime = buffer_link::compile_buffer_runtime(true, true)?;
        link_parts(&obj, Some(&runtime), None, &path)?;
        fs::set_permissions(&path, fs::Permissions::from_mode(mode.permissions()))
            .map_err(|e| e.to_string())?;
        let path = fs::canonicalize(path).map_err(|e| e.to_string())?;
        let bytes = read_image(&path)?;
        for c in &captured {
            c.bind(&bytes, plan.entry(), true)?;
        }
        let append_sites = captured
            .iter()
            .flat_map(|f| f.append_calls.iter().copied())
            .collect::<Vec<_>>();
        let [linked] = append_sites.as_slice() else {
            return Err("expected exactly one captured append site".into());
        };
        let all_sites = plan.append().sites().collect::<Vec<_>>();
        let [meta] = all_sites.as_slice() else {
            return Err("expected exactly one sealed append site".into());
        };
        if (
            linked.role.function,
            linked.role.block,
            Some(linked.role.op),
            linked.role.dst_local,
            linked.role.src_local,
            linked.role.success_local,
            linked.role.dst_slot,
            linked.role.src_slot,
            linked.role.success_slot,
            linked.role.byte_shape,
        ) != (
            meta.site.function,
            meta.site.block,
            meta.site.op,
            meta.destination.local,
            meta.source.local,
            meta.success.local,
            narrow(meta.destination.offset as usize / 8)?,
            narrow(meta.source.offset as usize / 8)?,
            narrow(meta.success.offset as usize / 8)?,
            meta.byte_shape,
        ) {
            return Err("append exact linked role differs".into());
        }
        let desc = rable_semantics::TextTypedAppendFixturePlan {
            text: descriptor_from_capture(plan, captured)?,
            append_sites,
        };
        differential::check_descriptor(plan, &desc.text)?;
        let original = fs::File::open(&path).map_err(|e| e.to_string())?;
        let result = Self {
            kind,
            plan,
            mode,
            sealed_desc: desc.clone(),
            desc,
            bytes,
            directory,
            path,
            original,
        };
        result.check()?;
        Ok(result)
    }
    fn check(&self) -> Result<(), String> {
        use std::os::unix::fs::{FileExt, MetadataExt, PermissionsExt};
        let dir = fs::symlink_metadata(self.directory.path()).map_err(|e| e.to_string())?;
        let meta = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        let retained = self.original.metadata().map_err(|e| e.to_string())?;
        if !dir.is_dir()
            || dir.permissions().mode() & 0o7777 != 0o700
            || !meta.is_file()
            || meta.dev() != retained.dev()
            || meta.ino() != retained.ino()
            || meta.nlink() != 1
            || retained.nlink() != 1
            || !retained.is_file()
            || retained.len() != self.bytes.len() as u64
            || meta.len() != retained.len()
            || retained.permissions().mode() & 0o7777 != self.mode.permissions()
            || meta.permissions().mode() & 0o7777 != self.mode.permissions()
        {
            return Err("append original identity or mode differs".into());
        }
        // Check bytes from the held original descriptor, not just its pathname.
        // The size was already compared to the bounded captured image.
        let mut held = vec![0; self.bytes.len()];
        self.original
            .read_exact_at(&mut held, 0)
            .map_err(|e| e.to_string())?;
        let after = self.original.metadata().map_err(|e| e.to_string())?;
        if held != self.bytes
            || after.len() != retained.len()
            || after.dev() != retained.dev()
            || after.ino() != retained.ino()
            || after.nlink() != retained.nlink()
            || after.permissions().mode() != retained.permissions().mode()
            || (
                after.ctime(),
                after.ctime_nsec(),
                after.mtime(),
                after.mtime_nsec(),
            ) != (
                retained.ctime(),
                retained.ctime_nsec(),
                retained.mtime(),
                retained.mtime_nsec(),
            )
        {
            return Err("append held original bytes or metadata changed".into());
        }
        if self.desc != self.sealed_desc {
            return Err("append linked descriptors differ".into());
        }
        differential::check_descriptor(self.plan, &self.desc.text)?;
        check_image(&self.path, &self.directory, &self.bytes)
    }
    fn observe(
        &self,
        s: &[ResourceFixtureAllocation],
    ) -> Result<rable_semantics::TextTypedAppendDecodedObservation, String> {
        if s.len() > 3 {
            return Err("append observation outside response bound".into());
        }
        self.check()?;
        let actual =
            rable_semantics::model_closed_text_append_elf(&self.bytes, FUEL, &self.desc, s);
        self.check()?;
        actual
    }
}
#[cfg(test)]
fn evaluate_private_append_histories(kind: ExpectedPrivateAppend) {
    use rable_logic::{
        prepare_composed_text_append_layout, prepare_composed_text_graph, verify_sequence_module,
    };
    let module = differential::lower(kind.source());
    let proof = verify_sequence_module(&module).unwrap();
    let graph = prepare_composed_text_graph(&proof).unwrap();
    let plan = prepare_composed_text_append_layout(&graph).unwrap();
    let retained = AppendImage::new(kind, &plan, AppendImageMode::ModelOnly).unwrap();
    compare_append_evidence(&retained);
}
#[cfg(test)]
fn compare_append_evidence(fixture: &AppendImage<'_, '_>) {
    use compare::History;
    use rable_logic::{ByteSequenceEvent, ComposedByteEvent};
    use rable_semantics::ResourceFixtureAllocation as A;
    let layout = fixture.plan;
    let route = fixture.kind;
    let normal = route.normal();
    let module = layout.graph().verified_module().module();
    let proof = layout.graph().verified_module();
    let descriptor = &fixture.desc;
    fixture.check().unwrap();
    let mut complete = Vec::new();
    let mut covered = Vec::new();
    let (mut short_complete, mut short_exhausted) = (0, 0);
    for n in (0..=3).rev() {
        for s in differential::schedules(n) {
            let actual = fixture.observe(&s);
            let expected = match s.as_slice() {
                [A::Denied, ..] => Some(20),
                [A::Available, A::Denied, ..] => Some(21),
                [A::Available, A::Available, A::Denied] => Some(22),
                [A::Available, A::Available, A::Available] => Some(normal),
                _ => None,
            };
            match compare::history(layout, &s).unwrap() {
                History::Complete(fact) => {
                    let observed = actual.unwrap_or_else(|e| panic!("append schedule {s:?}: {e}"));
                    assert_eq!(Some(fact.status), expected);
                    assert_eq!(
                        fact.consumed,
                        match fact.status {
                            20 => 1,
                            21 => 2,
                            _ => 3,
                        }
                    );
                    assert_eq!(
                        (
                            observed.text.elf.exit,
                            observed.text.elf.exit_arg,
                            observed.text.allocations_consumed,
                            observed.text.unused_allocations
                        ),
                        (
                            fact.status,
                            u64::from(fact.status),
                            fact.consumed,
                            s.len() - fact.consumed
                        )
                    );
                    differential::compare_decoded_with_append(
                        module,
                        &fact.steps,
                        &descriptor.text,
                        &observed.text,
                        Some(&observed.appends),
                    )
                    .unwrap();
                    if fact.status == normal
                        || (route == ExpectedPrivateAppend::Growth && fact.status == 22)
                    {
                        use rable_semantics::{
                            TextAppendAllocation as Allocation, TextAppendRoute as Route,
                        };
                        let [a] = observed.appends.as_slice() else {
                            panic!("expected exactly one real append observation");
                        };
                        match route {
                            ExpectedPrivateAppend::Growth => {
                                assert!(
                                    matches!(&a.route, Route::Runtime { allocation: Some(Allocation::Available),.. } if fact.status==normal)
                                        || matches!(&a.route,Route::Runtime {allocation:Some(Allocation::Denied),..} if fact.status==22)
                                );
                            }
                            ExpectedPrivateAppend::NoGrowth => {
                                assert!(matches!(
                                    &a.route,
                                    Route::Runtime {
                                        allocation: None,
                                        reply: 0,
                                        ..
                                    }
                                ));
                            }
                            ExpectedPrivateAppend::Refusal => {
                                assert!(matches!(&a.route, Route::BoundRefusal));
                            }
                        }
                        let before = a.before.iter().find(|h| h.id == a.destination.id).unwrap();
                        let source = a.before.iter().find(|h| h.id == a.source.id).unwrap();
                        let after = a.after.iter().find(|h| h.id == a.destination.id).unwrap();
                        let (old, capacity, suffix) = match route {
                            ExpectedPrivateAppend::Growth => {
                                (vec![194, 128], 2, vec![226, 130, 172])
                            }
                            ExpectedPrivateAppend::NoGrowth => {
                                (vec![194, 128], 8, vec![226, 130, 172])
                            }
                            ExpectedPrivateAppend::Refusal => (vec![97; 64], 64, vec![98]),
                        };
                        assert_eq!(before.bytes, old);
                        assert_eq!(before.capacity, capacity);
                        assert_eq!(source.bytes, suffix);
                        assert_eq!(source.capacity, suffix.len() as u64);
                        let mut final_bytes = old;
                        if route != ExpectedPrivateAppend::Refusal && fact.status == normal {
                            final_bytes.extend(suffix);
                            assert_eq!(a.success, 1);
                        } else {
                            assert_eq!(a.success, 0);
                        }
                        assert_eq!(after.capacity, capacity.max(final_bytes.len() as u64));
                        assert_eq!(after.bytes, final_bytes);
                        let peer = a
                            .before
                            .iter()
                            .find(|h| h.id != a.destination.id && h.id != a.source.id)
                            .expect("independent peer absent");
                        assert!(a.after.contains(peer));
                        assert_eq!(
                            peer.bytes,
                            if route == ExpectedPrivateAppend::Growth {
                                vec![]
                            } else {
                                vec![0x34, 0x12]
                            }
                        );
                        assert!(
                            a.before
                                .iter()
                                .any(|h| h.id == a.source.id && a.after.contains(h))
                        );
                    } else {
                        assert!(observed.appends.is_empty());
                    }
                    if n == 3 {
                        if !covered.contains(&fact.proof) {
                            covered.push(fact.proof.clone());
                        }
                        complete.push((s, fact));
                    } else {
                        let mut extensions =
                            complete.iter().filter(|(full, _)| full.starts_with(&s));
                        assert_eq!(extensions.clone().count(), 1usize << (3 - n));
                        assert!(extensions.all(|(_, f)| *f == fact));
                        short_complete += 1;
                    }
                }
                History::Exhausted { site, steps } => {
                    assert!(n < 3 && expected.is_none());
                    let e = actual.unwrap_err();
                    assert!(
                        differential::exhausted(&e),
                        "unexpected exhaustion {s:?}: {e}"
                    );
                    let mut extensions = complete.iter().filter(|(full, _)| full.starts_with(&s));
                    assert_eq!(extensions.clone().count(), 1usize << (3 - n));
                    assert!(extensions.all(|(_, f)| {
                        f.steps.starts_with(&steps)
                            && f.steps.get(steps.len()).is_some_and(|next| {
                                next.site == site
                                    && matches!(
                                        next.event,
                                        ComposedByteEvent::Operation(ByteSequenceEvent::Reserve {
                                            response: Some(_),
                                            ..
                                        }) | ComposedByteEvent::TextAppend {
                                            response: Some(_),
                                            ..
                                        }
                                    )
                            })
                    }));
                    short_exhausted += 1;
                }
            }
        }
    }
    assert_eq!(complete.len(), 8);
    assert_eq!(short_complete, 4);
    assert_eq!(short_exhausted, 3);
    assert!(proof.observations().iter().all(|p| covered.contains(p)));
    assert!(covered.iter().all(|p| proof.observations().contains(p)));
}

#[cfg(test)]
#[test]
fn private_append_without_growth_preserves_populated_peer() {
    evaluate_private_append_histories(ExpectedPrivateAppend::NoGrowth);
}

#[cfg(test)]
#[test]
fn private_append_capacity_refusal_preserves_populated_peer() {
    evaluate_private_append_histories(ExpectedPrivateAppend::Refusal);
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
#[path = "composed_text_append_fixture_native.rs"]
mod append_native;

#[cfg(test)]
pub(crate) fn own_text_sources() -> [(String, u8, usize); 3] {
    native::own_text_cases()
}
#[cfg(test)]
pub(crate) fn own_append_sources() -> [(&'static str, u8); 3] {
    [
        ExpectedPrivateAppend::Growth,
        ExpectedPrivateAppend::NoGrowth,
        ExpectedPrivateAppend::Refusal,
    ]
    .map(|k| (k.source(), k.normal()))
}
#[cfg(test)]
pub(crate) fn compare_own_text(
    plan: &PreparedComposedTextMachineLayout<'_>,
    desc: &TextTypedFixturePlan,
    case: usize,
    mut observe: impl FnMut(&[ResourceFixtureAllocation]) -> Result<TextTypedObservation, String>,
) -> Result<(u8, usize), String> {
    let facts = compare::compare_all(plan, desc, |s| {
        let actual = observe(s)?;
        native::own_text_literal(plan, desc, case, s, &actual)?;
        Ok(actual)
    })?;
    Ok((
        facts.normal,
        facts.count + facts.short_complete + facts.short_exhausted,
    ))
}
#[cfg(test)]
pub(crate) fn compare_own_append(
    plan: &rable_logic::PreparedComposedTextAppendLayout<'_>,
    desc: &rable_semantics::TextTypedAppendFixturePlan,
    observe: impl FnMut(
        &[ResourceFixtureAllocation],
    ) -> Result<rable_semantics::TextTypedAppendDecodedObservation, String>,
) -> Result<(u8, usize), String> {
    let facts = compare::compare_all_append(plan, desc, observe)?;
    Ok((
        facts.normal,
        facts.count + facts.short_complete + facts.short_exhausted,
    ))
}
