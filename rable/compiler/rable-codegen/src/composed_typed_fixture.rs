//! Private multi-frame typed emitter for the separate closed build gate.
//! Ordinary local byte lowering stays shared with the one-frame kernel. The sealed composed plan
//! supplies separate call/return phases and exact owner-only ABI metadata.
//! No publication or process authority follows from emission alone.
use super::*;
use rable_logic::{
    ComposedByteExit, ComposedByteInstruction, ComposedMachineAbi, ComposedMachineFrame,
    ComposedMachinePhase, ComposedMachineSite, PreparedComposedTypedMachineLayout,
};
use rable_semantics::{
    ComposedTypedAbi, ComposedTypedCallSite, ComposedTypedFixtureFrame, ComposedTypedFixturePlan,
    ComposedTypedMarkerSite, ComposedTypedObservation, ComposedTypedPhase,
    model_closed_composed_typed_elf,
};

#[cfg(test)]
use rable_semantics::ResourceFixtureAllocation;

#[path = "scoped_loan_fixture.rs"]
mod scoped_loan_fixture;
pub use scoped_loan_fixture::{ScopedLoanArtifactReport, build_scoped_loan_elf};
#[cfg(test)]
#[path = "scoped_pair_fixture.rs"]
mod scoped_pair_fixture;

#[path = "composed_typed_build.rs"]
mod build;
#[cfg(test)]
#[path = "composed_typed_fixture_cases.rs"]
mod cases;
pub(super) use build::build_composed;

#[cfg(test)]
#[path = "composed_mutation_emit.rs"]
mod mutation;

#[derive(Clone, Copy)]
enum Plan<'p, 'g> {
    Ordinary(&'p PreparedComposedTypedMachineLayout<'g>),
    #[cfg(test)]
    Mutation(&'p rable_logic::PreparedComposedMutationMachineLayout<'g>),
}
macro_rules! plan_access {
    ($name:ident, $ty:ty) => {
        fn $name(self) -> $ty {
            match self {
                Self::Ordinary(p) => p.$name(),
                #[cfg(test)]
                Self::Mutation(p) => p.$name(),
            }
        }
    };
}
impl<'p, 'g> Plan<'p, 'g> {
    plan_access!(frames, &'p [ComposedMachineFrame]);
    plan_access!(entry, u16);
    plan_access!(capacity_limit, u64);
    plan_access!(max_growth_responses, usize);
    plan_access!(event_bound, usize);
    plan_access!(max_depth, usize);
    plan_access!(max_activations, usize);
    fn bodies(self) -> &'p [rable_logic::ComposedByteFrame] {
        match self {
            Self::Ordinary(p) => p.graph().frames(),
            #[cfg(test)]
            Self::Mutation(p) => p.graph().frames(),
        }
    }
    fn module(self) -> &'p rable_mir::owned_sequence::SequenceModule {
        match self {
            Self::Ordinary(p) => p.graph().verified_module().module(),
            #[cfg(test)]
            Self::Mutation(p) => p.graph().verified_module().module(),
        }
    }
    fn layout(self, shape: usize) -> Option<&'p NativeSequenceLayout<'p>> {
        match self {
            Self::Ordinary(p) => p.graph().layout(shape),
            #[cfg(test)]
            Self::Mutation(p) => p.graph().layout(shape),
        }
    }
    fn local_plan(self, frame: &'p ComposedMachineFrame) -> FramePlan<'p, 'p> {
        match self {
            Self::Ordinary(p) => FramePlan::Composed {
                graph: p.graph(),
                frame,
            },
            #[cfg(test)]
            Self::Mutation(p) => FramePlan::ComposedMutation {
                graph: p.graph(),
                frame,
            },
        }
    }
}

const FUEL: u64 = 5_000_000;

fn symbol(function: u16, entry: u16) -> String {
    if function == entry {
        "rable_main".into()
    } else {
        format!("rable_resource_fn_{function}")
    }
}
fn parameters(abi: ComposedMachineAbi) -> usize {
    usize::from(matches!(abi, ComposedMachineAbi::TakeReturnOwner { .. }))
}
fn abi(frame: &ComposedMachineFrame) -> Result<ComposedTypedAbi, String> {
    let return_local = || {
        frame
            .unique_return_owner_local()
            .ok_or("composed fixture has multiple returned owner roles".to_owned())
    };
    Ok(match frame.abi() {
        ComposedMachineAbi::EntryU8 => ComposedTypedAbi::EntryU8,
        ComposedMachineAbi::FreshOwner { shape } => ComposedTypedAbi::FreshOwner {
            shape,
            return_local: return_local()?,
        },
        ComposedMachineAbi::TakeReturnOwner { shape, param } => ComposedTypedAbi::TakeReturnOwner {
            shape,
            param,
            return_local: return_local()?,
        },
    })
}
fn phase(p: ComposedMachinePhase) -> ComposedTypedPhase {
    match p {
        ComposedMachinePhase::Enter => ComposedTypedPhase::Enter,
        ComposedMachinePhase::Local => ComposedTypedPhase::Local,
        ComposedMachinePhase::Call => ComposedTypedPhase::Call,
        ComposedMachinePhase::Return => ComposedTypedPhase::Return,
        ComposedMachinePhase::Resume => ComposedTypedPhase::Resume,
    }
}
fn source_site(
    frame: &ComposedMachineFrame,
    block: usize,
    op: Option<usize>,
) -> Result<ComposedMachineSite, String> {
    Ok(ComposedMachineSite {
        function: frame.function(),
        block: narrow(block)?,
        op: op.map(narrow).transpose()?,
    })
}
fn marker(
    lower: &mut Lower<'_, '_, '_>,
    frame: &ComposedMachineFrame,
    at: ComposedMachineSite,
    p: ComposedMachinePhase,
) -> Result<(), String> {
    let m = frame
        .marker(at, p)
        .ok_or("missing sealed composed marker")?;
    if m.site != at || m.phase != p || m.value == 0 {
        return Err("composed marker identity differs".into());
    }
    let word = lower.constant(u64::from(m.value));
    lower.source_loc(Tag::ComposedMarker(ComposedTypedMarkerSite {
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
fn closure(plan: Plan<'_, '_>) -> Result<BTreeSet<usize>, String> {
    let mut pending = vec![usize::from(plan.entry())];
    let mut live = BTreeSet::new();
    while let Some(function) = pending.pop() {
        if !live.insert(function) {
            continue;
        }
        let body = plan.bodies().get(function).ok_or("missing composed body")?;
        let f = plan
            .frames()
            .get(function)
            .ok_or("missing composed frame")?;
        if narrow(function)? != f.function()
            || function >= 64
            || f.emission_order().first() != Some(&body.entry)
            || f.explicit_frame_bytes() > 256 * 8
            || !f.explicit_frame_bytes().is_multiple_of(8)
        {
            return Err("unsupported composed fixture extent or source order".into());
        }
        abi(f)?;
        for &block in f.emission_order() {
            for (op, instruction) in body.blocks[block].instructions.iter().enumerate() {
                if let ComposedByteInstruction::OwnerCall { callee, take, dest } = instruction {
                    let call = f
                        .call(source_site(f, block, Some(op))?)
                        .ok_or("missing sealed composed call")?;
                    if usize::from(call.callee) != *callee
                        || call.take.map(usize::from) != *take
                        || usize::from(call.dest) != *dest
                    {
                        return Err("composed call differs from source graph".into());
                    }
                    pending.push(*callee);
                }
            }
        }
    }
    if live.len() < 2
        || plan.capacity_limit() != CAP
        || plan.max_growth_responses() > 3
        || plan.event_bound() > MAX_EVENTS
    {
        return Err("composed fixture outside sealed bounds".into());
    }
    Ok(live)
}
fn required(plan: Plan<'_, '_>, live: &BTreeSet<usize>) -> Result<BTreeSet<P>, String> {
    let mut set = BTreeSet::new();
    use ByteSequenceInstruction as I;
    for &f in live {
        let body = &plan.bodies()[f];
        let frame = &plan.frames()[f];
        for &block in frame.emission_order() {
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
            #[cfg(test)]
            if matches!(plan, Plan::Mutation(_))
                && let Some(meta) = frame.mutation(source_site(frame, block, None)?)
            {
                for call in &meta.calls {
                    use rable_logic::TypedMutationPrimitive as M;
                    match call.primitive {
                        M::Cap => {
                            set.insert(P::Cap);
                        }
                        M::Len => {
                            set.insert(P::Len);
                        }
                        M::Read => {
                            set.insert(P::Read);
                        }
                        M::Write | M::TruncateTail => {}
                        _ => return Err("unsupported composed mutation import".into()),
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

fn lower_composed<'p, 'g>(
    module: &mut ObjectModule,
    ctx: &mut cranelift_codegen::Context,
    plan: Plan<'p, 'g>,
    frame: &'p ComposedMachineFrame,
    functions: &BTreeMap<usize, FuncId>,
    runtime_ids: &'p [Option<FuncId>; 7],
    #[cfg(test)] extra: [Option<FuncId>; 2],
) -> Result<Vec<Tag>, String> {
    let body = &plan.bodies()[usize::from(frame.function())];
    let runtime = runtime_ids.map(|id| {
        id.map(|id| {
            let reference = module.declare_func_in_func(id, &mut ctx.func);
            ctx.func.dfg.ext_funcs[reference].colocated = true;
            reference
        })
    });
    #[cfg(test)]
    let extras = extra.map(|id| {
        id.map(|id| {
            let reference = module.declare_func_in_func(id, &mut ctx.func);
            ctx.func.dfg.ext_funcs[reference].colocated = true;
            (id, reference)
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
    let blocks = frame
        .emission_order()
        .iter()
        .map(|&id| (id, b.create_block()))
        .collect();
    b.switch_to_block(entry);
    let mut lower = Lower {
        b,
        plan: plan.local_plan(frame),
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
        if matches!(s.role(), TypedMachineRole::Owner { .. }) {
            lower.clear(local)?;
        }
    }
    if let ComposedMachineAbi::TakeReturnOwner { shape, param } = frame.abi() {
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
    } else if !lower.b.block_params(entry).is_empty() {
        return Err("unexpected composed entry arguments".into());
    }
    marker(
        &mut lower,
        frame,
        source_site(frame, body.entry, None)?,
        ComposedMachinePhase::Enter,
    )?;
    lower.b.ins().jump(lower.blocks[&body.entry], &[]);
    for &block in frame.emission_order() {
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
                    marker(&mut lower, frame, at, ComposedMachinePhase::Local)?;
                }
                ComposedByteInstruction::OwnerCall { callee, take, dest } => {
                    let call = frame.call(at).ok_or("missing composed call binding")?;
                    let callee_frame = plan
                        .frames()
                        .get(*callee)
                        .ok_or("missing composed callee frame")?;
                    if call.abi != callee_frame.abi()
                        || usize::from(call.callee) != *callee
                        || call.take.map(usize::from) != *take
                        || usize::from(call.dest) != *dest
                    {
                        return Err("composed call binding differs".into());
                    }
                    let (id, reference) = *helpers
                        .get(callee)
                        .ok_or("missing exact composed helper declaration")?;
                    let shape = match call.abi {
                        ComposedMachineAbi::FreshOwner { shape }
                        | ComposedMachineAbi::TakeReturnOwner { shape, .. } => usize::from(shape),
                        _ => return Err("invalid composed helper ABI".into()),
                    };
                    if lower.owner_shape(*dest, false)? != shape {
                        return Err("composed call destination shape differs".into());
                    }
                    lower.vacant(*dest)?;
                    let token = match (take, call.abi) {
                        (Some(local), ComposedMachineAbi::TakeReturnOwner { .. })
                            if *local != *dest && lower.owner_shape(*local, false)? == shape =>
                        {
                            Some(lower.handle(*local, false)?)
                        }
                        (None, ComposedMachineAbi::FreshOwner { .. }) => None,
                        _ => return Err("composed call Take role differs".into()),
                    };
                    marker(&mut lower, frame, at, ComposedMachinePhase::Call)?;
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
                    marker(&mut lower, frame, at, ComposedMachinePhase::Resume)?;
                }
                ComposedByteInstruction::TextLen { .. }
                | ComposedByteInstruction::TextAt { .. }
                | ComposedByteInstruction::TextAppend { .. }
                | ComposedByteInstruction::IntoBytes { .. }
                | ComposedByteInstruction::TextMove { .. }
                | ComposedByteInstruction::TextDrop { .. } => {
                    return Err("text instruction outside composed native vector profile".into());
                }
                ComposedByteInstruction::ScopedCall { .. } => {
                    return Err("scoped call outside composed native vector profile".into());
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
                if frame.abi() != ComposedMachineAbi::EntryU8 {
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
                    if matches!(s.role(), TypedMachineRole::Owner { .. }) {
                        lower.vacant(i)?;
                    }
                }
                marker(&mut lower, frame, at, ComposedMachinePhase::Return)?;
                lower.b.ins().return_(&[*v]);
            }
            ComposedByteExit::ReturnOwner(local) => {
                if frame.return_owner_local(at) != Some(narrow(*local)?)
                    || frame.unique_return_owner_local() != Some(narrow(*local)?)
                {
                    return Err("composed returned role differs".into());
                }
                let token = lower.handle(*local, false)?;
                for (i, s) in frame.slots().iter().enumerate() {
                    if i != *local && matches!(s.role(), TypedMachineRole::Owner { .. }) {
                        lower.vacant(i)?;
                    }
                }
                marker(&mut lower, frame, at, ComposedMachinePhase::Return)?;
                lower.clear(*local)?;
                lower.b.ins().return_(&[token]);
            }
            #[cfg(test)]
            ComposedByteExit::Mutation(exit) if matches!(plan, Plan::Mutation(_)) => {
                let meta = frame
                    .mutation(at)
                    .ok_or("missing sealed composed mutation exit")?;
                mutation::lower_exit(&mut lower, meta, exit, &extras)?;
            }
            ComposedByteExit::TryFromUtf8 { .. } | ComposedByteExit::Mutation(_) => {
                return Err("text conversion outside composed native vector profile".into());
            }
            ComposedByteExit::ReturnUnit => {
                return Err("unit return outside composed native vector profile".into());
            }
        }
    }
    lower.b.seal_all_blocks();
    lower.b.finalize();
    Ok(lower.tags)
}

struct CapturedFrame {
    frame: ComposedTypedFixtureFrame,
    bytes: Vec<u8>,
    #[cfg(test)]
    mutation: Option<rable_semantics::ComposedMutationFixtureFrame>,
}
fn capture_composed(
    plan: Plan<'_, '_>,
    frame: &ComposedMachineFrame,
    before: &ir::Function,
    code: &CompiledCode,
    tags: &[Tag],
) -> Result<CapturedFrame, String> {
    let slots = plan.local_plan(frame);
    let geometry = capture_geometry(
        frame.explicit_frame_bytes(),
        frame.marker_offset(),
        &slots,
        before,
        code,
        tags,
    )?;
    #[cfg(test)]
    if !geometry.pair_calls.is_empty() {
        return Err("pair call outside composed capture".into());
    }
    #[cfg(test)]
    let mutation = if matches!(plan, Plan::Mutation(_)) {
        let exits = frame
            .mutations()
            .filter(|m| frame.emission_order().contains(&usize::from(m.site.block)))
            .map(|m| crate::typed_mutation_fixture::exit_descriptor(m.exit))
            .collect::<Vec<_>>();
        if exits.is_empty()
            && (!geometry.mutation_calls.is_empty() || !geometry.mutation_markers.is_empty())
        {
            return Err("mutation calls without sealed exit".into());
        }
        (!exits.is_empty()).then_some(rable_semantics::ComposedMutationFixtureFrame {
            function: frame.function(),
            exits,
            calls: geometry.mutation_calls.clone(),
            markers: geometry.mutation_markers.clone(),
        })
    } else {
        if !geometry.mutation_calls.is_empty() || !geometry.mutation_markers.is_empty() {
            return Err("mutation call outside composed mutation capture".into());
        }
        None
    };
    let captured = capture_from_geometry(frame.function(), abi(frame)?, geometry);
    #[cfg(test)]
    let mut captured = captured;
    #[cfg(test)]
    {
        captured.mutation = mutation;
    }
    Ok(captured)
}
#[allow(clippy::too_many_arguments)]
fn capture_frame(
    function: u16,
    extent: u32,
    marker_offset: u32,
    physical_abi: ComposedTypedAbi,
    slots: &FramePlan<'_, '_>,
    before: &ir::Function,
    code: &CompiledCode,
    tags: &[Tag],
) -> Result<CapturedFrame, String> {
    let geometry = capture_geometry(extent, marker_offset, slots, before, code, tags)?;
    #[cfg(test)]
    if !geometry.pair_calls.is_empty()
        || !geometry.mutation_calls.is_empty()
        || !geometry.mutation_markers.is_empty()
    {
        return Err("pair or mutation call outside single-token capture".into());
    }
    Ok(capture_from_geometry(function, physical_abi, geometry))
}
fn capture_from_geometry(
    function: u16,
    physical_abi: ComposedTypedAbi,
    geometry: CapturedGeometry,
) -> CapturedFrame {
    CapturedFrame {
        frame: ComposedTypedFixtureFrame {
            function,
            frame_size: geometry.frame_size,
            slot_offset: geometry.slot_offset,
            slot_words: geometry.slot_words,
            owners: geometry.owners,
            copies: geometry.copies,
            marker_slot: geometry.marker_slot,
            markers: geometry.markers,
            primitives: geometry.primitives,
            calls: geometry.calls,
            abi: physical_abi,
        },
        bytes: geometry.bytes,
        #[cfg(test)]
        mutation: None,
    }
}
struct CapturedGeometry {
    frame_size: u32,
    slot_offset: u32,
    slot_words: u16,
    owners: Vec<TypedSampleOwner>,
    copies: Vec<TypedSampleCopy>,
    marker_slot: u16,
    markers: Vec<ComposedTypedMarkerSite>,
    primitives: Vec<TypedSampleCallSite>,
    calls: Vec<ComposedTypedCallSite>,
    #[cfg(test)]
    pair_calls: Vec<rable_semantics::PairMachineCallSite>,
    #[cfg(test)]
    mutation_calls: Vec<rable_semantics::TypedMutationCallSite>,
    #[cfg(test)]
    mutation_markers: Vec<rable_semantics::TypedMutationMarkerSite>,
    bytes: Vec<u8>,
}
fn capture_geometry(
    extent: u32,
    marker_offset: u32,
    slots: &FramePlan<'_, '_>,
    before: &ir::Function,
    code: &CompiledCode,
    tags: &[Tag],
) -> Result<CapturedGeometry, String> {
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
        return Err("unsupported compiled composed frame".into());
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
    for local in 0..slots.slot_count() {
        let (role, offset, width) = slots.slot_info(local)?;
        let cell = narrow((offset / 8) as usize)?;
        match role {
            TypedMachineRole::Owner { shape, .. } => owners.push(TypedSampleOwner {
                local: narrow(local)?,
                slot: cell,
                shape: narrow(shape)?,
                stride: narrow(
                    slots
                        .layout(shape)
                        .ok_or("missing composed owner shape")?
                        .stride() as usize,
                )?,
            }),
            TypedMachineRole::Copy { shape, .. } => copies.push(TypedSampleCopy {
                local: narrow(local)?,
                slot: cell,
                shape: narrow(shape)?,
                width: narrow(width as usize)?,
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
                    Some(Tag::Call { id, .. } | Tag::Helper { id, .. }) => id,
                    #[cfg(test)]
                    Some(Tag::PairHelper { id, .. }) => id,
                    #[cfg(test)]
                    Some(Tag::MutationCall { id, .. }) => id,
                    _ => return Err("composed call lacks exact source tag".into()),
                };
                if target_id(before, &before.dfg.ext_funcs[func_ref].name)? != id.as_u32()
                    || !found.insert(index.ok_or("missing composed call index")?)
                {
                    return Err("composed actual call identity differs".into());
                }
            } else if let Some(tag) = tag {
                let marker = matches!(tag, Tag::ComposedMarker(_));
                #[cfg(test)]
                let marker = marker || matches!(tag, Tag::MutationMarker(_));
                if !marker {
                    return Err("unexpected composed source tag on instruction".into());
                }
                let ir::InstructionData::StackStore {
                    opcode: ir::Opcode::StackStore,
                    stack_slot,
                    offset,
                    arg,
                } = before.dfg.insts[inst]
                else {
                    return Err("composed marker not exact stack store".into());
                };
                if stack_slot != slot
                    || offset != ir::immediates::Offset32::new(marker_offset as i32)
                    || before.dfg.value_type(arg) != I64
                    || !found.insert(index.ok_or("missing composed marker index")?)
                {
                    return Err("composed marker slot identity differs".into());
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
    #[cfg(test)]
    let mut pair_calls = Vec::new();
    #[cfg(test)]
    let mut mutation_calls = Vec::new();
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
            return Err("ambiguous composed call range".into());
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
            #[cfg(test)]
            Some(Tag::PairHelper { id, site }) => {
                let mut site = *site;
                site.offset = start;
                pair_calls.push(site);
                id
            }
            #[cfg(test)]
            Some(Tag::MutationCall { id, site }) => {
                let mut site = *site;
                site.offset = start;
                mutation_calls.push(site);
                id
            }
            _ => return Err("composed relocation wrong source tag".into()),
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
    #[cfg(test)]
    let mut mutation_markers = Vec::new();
    for (index, tag) in tags.iter().enumerate() {
        let marker = matches!(tag, Tag::ComposedMarker(_));
        #[cfg(test)]
        let marker = marker || matches!(tag, Tag::MutationMarker(_));
        if !marker {
            continue;
        }
        let mut ranges = locs
            .iter()
            .filter(|l| l.loc.bits() == (index + 1) as u32 && l.start < l.end);
        let l = ranges
            .next()
            .ok_or("composed marker lacks actual compiled range")?;
        if ranges.next().is_some() || l.end as usize > bytes.len() || !finalized.insert(index) {
            return Err("ambiguous composed marker range".into());
        }
        match tag {
            Tag::ComposedMarker(m) => {
                let mut m = *m;
                m.start = l.start;
                m.end = l.end;
                markers.push(m);
            }
            #[cfg(test)]
            Tag::MutationMarker(m) => {
                let mut m = *m;
                m.start = l.start;
                m.end = l.end;
                mutation_markers.push(m);
            }
            _ => return Err("composed marker tag differs".into()),
        }
    }
    if finalized.len() != tags.len() {
        return Err("composed compiled tag coverage differs".into());
    }
    markers.sort_unstable_by_key(|m| m.start);
    let mut ranges = primitives
        .iter()
        .map(|s| (s.offset, s.offset + 5))
        .chain(calls.iter().map(|s| (s.offset, s.offset + 5)))
        .chain(markers.iter().map(|m| (m.start, m.end)))
        .collect::<Vec<_>>();
    #[cfg(test)]
    {
        ranges.extend(pair_calls.iter().map(|p| (p.offset, p.offset + 5)));
        ranges.extend(mutation_calls.iter().map(|s| (s.offset, s.offset + 5)));
        ranges.extend(mutation_markers.iter().map(|s| (s.start, s.end)));
    }
    ranges.sort_unstable();
    if ranges.windows(2).any(|p| p[0].1 > p[1].0) {
        return Err("composed call/marker ranges overlap".into());
    }
    Ok(CapturedGeometry {
        frame_size: code.frame_size,
        slot_offset,
        slot_words: narrow(extent as usize / 8)?,
        owners,
        copies,
        marker_slot: narrow(marker_offset as usize / 8)?,
        markers,
        primitives,
        calls,
        #[cfg(test)]
        pair_calls,
        bytes: bytes.to_vec(),
        #[cfg(test)]
        mutation_calls,
        #[cfg(test)]
        mutation_markers,
    })
}
impl CapturedFrame {
    fn bind(&self, image: &[u8], entry: u16, linked: bool) -> Result<(), String> {
        let offsets = self
            .frame
            .primitives
            .iter()
            .map(|p| p.offset)
            .chain(self.frame.calls.iter().map(|c| c.offset));
        #[cfg(test)]
        let offsets = offsets.chain(
            self.mutation
                .iter()
                .flat_map(|f| f.calls.iter().map(|c| c.offset)),
        );
        bind_frame_bytes(
            image,
            entry,
            linked,
            self.frame.function,
            &self.bytes,
            offsets,
        )
    }
}
fn bind_frame_bytes(
    image: &[u8],
    entry: u16,
    linked: bool,
    function: u16,
    bytes: &[u8],
    offsets: impl Iterator<Item = u32>,
) -> Result<(), String> {
    let file = ElfFile64::<cranelift_object::object::Endianness>::parse(image)
        .map_err(|e| e.to_string())?;
    let name = symbol(function, entry);
    let mut matches = file.symbols().filter(|s| s.name() == Ok(name.as_str()));
    let f = matches
        .next()
        .ok_or("missing exact composed frame symbol")?;
    if matches.next().is_some()
        || !f.is_definition()
        || f.is_global() != (function == entry)
        || f.kind() != SymbolKind::Text
    {
        return Err("composed frame symbol differs".into());
    }
    let section = file
        .section_by_index(f.section_index().ok_or("missing composed frame section")?)
        .map_err(|e| e.to_string())?;
    let actual = section
        .data_range(f.address(), f.size())
        .map_err(|e| e.to_string())?
        .ok_or("composed frame outside section")?;
    if actual.len() != bytes.len() {
        return Err("composed frame compiled extent differs".into());
    }
    let mut expected = bytes.to_vec();
    // Only exact captured PC-relative immediates may be relocated; the
    // observer checks the actual linked call destinations independently.
    if linked {
        for offset in offsets {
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
        return Err("composed frame differs from original compiled bytes".into());
    }
    Ok(())
}
fn object(
    plan: &PreparedComposedTypedMachineLayout<'_>,
) -> Result<(Vec<u8>, Vec<CapturedFrame>), String> {
    object_inner(Plan::Ordinary(plan))
}
fn object_inner(plan: Plan<'_, '_>) -> Result<(Vec<u8>, Vec<CapturedFrame>), String> {
    let live = closure(plan)?;
    let imports = required(plan, &live)?;
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "rable-private-composed-typed", default_libcall_names())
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
    #[cfg(test)]
    let mut extra = [None; 2];
    #[cfg(test)]
    let mut extra_imports = BTreeSet::new();
    #[cfg(test)]
    if matches!(plan, Plan::Mutation(_)) {
        use rable_logic::TypedMutationPrimitive as M;
        for &function in &live {
            for meta in plan.frames()[function].mutations().filter(|m| {
                plan.frames()[function]
                    .emission_order()
                    .contains(&usize::from(m.site.block))
            }) {
                for call in &meta.calls {
                    let i = match call.primitive {
                        M::Write => 0,
                        M::TruncateTail => 1,
                        _ => continue,
                    };
                    if extra[i].is_none() {
                        let name = mutation::EXTRAS[i];
                        let mut sig = ir::Signature::new(isa::CallConv::SystemV);
                        sig.params = vec![ir::AbiParam::new(I64); 3];
                        sig.returns.push(ir::AbiParam::new(I64));
                        extra[i] = Some(
                            module
                                .declare_function(name, Linkage::Import, &sig)
                                .map_err(|e| e.to_string())?,
                        );
                        extra_imports.insert(name);
                    }
                }
            }
        }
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
        let tags = lower_composed(
            &mut module,
            &mut ctx,
            plan,
            frame,
            &functions,
            &runtime_ids,
            #[cfg(test)]
            extra,
        )?;
        let before = ctx.func.clone();
        ctx.verify(module.isa()).map_err(|e| e.to_string())?;
        module
            .define_function(id, &mut ctx)
            .map_err(|e| e.to_string())?;
        captured.push(capture_composed(
            plan,
            frame,
            &before,
            ctx.compiled_code()
                .ok_or("composed compiled frame absent")?,
            &tags,
        )?);
    }
    let bytes = module.finish().emit().map_err(|e| e.to_string())?;
    let required = PRIMITIVES
        .into_iter()
        .filter(|(p, _)| imports.contains(p))
        .map(|(_, i)| buffer_link::FUNCTIONS[i].0);
    #[cfg(test)]
    let required = required.chain(extra_imports);
    buffer_link::validate_object(&bytes, &required.collect(), &["rable_main"].into())?;
    for c in &captured {
        c.bind(&bytes, plan.entry(), false)?;
    }
    Ok((bytes, captured))
}

// The descriptor is generated from the original compiler capture. It has no
// publication or process authority and is reused for a separately linked
// exact fixed native regression only after independent model validation.
fn descriptor_from_capture(
    plan: &PreparedComposedTypedMachineLayout<'_>,
    captured: Vec<CapturedFrame>,
) -> Result<ComposedTypedFixturePlan, String> {
    descriptor_inner(Plan::Ordinary(plan), captured)
}
fn descriptor_inner(
    plan: Plan<'_, '_>,
    captured: Vec<CapturedFrame>,
) -> Result<ComposedTypedFixturePlan, String> {
    let mut shapes = Vec::new();
    for shape in 0..plan.module().shapes.len() {
        let l = plan.layout(shape).ok_or("missing composed shape")?;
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
    Ok(ComposedTypedFixturePlan {
        entry: plan.entry(),
        frames: captured.into_iter().map(|c| c.frame).collect(),
        shapes,
        max_growth_responses: narrow(plan.max_growth_responses())?,
        event_bound: plan.event_bound(),
        max_depth: plan.max_depth(),
        max_activations: plan.max_activations(),
    })
}

// Model-only retained mode 0400. There is intentionally no conversion to
// the existing executable-authority types, no path getter or process API.
#[cfg(test)]
struct PreparedFixture<'p, 'g> {
    plan: &'p PreparedComposedTypedMachineLayout<'g>,
    descriptor: ComposedTypedFixturePlan,
    bytes: Vec<u8>,
    directory: tempfile::TempDir,
    path: std::path::PathBuf,
}
#[cfg(test)]
fn prepare_fixture<'p, 'g>(
    plan: &'p PreparedComposedTypedMachineLayout<'g>,
) -> Result<PreparedFixture<'p, 'g>, String> {
    use std::os::unix::fs::PermissionsExt;
    let (object, captured) = object(plan)?;
    let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
    let path = directory.path().join("model-only-composed-typed");
    let runtime = buffer_link::compile_buffer_runtime(false, false)?;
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
    fn frame_plan(&self) -> &ComposedTypedFixturePlan {
        &self.descriptor
    }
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
            return Err("composed model-only mode changed".into());
        }
        Ok(())
    }
    fn observe(
        &self,
        schedule: &[ResourceFixtureAllocation],
    ) -> Result<ComposedTypedObservation, String> {
        if self.plan.capacity_limit() != CAP || schedule.len() > self.plan.max_growth_responses() {
            return Err("composed model observation outside sealed bound".into());
        }
        self.check_bytes()?;
        let observed =
            model_closed_composed_typed_elf(&self.bytes, FUEL, &self.descriptor, schedule);
        self.check_bytes()?;
        observed
    }
}
