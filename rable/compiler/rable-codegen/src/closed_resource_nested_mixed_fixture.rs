//! Private multi-frame canonical mixed resource emitter for the exact
//! nested owner-transfer source. One ordinary object and three real
//! resource frames are produced from the sealed source; nothing here
//! publishes an executable or authorizes a host process.
use super::*;
use crate::canonical_mixed_native::{BoundCanonicalCompanions, NESTED_SOURCE, nested_wrapper};
use rable_logic::canonical_resource::{CanonicalAllocationHistory, VerifiedCanonicalResource};
use rable_mir::resource_execution::{
    CanonicalExecutionPlan, CanonicalFramePlan, CanonicalInstruction, lower_canonical,
};
use rable_semantics::{
    CanonicalNestedPureSite, CanonicalNestedReserveSite, CanonicalNestedResourcePlan,
    CanonicalNestedResourceReturnSite, CanonicalNestedResourceRun, MixedPureCallSite,
    MixedPureFunction, MixedReserveSite, ResourceGraphFrame, ResourceGraphResult,
    ResourceGraphReturnOrigin, ResourceGraphSite, ResourceGraphTarget,
    byte_vec::Value as SourceValue,
    resource_reference::{Completion, Incomplete, ReserveResponse},
};

const STORE_LOCATION_TOP: u32 = u32::MAX - 2;
const FRAME_LIMIT_NESTED: u32 = 4096;

#[derive(Clone, Copy)]
struct MarkedStore {
    block: u16,
    instruction: u16,
    destination: u16,
    location: u32,
}
fn entry_symbol(entry: usize, function: usize) -> String {
    if function == entry {
        "rable_main".into()
    } else {
        format!("rable_resource_fn_{function}")
    }
}

fn check_fixed_nested_proof(
    proof: &VerifiedCanonicalResource<'_, '_>,
    plan: &CanonicalExecutionPlan<'_>,
) -> Result<(), String> {
    if proof.graph().source() != NESTED_SOURCE
        || !std::ptr::eq(proof.graph(), proof.pure().graph())
        || !std::ptr::eq(proof.graph(), plan.source())
        || plan.entry() != 4
        || plan.frames().map(|f| f.function).collect::<Vec<_>>() != [1, 3, 4]
        || proof.histories().len() != 7
        || proof.complete_histories() != 4
        || proof.shorter_histories() != 3
    {
        return Err("nested emitter requires the exact fixed canonical owner-transfer source and seven proof histories".into());
    }
    use ReserveResponse::{Available as A, Denied as D};
    for (responses, expected, ordinary_count) in [
        (
            vec![],
            Completion::Incomplete(Incomplete::MissingReserveResponse),
            0,
        ),
        (vec![D], Completion::Returned(SourceValue::U64(0)), 0),
        (
            vec![A],
            Completion::Incomplete(Incomplete::MissingReserveResponse),
            0,
        ),
        (vec![A, D], Completion::Returned(SourceValue::U64(0)), 0),
        (
            vec![A, A],
            Completion::Incomplete(Incomplete::MissingReserveResponse),
            1,
        ),
        (vec![A, A, D], Completion::Returned(SourceValue::U64(73)), 3),
        (vec![A, A, A], Completion::Returned(SourceValue::U64(73)), 3),
    ] {
        let mut found = proof
            .histories()
            .iter()
            .filter(|h| h.responses() == responses);
        let observation = found
            .next()
            .ok_or("nested fixed proof response history absent")?
            .observation();
        if found.next().is_some()
            || observation.resource.report.completion != expected
            || observation.resource.report.reserves_consumed != responses.len()
            || observation.ordinary_calls.len() != ordinary_count
        {
            return Err("nested fixed proof completion or ordinary call count differs".into());
        }
        if ordinary_count > 0 {
            let first = &observation.ordinary_calls[0];
            if (first.site.caller, first.site.callee) != (1, 0)
                || first.activation != 1
                || first.arguments != [SourceValue::U64(1)]
                || first.result != SourceValue::U64(73)
                || first.live.len() != 2
                || first.live[0].bytes != [42]
                || first.live[1].bytes != [11]
                || first.live[0].id == first.live[1].id
            {
                return Err(
                    "nested fixed proof actual owner/peer/ordinary source observation differs"
                        .into(),
                );
            }
        }
        match expected {
            Completion::Returned(_) => {
                if !observation.resource.report.live.is_empty()
                    || observation.missing_reserve.is_some()
                {
                    return Err(
                        "nested fixed completed proof leaves live owner or missing response".into(),
                    );
                }
            }
            Completion::Incomplete(Incomplete::MissingReserveResponse) => {
                let boundary = observation
                    .missing_reserve
                    .as_ref()
                    .ok_or("nested missing reserve absent from proof")?;
                let frame = plan
                    .frame(boundary.function)
                    .ok_or("nested incomplete boundary frame absent")?;
                let Some(CanonicalInstruction::Resource(ex::Instruction::ReserveTo {
                    owner: ex::WriteAccess::Owned(owner),
                    capacity,
                    success,
                })) = frame
                    .blocks
                    .get(boundary.block)
                    .and_then(|b| b.instructions.get(boundary.instruction))
                else {
                    return Err(
                        "nested incomplete boundary does not select exact planned reserve".into(),
                    );
                };
                let expected_target = if responses.len() == 2 { 2 } else { 1 };
                if owner.index() != boundary.owner
                    || success.index() != boundary.success
                    || boundary.target != expected_target
                    || boundary.target <= boundary.before.capacity
                    || (responses.len() == 2 && !matches!(capacity, ex::ScalarOperand::Slot(_)))
                    || (responses.len() < 2 && *capacity != ex::ScalarOperand::U64(1))
                {
                    return Err(
                        "nested exact missing reserve owner, success or target differs".into(),
                    );
                }
            }
            _ => return Err("unexpected nested fixed proof completion".into()),
        }
    }
    Ok(())
}

fn frame_roles(frame: &CanonicalFramePlan) -> RoleFrame<'_> {
    RoleFrame {
        slots: &frame.slots,
        params: &frame.params,
        return_identity: frame.return_identity,
    }
}
fn validate_frames(plan: &CanonicalExecutionPlan<'_>) -> Result<BTreeSet<usize>, String> {
    let mut needed = BTreeSet::new();
    let mut pure_sites = Vec::new();
    let mut resource_sites = Vec::new();
    for frame in plan.frames() {
        let order = mixed::order(frame)?;
        if frame.slots.is_empty() || frame.slots.len() > 256 || frame.params.len() > 2 {
            return Err("nested resource frame exceeds bound".into());
        }
        for (block, body) in frame.blocks.iter().enumerate() {
            let live = order.contains(&block);
            for instruction in &body.instructions {
                let mut add = |primitive: Primitive| {
                    if live {
                        needed.insert(primitive.index());
                    }
                };
                match instruction {
                    CanonicalInstruction::PureCall(call) => {
                        if !live {
                            return Err("nested ordinary site outside actual CFG".into());
                        }
                        pure_sites.push((frame.function, call.site.callee));
                    }
                    CanonicalInstruction::Resource(op) => match op {
                        ex::Instruction::Create { .. } => add(Primitive::New),
                        ex::Instruction::ReserveTo { capacity, .. } => {
                            add(Primitive::Cap);
                            if *capacity != ex::ScalarOperand::U64(0) {
                                add(Primitive::Grow);
                            }
                        }
                        ex::Instruction::Push { .. } => add(Primitive::Push),
                        ex::Instruction::Len { .. } => add(Primitive::Len),
                        ex::Instruction::At { .. } => add(Primitive::Read),
                        ex::Instruction::Retire { .. } => add(Primitive::Release),
                        ex::Instruction::Copy { .. }
                        | ex::Instruction::Binary { .. }
                        | ex::Instruction::Not { .. }
                        | ex::Instruction::Transfer { .. } => (),
                        ex::Instruction::Call(call) => {
                            if !live || plan.frame(call.callee).is_none() {
                                return Err(
                                    "nested resource call outside exact resource frame catalog"
                                        .into(),
                                );
                            }
                            resource_sites.push((frame.function, call.callee));
                        }
                    },
                }
            }
        }
    }
    if pure_sites != [(1, 0), (1, 2), (4, 0)]
        || resource_sites != [(4, 1), (4, 3)]
        || needed
            != [
                Primitive::New,
                Primitive::Cap,
                Primitive::Grow,
                Primitive::Push,
                Primitive::Len,
                Primitive::Release,
            ]
            .into_iter()
            .map(Primitive::index)
            .collect()
    {
        return Err("nested fixed native resource/call catalog differs".into());
    }
    Ok(needed)
}
fn marker(
    markers: &mut Vec<MarkedStore>,
    block: u16,
    instruction: u16,
    destination: usize,
) -> Result<ir::SourceLoc, String> {
    let ordinal = u32::try_from(markers.len()).map_err(|_| "nested store marker overflow")?;
    if ordinal > 16 {
        return Err("nested store marker bound".into());
    }
    let location = STORE_LOCATION_TOP
        .checked_sub(ordinal)
        .ok_or("nested source location overflow")?;
    markers.push(MarkedStore {
        block,
        instruction,
        destination: mixed::narrow(destination)?,
        location,
    });
    Ok(ir::SourceLoc::new(location))
}
struct NestedDeclarations<'a> {
    roles: &'a [Option<RoleFrame<'a>>],
    functions: &'a [Option<(u16, FuncId)>],
    runtime_ids: &'a [Option<FuncId>; 7],
}
fn lower_nested_frame(
    module: &mut ObjectModule,
    ctx: &mut cranelift_codegen::Context,
    frame: &CanonicalFramePlan,
    order: &[usize],
    declarations: NestedDeclarations<'_>,
    companion: &BoundCanonicalCompanions<'_, '_>,
) -> Result<(Vec<SiteTag<u16>>, Vec<MarkedStore>), String> {
    let NestedDeclarations {
        roles,
        functions,
        runtime_ids,
    } = declarations;
    let locals = functions
        .iter()
        .map(|f| f.map(|(_, id)| module.declare_func_in_func(id, &mut ctx.func)))
        .collect::<Vec<_>>();
    let runtime = runtime_ids.map(|id| {
        id.map(|id| {
            let rf = module.declare_func_in_func(id, &mut ctx.func);
            ctx.func.dfg.ext_funcs[rf].colocated = true;
            rf
        })
    });
    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
    let slot = b.create_sized_stack_slot(ir::StackSlotData::new(
        ir::StackSlotKind::ExplicitSlot,
        (frame.slots.len() * 8) as u32,
        3,
    ));
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    let blocks = order
        .iter()
        .map(|&id| (id, b.create_block()))
        .collect::<BTreeMap<_, _>>();
    b.switch_to_block(entry);
    let args = b.block_params(entry).to_vec();
    let mut lower = Lower {
        b,
        frame: frame_roles(frame),
        frames: roles,
        functions,
        locals: &locals,
        runtime_ids,
        runtime: &runtime,
        slot,
        blocks,
        incoming: BTreeMap::new(),
        tags: Vec::new(),
        block: 0,
        instruction: 0,
    };
    let mut markers = Vec::new();
    lower.initialize(frame.entry, args)?;
    for &id in order {
        lower.block = mixed::narrow(id)?;
        lower.b.switch_to_block(lower.blocks[&id]);
        let block = &frame.blocks[id];
        for (i, op) in block.instructions.iter().enumerate() {
            lower.instruction = mixed::narrow(i)?;
            match op {
                CanonicalInstruction::Resource(ex::Instruction::Call(call)) => {
                    let dest = match call.result {
                        ex::CallResult::Scalar(dest) => Some(dest.index()),
                        ex::CallResult::Owner { dest, .. } => Some(dest.index()),
                        ex::CallResult::Unit => None,
                    };
                    let location = dest
                        .map(|dest| marker(&mut markers, lower.block, lower.instruction, dest))
                        .transpose()?;
                    lower.user_call_marked(call, location)?;
                }
                CanonicalInstruction::Resource(op) => lower.op(op)?,
                CanonicalInstruction::PureCall(call) => {
                    let actual = call
                        .args
                        .iter()
                        .map(|&operand| lower.scalar_value(operand))
                        .collect::<Result<Vec<_>, _>>()?;
                    let arguments = call
                        .args
                        .iter()
                        .copied()
                        .map(mixed::scalar_argument)
                        .collect::<Result<Vec<_>, _>>()?;
                    let location = u32::try_from(lower.tags.len() + 1)
                        .map_err(|_| "nested ordinary call tag overflow")?;
                    let (id, _, result) = companion.call_for_plan(
                        call,
                        module,
                        &mut lower.b,
                        &actual,
                        ir::SourceLoc::new(location),
                    )?;
                    lower.tags.push(SiteTag {
                        id,
                        target: SiteTarget::Ordinary {
                            callee: mixed::narrow(call.site.callee)?,
                            destination: mixed::narrow(call.dest.index())?,
                        },
                        owner: None,
                        block: lower.block,
                        instruction: lower.instruction,
                        arguments,
                        owner_result: None,
                    });
                    lower.canonical(result, lower.scalar_type(call.dest.index())?);
                    let location = marker(
                        &mut markers,
                        lower.block,
                        lower.instruction,
                        call.dest.index(),
                    )?;
                    lower.store_result(call.dest.index(), result, Some(location))?;
                }
            }
        }
        lower.exit(&block.exit)?;
    }
    lower.b.seal_all_blocks();
    lower.b.finalize();
    Ok((lower.tags, markers))
}

fn owner_return(frame: &CanonicalFramePlan, order: &[usize]) -> Result<Option<u16>, String> {
    if frame.result != rp::ResultMode::Owner {
        return Ok(None);
    }
    let mut owners = BTreeSet::new();
    for &id in order {
        if let ex::Exit::Close(close) = &frame.blocks[id].exit
            && let ex::ReturnValue::Owner { owner, .. } = close.result
        {
            owners.insert(mixed::narrow(owner.index())?);
        }
    }
    if owners.len() != 1 {
        return Err("nested owned return has no unique role".into());
    }
    Ok(owners.first().copied())
}
fn captured_store(
    code: &CompiledCode,
    markers: &[MarkedStore],
    site: &CapturedSite<u16>,
    dest: u16,
    used: &mut BTreeSet<u32>,
) -> Result<u32, String> {
    let found = markers
        .iter()
        .filter(|m| (m.block, m.instruction, m.destination) == (site.block, site.instruction, dest))
        .collect::<Vec<_>>();
    let [marker] = found.as_slice() else {
        return Err("nested result marker absent/ambiguous".into());
    };
    if !used.insert(marker.location) {
        return Err("nested result marker reused".into());
    }
    let ranges = code
        .buffer
        .get_srclocs_sorted()
        .iter()
        .filter(|loc| loc.loc.bits() == marker.location)
        .collect::<Vec<_>>();
    let [range] = ranges.as_slice() else {
        return Err("nested result store extent absent/ambiguous".into());
    };
    if range.start >= range.end || range.end as usize > code.code_buffer().len() {
        return Err("nested result store extent out of bounds".into());
    }
    let store = rable_semantics::capture_canonical_mixed_result_store(
        code.code_buffer(),
        range.start,
        range.end,
    )?;
    if store <= site.offset {
        return Err("nested result store not after actual call".into());
    }
    Ok(store)
}

struct FrameMetadata {
    frame: ResourceGraphFrame,
    pure: Vec<CanonicalNestedPureSite>,
    reserves: Vec<CanonicalNestedReserveSite>,
    returns: Vec<CanonicalNestedResourceReturnSite>,
}
fn describe_frame(
    source: &rable_mir::canonical_program::CanonicalProgram,
    frame: &CanonicalFramePlan,
    captured: &Captured<u16>,
    markers: &[MarkedStore],
    code: &CompiledCode,
) -> Result<FrameMetadata, String> {
    let caller = captured.function;
    let mut pure = Vec::new();
    let mut reserves = Vec::new();
    let mut returns = Vec::new();
    let mut calls = Vec::new();
    let mut used = BTreeSet::new();
    for site in &captured.calls {
        let op = frame
            .blocks
            .get(usize::from(site.block))
            .and_then(|b| b.instructions.get(usize::from(site.instruction)))
            .ok_or("nested captured source site absent")?;
        let target = match site.target {
            SiteTarget::Primitive(primitive) => {
                if primitive == ResourceFixturePrimitive::Grow {
                    let CanonicalInstruction::Resource(ex::Instruction::ReserveTo {
                        owner: ex::WriteAccess::Owned(owner),
                        success,
                        ..
                    }) = op
                    else {
                        return Err("nested grow has no actual source reserve".into());
                    };
                    if site.owner != Some(mixed::narrow(owner.index())?) {
                        return Err("nested growth owner mismatch".into());
                    }
                    reserves.push(CanonicalNestedReserveSite {
                        caller,
                        site: MixedReserveSite {
                            offset: site.offset,
                            block: site.block,
                            instruction: site.instruction,
                            owner: mixed::narrow(owner.index())?,
                            success: mixed::narrow(success.index())?,
                        },
                    });
                }
                ResourceGraphTarget::Primitive(primitive)
            }
            SiteTarget::Function(callee) => {
                let CanonicalInstruction::Resource(ex::Instruction::Call(call)) = op else {
                    return Err("nested resource call has no actual source site".into());
                };
                if usize::from(callee) != call.callee {
                    return Err("nested resource callee mismatch".into());
                }
                let dest = match call.result {
                    ex::CallResult::Scalar(dest) => Some(mixed::narrow(dest.index())?),
                    ex::CallResult::Owner { dest, .. } => Some(mixed::narrow(dest.index())?),
                    ex::CallResult::Unit => None,
                };
                if let Some(dest) = dest {
                    returns.push(CanonicalNestedResourceReturnSite {
                        caller,
                        offset: site.offset,
                        dest,
                        result_store: captured_store(code, markers, site, dest, &mut used)?,
                    });
                }
                ResourceGraphTarget::Function(callee)
            }
            SiteTarget::Ordinary {
                callee,
                destination,
            } => {
                let CanonicalInstruction::PureCall(call) = op else {
                    return Err("nested ordinary call has no actual source site".into());
                };
                if site.owner.is_some()
                    || site.owner_result.is_some()
                    || usize::from(callee) != call.site.callee
                    || usize::from(destination) != call.dest.index()
                    || site.arguments
                        != call
                            .args
                            .iter()
                            .copied()
                            .map(mixed::scalar_argument)
                            .collect::<Result<Vec<_>, _>>()?
                {
                    return Err("nested ordinary source/capture call mismatch".into());
                }
                let entry_mir = mixed::narrow(
                    source
                        .pure_function_index(call.site.callee)
                        .ok_or("nested ordinary root absent")?,
                )?;
                pure.push(CanonicalNestedPureSite {
                    caller,
                    entry_mir,
                    site: MixedPureCallSite {
                        offset: site.offset,
                        callee_global: callee,
                        block: site.block,
                        instruction: site.instruction,
                        arguments: site.arguments.clone(),
                        dest: destination,
                        params: call
                            .params
                            .iter()
                            .copied()
                            .map(mixed::scalar_role)
                            .collect(),
                        result: mixed::scalar_role(call.result),
                        result_store: captured_store(code, markers, site, destination, &mut used)?,
                    },
                });
                continue;
            }
        };
        calls.push(ResourceGraphSite {
            offset: site.offset,
            target,
            owner: site.owner,
            block: site.block,
            instruction: site.instruction,
            arguments: site.arguments.clone(),
            owner_result: site.owner_result,
        });
    }
    if used.len() != markers.len() {
        return Err("nested unused result marker".into());
    }
    let result = match frame.result {
        rp::ResultMode::Unit => ResourceGraphResult::Unit,
        rp::ResultMode::Scalar(ty) => ResourceGraphResult::Scalar(mixed::scalar_role(ty)),
        rp::ResultMode::Owner => ResourceGraphResult::Owner,
    };
    let return_origin = match frame.return_identity {
        None => None,
        Some(ex::ReturnIdentity::Fresh) => Some(ResourceGraphReturnOrigin::Fresh),
        Some(ex::ReturnIdentity::TransferParam(slot)) => Some(
            ResourceGraphReturnOrigin::TransferParam(mixed::narrow(slot.index())?),
        ),
    };
    Ok(FrameMetadata {
        frame: ResourceGraphFrame {
            function: caller,
            frame_size: captured.frame_size,
            slot_offset: captured.slot_offset,
            slot_words: captured.slot_words,
            roles: captured.roles.clone(),
            parameter_slots: captured.parameter_slots.clone(),
            result,
            return_owner: captured.return_owner,
            return_origin,
            calls,
        },
        pure,
        reserves,
        returns,
    })
}
fn ordinary_catalog(
    source: &rable_mir::canonical_program::CanonicalProgram,
) -> Result<Vec<MixedPureFunction>, String> {
    use rable_mir::canonical_program::BodyKind;
    let mut helpers = Vec::new();
    for f in source.functions() {
        let BodyKind::Pure { mir_index } = f.body() else {
            continue;
        };
        let function = &source.pure_program().functions[mir_index];
        let graph = crate::graph_for_entry(source.pure_program(), function, true)?;
        helpers.push(MixedPureFunction {
            global: mixed::narrow(f.id())?,
            mir_index: mixed::narrow(mir_index)?,
            params: function
                .params
                .iter()
                .map(|&id| mixed::ordinary_role(&function.locals[id].ty))
                .collect::<Result<Vec<_>, _>>()?,
            result: mixed::ordinary_role(&function.ret)?,
            calls: graph.edges[mir_index]
                .iter()
                .copied()
                .map(mixed::narrow)
                .collect::<Result<Vec<_>, _>>()?,
        });
    }
    helpers.sort_by_key(|h| h.mir_index);
    if helpers.iter().map(|h| h.global).collect::<Vec<_>>() != [0, 2]
        || helpers.iter().any(|h| !h.calls.is_empty())
    {
        return Err("nested fixed ordinary closure differs".into());
    }
    Ok(helpers)
}
struct NestedObject {
    object: Vec<u8>,
    captures: Vec<Captured<u16>>,
    plan: CanonicalNestedResourcePlan,
}
fn nested_object(
    proof: &VerifiedCanonicalResource<'_, '_>,
    plan: &CanonicalExecutionPlan<'_>,
    companion: &BoundCanonicalCompanions<'_, '_>,
) -> Result<NestedObject, String> {
    check_fixed_nested_proof(proof, plan)?;
    let needed = validate_frames(plan)?;
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|why| why.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|why| why.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(
            isa,
            "rable-private-canonical-nested-resource",
            default_libcall_names(),
        )
        .map_err(|why| why.to_string())?,
    );
    let n = proof.graph().functions().len();
    let mut functions = vec![None; n];
    let mut roles = vec![None; n];
    let mut signatures = vec![None; n];
    for frame in plan.frames() {
        let symbol = entry_symbol(plan.entry(), frame.function);
        let mut signature = ir::Signature::new(isa::CallConv::SystemV);
        signature.params = vec![ir::AbiParam::new(I64); frame.params.len()];
        signature.returns.push(ir::AbiParam::new(I64));
        let linkage = if frame.function == plan.entry() {
            Linkage::Export
        } else {
            Linkage::Local
        };
        let id = module
            .declare_function(&symbol, linkage, &signature)
            .map_err(|why| why.to_string())?;
        functions[frame.function] = Some((mixed::narrow(frame.function)?, id));
        roles[frame.function] = Some(frame_roles(frame));
        signatures[frame.function] = Some(signature);
    }
    let mut runtime_ids = [None; 7];
    for &index in &needed {
        let (name, nargs) = PRIMITIVES[index].runtime();
        let mut sig = ir::Signature::new(isa::CallConv::SystemV);
        sig.params = vec![ir::AbiParam::new(I64); nargs];
        sig.returns.push(ir::AbiParam::new(I64));
        runtime_ids[index] = Some(
            module
                .declare_function(name, Linkage::Import, &sig)
                .map_err(|why| why.to_string())?,
        );
    }
    let mut captures = Vec::new();
    let mut frames = Vec::new();
    let mut pure = Vec::new();
    let mut reserves = Vec::new();
    let mut returns = Vec::new();
    for frame in plan.frames() {
        let order = mixed::order(frame)?;
        let symbol = entry_symbol(plan.entry(), frame.function);
        let (function, id) =
            functions[frame.function].ok_or("nested frame function declaration absent")?;
        let signature = signatures[frame.function]
            .take()
            .ok_or("nested frame signature absent")?;
        let mut ctx = module.make_context();
        ctx.func =
            ir::Function::with_name_signature(ir::UserFuncName::user(0, id.as_u32()), signature);
        let (tags, markers) = lower_nested_frame(
            &mut module,
            &mut ctx,
            frame,
            &order,
            NestedDeclarations {
                roles: &roles,
                functions: &functions,
                runtime_ids: &runtime_ids,
            },
            companion,
        )?;
        let before = ctx.func.clone();
        ctx.verify(module.isa()).map_err(|why| why.to_string())?;
        module
            .define_function(id, &mut ctx)
            .map_err(|why| why.to_string())?;
        let code = ctx
            .compiled_code()
            .ok_or("nested actual machine frame absent")?;
        let captured = capture_roles(
            function,
            &symbol,
            frame_roles(frame),
            owner_return(frame, &order)?,
            &before,
            code,
            &tags,
        )?;
        if captured.frame_size > FRAME_LIMIT_NESTED || !captured.frame_size.is_multiple_of(16) {
            return Err("nested machine frame exceeds bounded geometry".into());
        }
        let md = describe_frame(proof.graph(), frame, &captured, &markers, code)?;
        captures.push(captured);
        frames.push(md.frame);
        pure.extend(md.pure);
        reserves.extend(md.reserves);
        returns.extend(md.returns);
    }
    if pure.len() != 3 || reserves.len() != 3 || returns.len() != 2 {
        return Err("nested exact machine site counts differ".into());
    }
    let plan = CanonicalNestedResourcePlan {
        entry: mixed::narrow(plan.entry())?,
        frames,
        pure,
        helpers: ordinary_catalog(proof.graph())?,
        reserves,
        returns,
    };
    let object = module.finish().emit().map_err(|why| why.to_string())?;
    let wrapper_symbols = plan
        .pure
        .iter()
        .map(|s| nested_wrapper(usize::from(s.site.callee_global)))
        .collect::<Result<BTreeSet<_>, _>>()?;
    let mut imports = needed
        .into_iter()
        .map(|i| PRIMITIVES[i].runtime().0)
        .collect::<BTreeSet<_>>();
    imports.extend(wrapper_symbols.iter().map(String::as_str));
    buffer_link::validate_object(&object, &imports, &["rable_main"].into())?;
    for capture in &captures {
        capture.bind(&object, false)?;
    }
    Ok(NestedObject {
        object,
        captures,
        plan,
    })
}
fn bind_nested_companion(
    object: &[u8],
    image: &[u8],
    plan: &CanonicalNestedResourcePlan,
) -> Result<(), String> {
    let mut expected = BTreeMap::new();
    let mut exports = BTreeSet::new();
    for pure in &plan.pure {
        let symbol = nested_wrapper(usize::from(pure.site.callee_global))?;
        let value = vec![format!("rable_fn_{}", pure.entry_mir)];
        if let Some(old) = expected.insert(symbol.clone(), value.clone())
            && old != value
        {
            return Err("nested wrapper repeated for wrong root".into());
        }
        exports.insert(symbol.clone());
        mixed::bind_mixed_direct_call(
            image,
            &entry_symbol(usize::from(plan.entry), usize::from(pure.caller)),
            pure.site.offset,
            &symbol,
        )?;
    }
    for helper in &plan.helpers {
        if expected
            .insert(
                format!("rable_fn_{}", helper.mir_index),
                helper
                    .calls
                    .iter()
                    .map(|i| format!("rable_fn_{i}"))
                    .collect(),
            )
            .is_some()
        {
            return Err("duplicate nested ordinary helper".into());
        }
    }
    mixed::bind_ordinary_functions(object, image, &expected, &exports)
}
struct PreparedNestedMixed<'resource, 'pure, 'source> {
    proof: &'resource VerifiedCanonicalResource<'pure, 'source>,
    bytes: Vec<u8>,
    captures: Vec<Captured<u16>>,
    plan: CanonicalNestedResourcePlan,
    companion_object: Vec<u8>,
    original: graph::RetainedGraphImage,
}
impl PreparedNestedMixed<'_, '_, '_> {
    fn check(&self) -> Result<(), String> {
        self.check_mode(0o400)
    }

    fn check_mode(&self, mode: u32) -> Result<(), String> {
        if self.proof.graph().source() != NESTED_SOURCE
            || usize::from(self.plan.entry) != self.proof.graph().entry_id()
        {
            return Err("nested retained proof source differs".into());
        }
        self.original.check_mode(&self.bytes, mode)?;
        for capture in &self.captures {
            capture.bind(&self.bytes, true)?;
        }
        bind_nested_companion(&self.companion_object, &self.bytes, &self.plan)?;
        self.original.check_mode(&self.bytes, mode)
    }
    fn observe(
        &self,
        history: &CanonicalAllocationHistory,
    ) -> Result<CanonicalNestedResourceRun, String> {
        if !self
            .proof
            .histories()
            .iter()
            .any(|known| std::ptr::eq(known, history))
        {
            return Err("nested decoder history is not retained by exact proof".into());
        }
        self.check()?;
        let choices = history
            .responses()
            .iter()
            .map(|response| match response {
                ReserveResponse::Available => ResourceFixtureAllocation::Available,
                ReserveResponse::Denied => ResourceFixtureAllocation::Denied,
            })
            .collect::<Vec<_>>();
        let actual = rable_semantics::model_closed_canonical_nested_resource_elf_checked(
            &self.bytes,
            FUEL,
            &self.plan,
            &choices,
        );
        self.check()?;
        let actual = actual?;
        graph::compare_canonical_nested_history(self.proof, &self.plan, history, &actual)?;
        Ok(actual)
    }
}
fn prepare_nested<'resource, 'pure, 'source>(
    proof: &'resource VerifiedCanonicalResource<'pure, 'source>,
) -> Result<PreparedNestedMixed<'resource, 'pure, 'source>, String> {
    let roles = lower_canonical(proof.graph())
        .map_err(|why| format!("nested canonical resource plan: {why:?}"))?;
    check_fixed_nested_proof(proof, &roles)?;
    let companion = BoundCanonicalCompanions::prepare(proof.pure(), &roles)?;
    let NestedObject {
        object,
        captures,
        plan,
    } = nested_object(proof, &roles, &companion)?;
    let runtime = buffer_link::compile_buffer_runtime(false, false)?;
    let directory = tempfile::tempdir().map_err(|why| why.to_string())?;
    let output = directory
        .path()
        .join("model-only-canonical-nested-resource");
    link_parts_inner(
        &object,
        Some(&runtime),
        None,
        Some(companion.object()),
        &output,
    )?;
    let (original, bytes) = graph::retain_graph_image(directory, &output)?;
    let prepared = PreparedNestedMixed {
        proof,
        bytes,
        captures,
        plan,
        companion_object: companion.object().to_vec(),
        original,
    };
    prepared.check()?;
    Ok(prepared)
}

#[test]
fn private_canonical_nested_resource_exact_original_metadata_without_launch() {
    let graph = rable_mir::canonical_program::lower_source(NESTED_SOURCE).unwrap();
    let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
    let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    let artifact = prepare_nested(&proof).unwrap();
    artifact.check().unwrap();
    assert_eq!(
        artifact
            .plan
            .frames
            .iter()
            .map(|f| f.function)
            .collect::<Vec<_>>(),
        [1, 3, 4]
    );
    assert_eq!(
        artifact
            .plan
            .pure
            .iter()
            .map(|s| (s.caller, s.site.callee_global))
            .collect::<Vec<_>>(),
        [(1, 0), (1, 2), (4, 0)]
    );
    assert_eq!(artifact.plan.reserves.len(), 3);
    assert_eq!(artifact.plan.returns.len(), 2);
    assert!(
        artifact
            .plan
            .pure
            .iter()
            .all(|s| s.site.result_store > s.site.offset)
    );
    assert!(
        artifact
            .plan
            .returns
            .iter()
            .all(|s| s.result_store > s.offset)
    );
}
#[test]
fn private_canonical_nested_resource_different_source_rejected_without_launch() {
    let source = format!("{NESTED_SOURCE}\n// other source identity\n");
    let graph = rable_mir::canonical_program::lower_source(&source).unwrap();
    let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
    let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    assert!(prepare_nested(&proof).is_err());
}

#[test]
fn private_canonical_nested_resource_all_seven_actual_histories_without_launch() {
    use ReserveResponse::{Available as A, Denied as D};
    let graph = rable_mir::canonical_program::lower_source(NESTED_SOURCE).unwrap();
    let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
    let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    let artifact = prepare_nested(&proof).unwrap();
    let (mut complete, mut shorter) = (0, 0);
    for history in proof.histories() {
        let actual = artifact
            .observe(history)
            .unwrap_or_else(|why| panic!("nested {:?}: {why}", history.responses()));
        match (history.responses(), actual) {
            ([D] | [A, D], CanonicalNestedResourceRun::Complete(actual)) => {
                complete += 1;
                assert_eq!(
                    (actual.resource.elf.exit_arg, actual.resource.elf.exit),
                    (0, 0)
                );
                assert!(actual.pure.is_empty() && actual.returns.is_empty());
            }
            ([A, A, A] | [A, A, D], CanonicalNestedResourceRun::Complete(actual)) => {
                complete += 1;
                assert_eq!(
                    (actual.resource.elf.exit_arg, actual.resource.elf.exit),
                    (73, 73)
                );
                assert_eq!(actual.returns.len(), 2);
                assert_eq!(
                    actual
                        .pure
                        .iter()
                        .map(|p| (
                            p.call.caller,
                            p.call.callee_global,
                            p.call.arguments.clone(),
                            p.call.result
                        ))
                        .collect::<Vec<_>>(),
                    [
                        (1, 0, vec![1], 73),
                        (
                            1,
                            2,
                            vec![u64::from(history.responses()[2] == A)],
                            u64::from(history.responses()[2] == D)
                        ),
                        (4, 0, vec![1], 73)
                    ]
                );
                assert_eq!(actual.pure[0].roles_before, actual.pure[0].roles_after);
                assert_eq!(actual.pure[0].call.before, actual.pure[0].call.after);
                assert_eq!(actual.pure[0].call.before.len(), 2);
            }
            ([] | [A], CanonicalNestedResourceRun::MissingResponse(actual)) => {
                shorter += 1;
                assert_eq!(actual.target, 1);
                assert!(actual.pure.is_empty() && actual.returns.is_empty());
            }
            ([A, A], CanonicalNestedResourceRun::MissingResponse(actual)) => {
                shorter += 1;
                assert_eq!(actual.target, 2);
                assert_eq!(actual.function, 1);
                assert_eq!(actual.pure.len(), 1);
                assert!(actual.returns.is_empty());
                assert_eq!(actual.pure[0].call.result, 73);
            }
            other => panic!("unexpected nested model {other:?}"),
        }
    }
    assert_eq!((complete, shorter), (4, 3));
    artifact.check().unwrap();
}

#[test]
fn private_canonical_nested_resource_tampered_source_image_and_observation_rejected_without_launch()
{
    use ReserveResponse::Available as A;
    let graph = rable_mir::canonical_program::lower_source(NESTED_SOURCE).unwrap();
    let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
    let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    let artifact = prepare_nested(&proof).unwrap();
    let other = rable_mir::canonical_program::lower_source(NESTED_SOURCE).unwrap();
    let other_pure = rable_logic::canonical_pure::verify_canonical_pure(&other).unwrap();
    let other_proof =
        rable_logic::canonical_resource::verify_canonical_resource(&other_pure).unwrap();
    assert!(artifact.observe(&other_proof.histories()[0]).is_err());
    let file = ElfFile64::<cranelift_object::object::Endianness>::parse(&*artifact.bytes).unwrap();
    let offset = |name: &str| {
        let symbol = file
            .symbols()
            .find(|symbol| symbol.name() == Ok(name))
            .unwrap();
        let section = file
            .section_by_index(symbol.section_index().unwrap())
            .unwrap();
        let (start, _) = section.file_range().unwrap();
        usize::try_from(start + symbol.address() - section.address()).unwrap()
    };
    let mut changed = artifact.bytes.clone();
    changed[offset("rable_fn_0")] ^= 1;
    assert!(bind_nested_companion(&artifact.companion_object, &changed, &artifact.plan).is_err());
    let mut changed = artifact.bytes.clone();
    changed[offset("rable_resource_fn_1") + artifact.plan.pure[0].site.offset as usize + 1] ^= 1;
    assert!(bind_nested_companion(&artifact.companion_object, &changed, &artifact.plan).is_err());
    let history = proof
        .histories()
        .iter()
        .find(|h| h.responses() == [A, A, A])
        .unwrap();
    let actual = artifact.observe(history).unwrap();
    let CanonicalNestedResourceRun::Complete(mut complete) = actual else {
        panic!("complete expected")
    };
    complete.pure[0].call.result ^= 1;
    assert!(
        graph::compare_canonical_nested_history(
            &proof,
            &artifact.plan,
            history,
            &CanonicalNestedResourceRun::Complete(complete)
        )
        .is_err()
    );
    let history = proof
        .histories()
        .iter()
        .find(|h| h.responses() == [A, A])
        .unwrap();
    let actual = artifact.observe(history).unwrap();
    let CanonicalNestedResourceRun::MissingResponse(mut missing) = actual else {
        panic!("missing expected")
    };
    missing.target ^= 1;
    assert!(
        graph::compare_canonical_nested_history(
            &proof,
            &artifact.plan,
            history,
            &CanonicalNestedResourceRun::MissingResponse(missing)
        )
        .is_err()
    );
    artifact.check().unwrap();
}

#[path = "closed_resource_nested_mixed_physical.rs"]
mod physical;

#[path = "closed_resource_nested_mixed_own_fixture.rs"]
mod own;
