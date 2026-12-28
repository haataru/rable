//! First private source-bound canonical mixed resource object. The sealed
//! finite source proof and exact ordinary proof select one real resource
//! entry frame and its ordinary companion. No generated process route,
//! publication, or legacy resource admission is provided here.
use super::*;
use crate::canonical_mixed_native::{BoundCanonicalCompanion, MIXED_SOURCE, SYMBOL};
use rable_logic::canonical_resource::{CanonicalAllocationHistory, VerifiedCanonicalResource};
use rable_mir::resource_execution::{
    CanonicalFramePlan, CanonicalInstruction, PureCallPlan, lower_canonical,
};
use rable_semantics::{
    CanonicalMixedResourcePlan, CanonicalMixedResourceRun, MixedPureCallSite, MixedPureFunction,
    MixedReserveSite, ResourceGraphFrame, ResourceGraphResult, ResourceGraphSite,
    ResourceGraphTarget,
    byte_vec::Value as SourceValue,
    model_closed_canonical_resource_elf_checked,
    resource_reference::{Completion, Incomplete, ReserveResponse, StorageRead},
};

const STORE_LOCATION: u32 = u32::MAX - 2;
const MIXED_FRAME_LIMIT: u32 = 4096;

/// Bind every ordinary text function to the exact linked image. Only the
/// known direct-call displacement words may change at link time, and each
/// resolved target must be an exact function entry in the source catalog.
fn bind_companion(
    object: &[u8],
    image: &[u8],
    mixed: &CanonicalMixedResourcePlan,
) -> Result<(), String> {
    crate::freestanding::validate_scalar(object)?;
    let mut expected = BTreeMap::<String, Vec<String>>::new();
    expected.insert(SYMBOL.into(), vec![format!("rable_fn_{}", mixed.entry_mir)]);
    for helper in &mixed.helpers {
        let name = format!("rable_fn_{}", helper.mir_index);
        if expected
            .insert(
                name,
                helper
                    .calls
                    .iter()
                    .map(|id| format!("rable_fn_{id}"))
                    .collect(),
            )
            .is_some()
        {
            return Err("duplicate ordinary helper symbol in mixed source closure".into());
        }
    }
    bind_ordinary_functions(object, image, &expected, &[SYMBOL.to_owned()].into())?;
    pure_byte_io::helper_entry(image)?;
    bind_mixed_direct_call(image, "rable_main", mixed.pure.offset, SYMBOL)
}

// Shared closed ordinary object-to-linked-image binding. Global wrappers
// are the exact compiler-selected root symbols; every other admitted text
// function is local. No pointer from an unverified caller selects an extent.
pub(crate) fn bind_ordinary_functions(
    object: &[u8],
    image: &[u8],
    expected: &BTreeMap<String, Vec<String>>,
    global_exports: &BTreeSet<String>,
) -> Result<(), String> {
    use cranelift_object::object::{
        Architecture, ObjectKind, RelocationKind, RelocationTarget, SectionKind,
    };
    let original = ElfFile64::<cranelift_object::object::Endianness>::parse(object)
        .map_err(|why| why.to_string())?;
    let linked = ElfFile64::<cranelift_object::object::Endianness>::parse(image)
        .map_err(|why| why.to_string())?;
    if original.kind() != ObjectKind::Relocatable
        || linked.kind() != ObjectKind::Executable
        || original.architecture() != Architecture::X86_64
        || linked.architecture() != Architecture::X86_64
        || !original.is_little_endian()
        || !linked.is_little_endian()
        || original.dynamic_symbols().next().is_some()
        || linked.dynamic_symbols().next().is_some()
        || global_exports.is_empty()
        || global_exports
            .iter()
            .any(|name| !expected.contains_key(name))
    {
        return Err("ordinary companion object/image or exact global catalog differs".into());
    }
    let mut actual = BTreeSet::new();
    for symbol in original
        .symbols()
        .filter(|s| s.is_definition() && s.kind() == SymbolKind::Text)
    {
        let name = symbol.name().map_err(|why| why.to_string())?;
        if !actual.insert(name.to_owned()) {
            return Err("duplicate exact ordinary text definition".into());
        }
    }
    if actual != expected.keys().cloned().collect() {
        return Err("ordinary companion object text definitions differ from source closure".into());
    }
    let mut object_relocations = 0usize;
    for (name, calls) in expected {
        let mut objects = original.symbols().filter(|s| s.name() == Ok(name.as_str()));
        let source = objects
            .next()
            .ok_or("ordinary source object symbol absent")?;
        let mut targets = linked.symbols().filter(|s| s.name() == Ok(name.as_str()));
        let target = targets
            .next()
            .ok_or("ordinary linked function symbol absent")?;
        if objects.next().is_some()
            || targets.next().is_some()
            || !target.is_definition()
            || target.kind() != SymbolKind::Text
            || source.is_global() != global_exports.contains(name.as_str())
            || target.is_global() != global_exports.contains(name.as_str())
            || source.size() == 0
            || source.size() != target.size()
        {
            return Err("ordinary source/linked text symbol identity differs".into());
        }
        let section = original
            .section_by_index(
                source
                    .section_index()
                    .ok_or("ordinary object symbol section absent")?,
            )
            .map_err(|why| why.to_string())?;
        let linked_section = linked
            .section_by_index(
                target
                    .section_index()
                    .ok_or("ordinary linked symbol section absent")?,
            )
            .map_err(|why| why.to_string())?;
        if section.kind() != SectionKind::Text || linked_section.kind() != SectionKind::Text {
            return Err("ordinary helper definition outside text".into());
        }
        let start = source
            .address()
            .checked_sub(section.address())
            .ok_or("ordinary helper section offset underflow")?;
        let end = start
            .checked_add(source.size())
            .ok_or("ordinary helper extent overflow")?;
        let mut bytes = section
            .data_range(source.address(), source.size())
            .map_err(|why| why.to_string())?
            .ok_or("ordinary helper object bytes absent")?
            .to_vec();
        let actual_bytes = linked_section
            .data_range(target.address(), target.size())
            .map_err(|why| why.to_string())?
            .ok_or("ordinary linked helper bytes absent")?;
        let mut actual_calls = Vec::new();
        let mut prior = None;
        for (offset, relocation) in section
            .relocations()
            .filter(|(off, _)| start <= *off && *off < end)
        {
            let at = usize::try_from(offset - start)
                .map_err(|_| "ordinary call relocation offset overflow")?;
            // The existing ordinary emitter's wrapper may serialize a
            // PLT32 relocation to its own local body. Accept that exact
            // object representation only for a defined local text entry
            // with addend -4; below the actual static E8 target must be
            // that function itself, not a PLT stub or external address.
            let reloc_ok = match relocation.kind() {
                RelocationKind::Relative => true,
                RelocationKind::PltRelative => {
                    relocation.addend() == -4
                        && matches!(relocation.target(), RelocationTarget::Symbol(id)
                        if original.symbol_by_index(id).is_ok_and(|s|
                            s.is_definition() && s.kind() == SymbolKind::Text && !s.is_global()))
                }
                _ => false,
            };
            if at == 0
                || prior.is_some_and(|p| at < p + 5)
                || !reloc_ok
                || relocation.size() != 32
                || relocation.has_implicit_addend()
                || bytes.get(at - 1..at + 4) != Some(&[0xe8, 0, 0, 0, 0])
                || actual_bytes.get(at - 1) != Some(&0xe8)
            {
                return Err(format!(
                    "ordinary companion relocation is not one direct call displacement: {name} +{at}: {relocation:?}, object={:?}, linked opcode={:?}",
                    bytes.get(at.saturating_sub(1)..at + 4),
                    actual_bytes.get(at.saturating_sub(1))
                ));
            }
            // ELF may encode a local target as its text section plus an
            // addend. Resolve that exact section/address to one admitted
            // function entry, never to an interior address or external symbol.
            let (target_section, base) = match relocation.target() {
                RelocationTarget::Symbol(id) => {
                    let symbol = original
                        .symbol_by_index(id)
                        .map_err(|why| why.to_string())?;
                    (
                        symbol
                            .section_index()
                            .ok_or("ordinary relocation target is not defined text")?,
                        symbol.address(),
                    )
                }
                RelocationTarget::Section(id) => {
                    let s = original
                        .section_by_index(id)
                        .map_err(|why| why.to_string())?;
                    (id, s.address())
                }
                _ => {
                    return Err(
                        "ordinary direct call relocation target is outside closed object".into(),
                    );
                }
            };
            let address = base
                .checked_add_signed(
                    relocation
                        .addend()
                        .checked_add(4)
                        .ok_or("ordinary relocation addend overflow")?,
                )
                .ok_or("ordinary relocation target overflow")?;
            let mut candidates = original.symbols().filter(|s| {
                s.is_definition()
                    && s.kind() == SymbolKind::Text
                    && s.section_index() == Some(target_section)
                    && s.address() == address
            });
            let callee = candidates
                .next()
                .ok_or("ordinary relocation does not name a closed function entry")?;
            let callee_name = callee.name().map_err(|why| why.to_string())?;
            if candidates.next().is_some() || !expected.contains_key(callee_name) {
                return Err("ordinary relocation target outside exact source closure".into());
            }
            let mut linked_callees = linked.symbols().filter(|s| s.name() == Ok(callee_name));
            let linked_callee = linked_callees
                .next()
                .ok_or("ordinary linked target absent")?;
            if linked_callees.next().is_some() {
                return Err("ambiguous linked ordinary target".into());
            }
            let actual_word: [u8; 4] = actual_bytes
                .get(at..at + 4)
                .ok_or("linked ordinary call displacement outside function")?
                .try_into()
                .map_err(|_| "ordinary displacement width")?;
            let next = target
                .address()
                .checked_add((at + 4) as u64)
                .ok_or("ordinary linked call PC overflow")?;
            if next.checked_add_signed(i64::from(i32::from_le_bytes(actual_word)))
                != Some(linked_callee.address())
            {
                return Err(
                    "linked ordinary call target differs from exact object relocation".into(),
                );
            }
            bytes
                .get_mut(at..at + 4)
                .ok_or("ordinary object relocation outside function")?
                .copy_from_slice(&actual_word);
            actual_calls.push(callee_name.to_owned());
            prior = Some(at);
            object_relocations += 1;
        }
        actual_calls.sort_unstable();
        let mut calls = calls.clone();
        calls.sort_unstable();
        if actual_calls != calls || bytes != actual_bytes {
            return Err("ordinary linked source function bytes or call graph differs".into());
        }
    }
    if object_relocations
        != original
            .sections()
            .filter(|s| s.kind() == SectionKind::Text)
            .map(|s| s.relocations().count())
            .sum::<usize>()
    {
        return Err("ordinary companion contains unclassified text relocation".into());
    }
    Ok(())
}

pub(crate) fn bind_mixed_direct_call(
    image: &[u8],
    caller: &str,
    offset: u32,
    wrapper: &str,
) -> Result<(), String> {
    let linked = ElfFile64::<cranelift_object::object::Endianness>::parse(image)
        .map_err(|why| why.to_string())?;
    let mut mains = linked.symbols().filter(|s| s.name() == Ok(caller));
    let main = mains.next().ok_or("mixed linked caller absent")?;
    if mains.next().is_some() {
        return Err("ambiguous mixed linked caller".into());
    }
    let section = linked
        .section_by_index(main.section_index().ok_or("mixed caller section absent")?)
        .map_err(|why| why.to_string())?;
    let bytes = section
        .data_range(main.address(), main.size())
        .map_err(|why| why.to_string())?
        .ok_or("mixed linked caller bytes absent")?;
    let at = usize::try_from(offset).map_err(|_| "mixed ordinary call offset overflow")?;
    let call = bytes
        .get(at..at + 5)
        .ok_or("mixed ordinary call outside caller")?;
    let displacement: [u8; 4] = call[1..]
        .try_into()
        .map_err(|_| "mixed ordinary call displacement width")?;
    let next = main
        .address()
        .checked_add((at + 5) as u64)
        .ok_or("mixed ordinary call PC overflow")?;
    let mut wrappers = linked.symbols().filter(|s| s.name() == Ok(wrapper));
    let target = wrappers.next().ok_or("linked ordinary wrapper absent")?;
    if wrappers.next().is_some()
        || !target.is_definition()
        || !target.is_global()
        || target.kind() != SymbolKind::Text
        || target.size() == 0
        || call[0] != 0xe8
        || next.checked_add_signed(i64::from(i32::from_le_bytes(displacement)))
            != Some(target.address())
    {
        return Err(
            "mixed caller direct target differs from exact ordinary companion entry".into(),
        );
    }
    Ok(())
}

pub(super) fn narrow(n: usize) -> Result<u16, String> {
    u16::try_from(n).map_err(|_| "canonical mixed role or site id overflow".into())
}
pub(crate) fn scalar_role(ty: rp::ScalarType) -> ResourceFixtureRole {
    match ty {
        rp::ScalarType::U8 => ResourceFixtureRole::U8,
        rp::ScalarType::U64 => ResourceFixtureRole::U64,
        rp::ScalarType::Bool => ResourceFixtureRole::Bool,
    }
}
pub(crate) fn ordinary_role(ty: &Ty) -> Result<ResourceFixtureRole, String> {
    match ty {
        Ty::U8 => Ok(ResourceFixtureRole::U8),
        Ty::U64 => Ok(ResourceFixtureRole::U64),
        Ty::Bool => Ok(ResourceFixtureRole::Bool),
        _ => Err("unsupported canonical mixed ordinary ABI type".into()),
    }
}
pub(crate) fn scalar_argument(
    operand: ex::ScalarOperand,
) -> Result<ResourceFixtureArgument, String> {
    Ok(match operand {
        ex::ScalarOperand::Slot(slot) => ResourceFixtureArgument::ScalarSlot(narrow(slot.index())?),
        ex::ScalarOperand::U8(value) => ResourceFixtureArgument::ScalarLiteral(u64::from(value)),
        ex::ScalarOperand::U64(value) => ResourceFixtureArgument::ScalarLiteral(value),
        ex::ScalarOperand::Bool(value) => ResourceFixtureArgument::ScalarLiteral(u64::from(value)),
    })
}

pub(super) fn order(frame: &CanonicalFramePlan) -> Result<Vec<usize>, String> {
    fn successors(exit: &ex::Exit) -> [Option<usize>; 2] {
        match exit {
            ex::Exit::Goto(next) => [Some(*next), None],
            ex::Exit::Branch {
                then_block,
                else_block,
                ..
            } => [Some(*then_block), Some(*else_block)],
            ex::Exit::Close(_) => [None, None],
        }
    }
    let mut incoming = vec![0usize; frame.blocks.len()];
    for block in &frame.blocks {
        for next in successors(&block.exit).into_iter().flatten() {
            *incoming
                .get_mut(next)
                .ok_or("canonical mixed block edge absent")? += 1;
        }
    }
    let mut work: VecDeque<_> = incoming
        .iter()
        .enumerate()
        .filter_map(|(id, &n)| (n == 0).then_some(id))
        .collect();
    let mut reachable = BTreeSet::from([frame.entry]);
    let mut visited = 0usize;
    let mut result = Vec::new();
    while let Some(id) = work.pop_front() {
        visited += 1;
        let live = reachable.contains(&id);
        if live {
            result.push(id);
        }
        for next in successors(&frame.blocks[id].exit).into_iter().flatten() {
            if live {
                reachable.insert(next);
            }
            incoming[next] = incoming[next]
                .checked_sub(1)
                .ok_or("invalid canonical mixed edge count")?;
            if incoming[next] == 0 {
                work.push_back(next);
            }
        }
    }
    if visited != frame.blocks.len() || result.first() != Some(&frame.entry) {
        return Err("unsupported canonical mixed cyclic or disconnected entry graph".into());
    }
    Ok(result)
}

fn storage_imports(frame: &CanonicalFramePlan, order: &[usize]) -> Result<BTreeSet<usize>, String> {
    // All stored operations must have a supported shape, even if a future
    // reconstruction includes a dead block. Only reachable ones emit imports.
    let mut needed = BTreeSet::new();
    let mut pure_count = 0;
    for (block, body) in frame.blocks.iter().enumerate() {
        let live = order.contains(&block);
        for instruction in &body.instructions {
            let mut add = |primitive: Primitive| {
                if live {
                    needed.insert(primitive.index());
                }
            };
            match instruction {
                CanonicalInstruction::PureCall(_) => {
                    if !live { return Err("fixed ordinary call is outside native CFG".into()); }
                    pure_count += 1;
                }
                CanonicalInstruction::Resource(op) => match op {
                    ex::Instruction::Create { .. } => add(Primitive::New),
                    ex::Instruction::ReserveTo { capacity, .. } => {
                        add(Primitive::Cap);
                        if *capacity != ex::ScalarOperand::U64(0) { add(Primitive::Grow); }
                    }
                    ex::Instruction::Push { .. } => add(Primitive::Push),
                    ex::Instruction::Len { .. } => add(Primitive::Len),
                    ex::Instruction::At { .. } => add(Primitive::Read),
                    ex::Instruction::Retire { .. } => add(Primitive::Release),
                    ex::Instruction::Copy { .. } | ex::Instruction::Binary { .. }
                    | ex::Instruction::Not { .. } | ex::Instruction::Transfer { .. } => (),
                    ex::Instruction::Call(_) => return Err("first canonical mixed emitter has no resource-to-resource native call route".into()),
                },
            }
        }
        if matches!(&body.exit, ex::Exit::Close(close)
            if !matches!(close.result, ex::ReturnValue::Scalar(_)) || !close.loans.is_empty())
        {
            return Err(
                "first canonical mixed entry requires scalar result without loan formals".into(),
            );
        }
    }
    if pure_count != 1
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
        return Err("fixed canonical mixed storage/call inventory differs".into());
    }
    Ok(needed)
}

pub(crate) fn fixed_pure_site(frame: &CanonicalFramePlan) -> Result<&PureCallPlan, String> {
    let calls = frame
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter_map(|op| match op {
            CanonicalInstruction::PureCall(call) => Some(call),
            _ => None,
        })
        .collect::<Vec<_>>();
    let [call] = calls.as_slice() else {
        return Err("fixed canonical mixed scalar call absent or duplicated".into());
    };
    Ok(call)
}

fn check_fixed_proof(
    proof: &VerifiedCanonicalResource<'_, '_>,
    frame: &CanonicalFramePlan,
) -> Result<(), String> {
    if proof.graph().source() != MIXED_SOURCE
        || proof.graph().entry_id() != frame.function
        || frame.function != 1
        || !frame.params.is_empty()
        || frame.result != rp::ResultMode::Scalar(rp::ScalarType::U64)
        || frame.return_identity.is_some()
        || frame.slots.is_empty()
        || frame.slots.len() > 256
        || proof.histories().len() != 3
        || proof.complete_histories() != 2
        || proof.shorter_histories() != 1
    {
        return Err("first canonical mixed emitter requires the exact fixed closed source and full K1 proof".into());
    }
    let pure = fixed_pure_site(frame)?;
    let [ex::ScalarOperand::Slot(input)] = pure.args.as_slice() else {
        return Err("fixed mixed scalar input must be actual source local".into());
    };
    if pure.site.callee != 2
        || pure.params != [rp::ScalarType::U64]
        || pure.result != rp::ScalarType::U64
    {
        return Err("fixed canonical pure ABI differs".into());
    }
    for (responses, expected) in [
        (
            vec![],
            Completion::Incomplete(Incomplete::MissingReserveResponse),
        ),
        (
            vec![ReserveResponse::Available],
            Completion::Returned(SourceValue::U64(73)),
        ),
        (
            vec![ReserveResponse::Denied],
            Completion::Returned(SourceValue::U64(0)),
        ),
    ] {
        let mut history = proof
            .histories()
            .iter()
            .filter(|h| h.responses() == responses);
        let observation = history
            .next()
            .ok_or("fixed mixed source proof lacks response history")?
            .observation();
        if history.next().is_some()
            || observation.resource.report.completion != expected
            || observation.resource.report.reserves_consumed != responses.len()
        {
            return Err("fixed mixed source proof response or result differs".into());
        }
        match expected {
            Completion::Returned(SourceValue::U64(73)) => {
                let [call] = observation.ordinary_calls.as_slice() else {
                    return Err(
                        "fixed successful source history must call its ordinary helper".into(),
                    );
                };
                let [live] = call.live.as_slice() else {
                    return Err("fixed ordinary helper must preserve one live owner".into());
                };
                let [read] = observation.resource.reads.as_slice() else {
                    return Err("fixed source history must read actual owner length".into());
                };
                let Some(CanonicalInstruction::Resource(ex::Instruction::Len {
                    owner: ex::ReadAccess::Owned(owner),
                    dest,
                })) = frame
                    .blocks
                    .get(read.site.block)
                    .and_then(|b| b.instructions.get(read.site.instruction))
                else {
                    return Err(
                        "fixed ordinary operand is not the exact planned owned Len site".into(),
                    );
                };
                if call.site != pure.site
                    || call.dest != pure.dest.index()
                    || call.arguments != [SourceValue::U64(1)]
                    || call.result != SourceValue::U64(73)
                    || call.ordinary_fuel_used == 0
                    || live.capacity != 1
                    || live.bytes != [42]
                    || read.site.function != frame.function
                    || read.site.dest != input.index()
                    || read.site.owner != owner.index()
                    || *dest != *input
                    || read.role != rable_semantics::resource_reference::StorageReadRole::Owned
                    || read.site.activation != call.activation
                    || read.owner != *live
                    || read.legacy_events_before != call.legacy_events_before
                    || read.operation != (StorageRead::Len { result: 1 })
                    || !observation.resource.report.live.is_empty()
                    || observation.missing_reserve.is_some()
                {
                    return Err("fixed source-proved ordinary call/member history differs".into());
                }
            }
            Completion::Returned(SourceValue::U64(0)) => {
                if !observation.ordinary_calls.is_empty()
                    || !observation.resource.report.live.is_empty()
                    || observation.missing_reserve.is_some()
                {
                    return Err("fixed denial must not call helper or retain owners".into());
                }
            }
            Completion::Incomplete(Incomplete::MissingReserveResponse) => {
                let missing = observation
                    .missing_reserve
                    .as_ref()
                    .ok_or("fixed missing reserve boundary absent")?;
                let op = frame
                    .blocks
                    .get(missing.block)
                    .and_then(|b| b.instructions.get(missing.instruction));
                let Some(CanonicalInstruction::Resource(ex::Instruction::ReserveTo {
                    owner: ex::WriteAccess::Owned(owner),
                    capacity: ex::ScalarOperand::U64(target),
                    success,
                })) = op
                else {
                    return Err(
                        "fixed missing reserve does not bind planned owner operation".into(),
                    );
                };
                if missing.function != frame.function
                    || missing.owner != owner.index()
                    || missing.success != success.index()
                    || missing.target != *target
                    || *target != 1
                    || missing.before.capacity != 0
                    || !missing.before.bytes.is_empty()
                    || observation.resource.report.live != [missing.before.clone()]
                    || !observation.ordinary_calls.is_empty()
                {
                    return Err("fixed missing reserve source role or snapshot differs".into());
                }
            }
            _ => return Err("unexpected fixed canonical proof result".into()),
        }
    }
    Ok(())
}

fn lower_mixed_frame(
    module: &mut ObjectModule,
    ctx: &mut cranelift_codegen::Context,
    frame: &CanonicalFramePlan,
    order: &[usize],
    runtime_ids: &[Option<FuncId>; 7],
    companion: &BoundCanonicalCompanion<'_, '_>,
) -> Result<Vec<SiteTag<u16>>, String> {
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
        frame: RoleFrame {
            slots: &frame.slots,
            params: &frame.params,
            return_identity: frame.return_identity,
        },
        // Explicit first scope: no resource-to-resource call. Ordinary
        // scalar calls have their own variant and never enter user_call.
        frames: &[],
        functions: &[],
        locals: &[],
        runtime_ids,
        runtime: &runtime,
        slot,
        blocks,
        incoming: BTreeMap::new(),
        tags: Vec::new(),
        block: 0,
        instruction: 0,
    };
    lower.initialize(frame.entry, args)?;
    let mut pure_count = 0;
    for &id in order {
        lower.block = narrow(id)?;
        lower.b.switch_to_block(lower.blocks[&id]);
        let block = &frame.blocks[id];
        for (i, op) in block.instructions.iter().enumerate() {
            lower.instruction = narrow(i)?;
            match op {
                CanonicalInstruction::Resource(ex::Instruction::Call(_)) => {
                    return Err(
                        "resource callee not supported by first canonical mixed emitter".into(),
                    );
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
                        .map(scalar_argument)
                        .collect::<Result<Vec<_>, _>>()?;
                    let location = u32::try_from(lower.tags.len() + 1)
                        .map_err(|_| "canonical mixed native call tag overflow")?;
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
                            callee: narrow(call.site.callee)?,
                            destination: narrow(call.dest.index())?,
                        },
                        owner: None,
                        block: lower.block,
                        instruction: lower.instruction,
                        arguments,
                        owner_result: None,
                    });
                    lower.canonical(result, lower.scalar_type(call.dest.index())?);
                    // The single actual destination store has independent
                    // finalized machine source-location metadata. It follows
                    // the companion's full status/canonical result checks.
                    lower.b.set_srcloc(ir::SourceLoc::new(STORE_LOCATION));
                    lower.store(call.dest.index(), result)?;
                    lower.b.set_srcloc(ir::SourceLoc::default());
                    pure_count += 1;
                }
            }
        }
        lower.exit(&block.exit)?;
    }
    if pure_count != 1 {
        return Err("fixed mixed machine caller has wrong ordinary call count".into());
    }
    lower.b.seal_all_blocks();
    lower.b.finalize();
    Ok(lower.tags)
}

pub(crate) fn compiled_catalog(
    proof: &VerifiedCanonicalResource<'_, '_>,
    call: &PureCallPlan,
) -> Result<(u16, Vec<MixedPureFunction>), String> {
    use rable_mir::canonical_program::BodyKind;
    let source = proof.graph();
    let ordinary = source.pure_program();
    let entry = source
        .pure_function_index(call.site.callee)
        .ok_or("ordinary source entry MIR absent")?;
    let selected = ordinary
        .functions
        .get(entry)
        .ok_or("ordinary source entry function absent")?;
    let graph = crate::graph_for_entry(ordinary, selected, true)?;
    let helpers = graph
        .reachable
        .iter()
        .map(|&index| {
            let function = &ordinary.functions[index];
            let global = source
                .functions()
                .iter()
                .find(|f| f.body() == (BodyKind::Pure { mir_index: index }))
                .ok_or("ordinary helper absent from source-global catalog")?;
            Ok(MixedPureFunction {
                global: narrow(global.id())?,
                mir_index: narrow(index)?,
                params: function
                    .params
                    .iter()
                    .map(|&id| ordinary_role(&function.locals[id].ty))
                    .collect::<Result<Vec<_>, _>>()?,
                result: ordinary_role(&function.ret)?,
                calls: graph.edges[index]
                    .iter()
                    .copied()
                    .map(narrow)
                    .collect::<Result<Vec<_>, _>>()?,
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    Ok((narrow(entry)?, helpers))
}

fn mixed_object(
    proof: &VerifiedCanonicalResource<'_, '_>,
    frame: &CanonicalFramePlan,
    companion: &BoundCanonicalCompanion<'_, '_>,
) -> Result<(Vec<u8>, Captured<u16>, CanonicalMixedResourcePlan), String> {
    check_fixed_proof(proof, frame)?;
    let order = order(frame)?;
    let needed = storage_imports(frame, &order)?;
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|why| why.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|why| why.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(
            isa,
            "rable-private-canonical-mixed-resource",
            default_libcall_names(),
        )
        .map_err(|why| why.to_string())?,
    );
    let mut main = ir::Signature::new(isa::CallConv::SystemV);
    main.returns.push(ir::AbiParam::new(I64));
    let entry = module
        .declare_function("rable_main", Linkage::Export, &main)
        .map_err(|why| why.to_string())?;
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
    let mut ctx = module.make_context();
    ctx.func = ir::Function::with_name_signature(ir::UserFuncName::user(0, entry.as_u32()), main);
    let tags = lower_mixed_frame(
        &mut module,
        &mut ctx,
        frame,
        &order,
        &runtime_ids,
        companion,
    )?;
    let before = ctx.func.clone();
    ctx.verify(module.isa()).map_err(|why| why.to_string())?;
    module
        .define_function(entry, &mut ctx)
        .map_err(|why| why.to_string())?;
    let code = ctx
        .compiled_code()
        .ok_or("canonical mixed resource machine frame absent")?;
    let captured = capture_roles(
        narrow(frame.function)?,
        "rable_main",
        RoleFrame {
            slots: &frame.slots,
            params: &frame.params,
            return_identity: frame.return_identity,
        },
        None,
        &before,
        code,
        &tags,
    )?;
    if captured.frame_size > MIXED_FRAME_LIMIT || !captured.frame_size.is_multiple_of(16) {
        return Err("fixed canonical mixed frame exceeds bounded geometry".into());
    }
    let store_ranges = code
        .buffer
        .get_srclocs_sorted()
        .iter()
        .filter(|location| location.loc.bits() == STORE_LOCATION)
        .collect::<Vec<_>>();
    let [store] = store_ranges.as_slice() else {
        return Err("fixed canonical mixed ordinary result store not uniquely finalized".into());
    };
    if store.start >= store.end || store.end as usize > code.code_buffer().len() {
        return Err("fixed canonical mixed result store extent differs".into());
    }
    // The marked CLIF store can include one machine address-generation
    // instruction before the write. Decode this exact finalized range to
    // select the actual full-width store, never guess from its start. The
    // observer also checks the actual destination address and full value.
    let result_store = rable_semantics::capture_canonical_mixed_result_store(
        code.code_buffer(),
        store.start,
        store.end,
    )?;
    let planned = fixed_pure_site(frame)?;
    let (entry_mir, helpers) = compiled_catalog(proof, planned)?;
    let mut primitives = Vec::new();
    let mut pure_sites = Vec::new();
    let mut reserves = Vec::new();
    for site in &captured.calls {
        match site.target {
            SiteTarget::Primitive(primitive) => {
                if primitive == ResourceFixturePrimitive::Grow {
                    let Some(CanonicalInstruction::Resource(ex::Instruction::ReserveTo {
                        owner: ex::WriteAccess::Owned(owner),
                        success,
                        ..
                    })) = frame
                        .blocks
                        .get(usize::from(site.block))
                        .and_then(|b| b.instructions.get(usize::from(site.instruction)))
                    else {
                        return Err("captured Grow absent from exact canonical reserve plan".into());
                    };
                    if site.owner != Some(narrow(owner.index())?) {
                        return Err("captured Grow has wrong owner role".into());
                    }
                    reserves.push(MixedReserveSite {
                        offset: site.offset,
                        block: site.block,
                        instruction: site.instruction,
                        owner: narrow(owner.index())?,
                        success: narrow(success.index())?,
                    });
                }
                primitives.push(ResourceGraphSite {
                    offset: site.offset,
                    target: ResourceGraphTarget::Primitive(primitive),
                    owner: site.owner,
                    block: site.block,
                    instruction: site.instruction,
                    arguments: site.arguments.clone(),
                    owner_result: site.owner_result,
                });
            }
            SiteTarget::Function(_) => {
                return Err("mixed caller unexpectedly emitted resource function call".into());
            }
            SiteTarget::Ordinary {
                callee,
                destination,
            } => {
                if site.owner.is_some()
                    || site.owner_result.is_some()
                    || callee != narrow(planned.site.callee)?
                    || destination != narrow(planned.dest.index())?
                    || usize::from(site.block) != planned.site.block
                    || usize::from(site.instruction) != planned.site.operation
                    || site.arguments
                        != planned
                            .args
                            .iter()
                            .copied()
                            .map(scalar_argument)
                            .collect::<Result<Vec<_>, _>>()?
                    || result_store <= site.offset
                {
                    return Err(
                        "mixed ordinary machine call differs from exact planned site".into(),
                    );
                }
                pure_sites.push(MixedPureCallSite {
                    offset: site.offset,
                    callee_global: callee,
                    block: site.block,
                    instruction: site.instruction,
                    arguments: site.arguments.clone(),
                    dest: destination,
                    params: planned.params.iter().copied().map(scalar_role).collect(),
                    result: scalar_role(planned.result),
                    result_store,
                });
            }
        }
    }
    let [pure] = pure_sites.as_slice() else {
        return Err("wrong count of captured canonical ordinary machine sites".into());
    };
    if reserves.len() != 1 {
        return Err("fixed canonical mixed machine must capture one actual Grow site".into());
    }
    let frame = ResourceGraphFrame {
        function: captured.function,
        frame_size: captured.frame_size,
        slot_offset: captured.slot_offset,
        slot_words: captured.slot_words,
        roles: captured.roles.clone(),
        parameter_slots: captured.parameter_slots.clone(),
        result: ResourceGraphResult::Scalar(ResourceFixtureRole::U64),
        return_owner: None,
        return_origin: None,
        calls: primitives,
    };
    let mixed = CanonicalMixedResourcePlan {
        frame,
        pure: pure.clone(),
        entry_mir,
        helpers,
        reserves,
    };
    let object = module.finish().emit().map_err(|why| why.to_string())?;
    let mut imports = needed
        .into_iter()
        .map(|i| PRIMITIVES[i].runtime().0)
        .collect::<BTreeSet<_>>();
    imports.insert(SYMBOL);
    buffer_link::validate_object(&object, &imports, &["rable_main"].into())?;
    captured.bind(&object, false)?;
    Ok((object, captured, mixed))
}

// A private retained image is only an emission artifact. Its proof and
// capture do not authorize any physical execution or public publication.
// The independent mixed observer must still replay all proof histories.
struct PreparedCanonicalMixed<'resource, 'pure, 'source> {
    proof: &'resource VerifiedCanonicalResource<'pure, 'source>,
    bytes: Vec<u8>,
    capture: Captured<u16>,
    mixed: CanonicalMixedResourcePlan,
    companion_object: Vec<u8>,
    original: graph::RetainedGraphImage,
}
impl PreparedCanonicalMixed<'_, '_, '_> {
    fn check(&self) -> Result<(), String> {
        self.check_mode(0o400)
    }

    fn check_mode(&self, mode: u32) -> Result<(), String> {
        if self.proof.graph().source() != MIXED_SOURCE
            || usize::from(self.mixed.frame.function) != self.proof.graph().entry_id()
        {
            return Err("retained mixed canonical proof identity differs".into());
        }
        self.original.check_mode(&self.bytes, mode)?;
        self.capture.bind(&self.bytes, true)?;
        bind_companion(&self.companion_object, &self.bytes, &self.mixed)?;
        self.original.check_mode(&self.bytes, mode)?;
        Ok(())
    }

    /// Only exact response-prefix histories retained by this resource proof
    /// may enter the mixed observer. Neither an equal reconstructed report,
    /// arbitrary schedule, replacement ELF, nor externally asserted success
    /// can select this model-only gate.
    fn observe(
        &self,
        history: &CanonicalAllocationHistory,
    ) -> Result<CanonicalMixedResourceRun, String> {
        if !self
            .proof
            .histories()
            .iter()
            .any(|known| std::ptr::eq(known, history))
        {
            return Err("mixed decoder response history is not retained by exact proof".into());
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
        let actual =
            model_closed_canonical_resource_elf_checked(&self.bytes, FUEL, &self.mixed, &choices);
        self.check()?;
        let actual = actual?;
        // The independent source/ordinary reference comparison receives the
        // actual decoder observation, not a reconstruction from contracts.
        graph::compare_canonical_mixed_history(self.proof, &self.mixed, history, &actual)?;
        Ok(actual)
    }
}

#[path = "closed_resource_mixed_physical.rs"]
mod physical;

fn prepare_mixed<'resource, 'pure, 'source>(
    proof: &'resource VerifiedCanonicalResource<'pure, 'source>,
) -> Result<PreparedCanonicalMixed<'resource, 'pure, 'source>, String> {
    if proof.graph().source() != MIXED_SOURCE || !std::ptr::eq(proof.graph(), proof.pure().graph())
    {
        return Err(
            "first canonical mixed emitter requires exact fixed source and retained pure proof"
                .into(),
        );
    }
    let plan = lower_canonical(proof.pure().graph())
        .map_err(|why| format!("canonical mixed role plan: {why:?}"))?;
    if !std::ptr::eq(plan.source(), proof.graph()) || plan.frames().count() != 1 {
        return Err(
            "first canonical mixed emitter requires one exact source resource frame".into(),
        );
    }
    let frame = plan
        .frame(plan.entry())
        .ok_or("canonical mixed entry frame absent")?;
    check_fixed_proof(proof, frame)?;
    let companion = BoundCanonicalCompanion::prepare(proof.pure(), &plan)?;
    let (object, capture, mixed) = mixed_object(proof, frame, &companion)?;
    let runtime = buffer_link::compile_buffer_runtime(false, false)?;
    let directory = tempfile::tempdir().map_err(|why| why.to_string())?;
    let output = directory.path().join("model-only-canonical-mixed-resource");
    // All three objects are produced above from the exact sealed source or
    // unchanged compiler-owned storage runtime. This new private link is
    // not the old public pure/stdin or resource profile and has no path API.
    link_parts_inner(
        &object,
        Some(&runtime),
        None,
        Some(companion.object()),
        &output,
    )?;
    let (original, bytes) = graph::retain_graph_image(directory, &output)?;
    let prepared = PreparedCanonicalMixed {
        proof,
        bytes,
        capture,
        mixed,
        original,
        companion_object: companion.object().to_vec(),
    };
    prepared.check()?;
    Ok(prepared)
}

#[test]
fn private_canonical_mixed_resource_exact_original_metadata_without_launch() {
    let graph = rable_mir::canonical_program::lower_source(MIXED_SOURCE).unwrap();
    let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
    let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    let artifact = prepare_mixed(&proof).unwrap();
    artifact.check().unwrap();
    assert_eq!(artifact.mixed.frame.function, 1);
    assert_eq!(artifact.mixed.pure.callee_global, 2);
    assert_eq!(artifact.mixed.pure.params, [ResourceFixtureRole::U64]);
    assert_eq!(artifact.mixed.pure.result, ResourceFixtureRole::U64);
    assert_eq!(artifact.mixed.entry_mir, 1);
    assert_eq!(
        artifact
            .mixed
            .helpers
            .iter()
            .map(|h| (h.global, h.mir_index, h.calls.clone()))
            .collect::<Vec<_>>(),
        [(0, 0, vec![]), (2, 1, vec![0])]
    );
    assert_eq!(artifact.mixed.reserves.len(), 1);
    assert_eq!(
        artifact.mixed.frame.calls.len() + 1,
        artifact.capture.calls.len()
    );
    assert!(artifact.mixed.pure.result_store > artifact.mixed.pure.offset);
    assert!(
        artifact.mixed.frame.calls.iter().any(
            |call| call.target == ResourceGraphTarget::Primitive(ResourceFixturePrimitive::Len)
        )
    );
    // Both altered helper text and a changed direct-call displacement must
    // fail the exact linked closure check. No executable image is written.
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
    let mut changed_helper = artifact.bytes.clone();
    changed_helper[offset("rable_fn_0")] ^= 1;
    assert!(bind_companion(&artifact.companion_object, &changed_helper, &artifact.mixed).is_err());
    let mut changed_call = artifact.bytes.clone();
    changed_call[offset("rable_main") + artifact.mixed.pure.offset as usize + 1] ^= 1;
    assert!(bind_companion(&artifact.companion_object, &changed_call, &artifact.mixed).is_err());
    // A real linked object was produced and retained read-only. This test
    // deliberately makes no whole-image or physical execution claim.
    artifact.check().unwrap();
}

#[test]
fn private_canonical_mixed_resource_rejects_other_verified_source_without_link() {
    let changed = MIXED_SOURCE.replace("73", "74");
    let graph = rable_mir::canonical_program::lower_source(&changed).unwrap();
    let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
    let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    assert!(prepare_mixed(&proof).is_err());
}

#[test]
fn private_canonical_mixed_resource_all_three_actual_histories_without_launch() {
    use rable_semantics::{MixedPureNestedObservation, ResourceFixtureSnapshot};
    let graph = rable_mir::canonical_program::lower_source(MIXED_SOURCE).unwrap();
    let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
    let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    let artifact = prepare_mixed(&proof).unwrap();
    assert_eq!(proof.histories().len(), 3);
    let (mut complete, mut shorter) = (0, 0);
    for history in proof.histories() {
        let actual = artifact
            .observe(history)
            .unwrap_or_else(|why| panic!("mixed history {:?}: {why}", history.responses()));
        match (history.responses(), actual) {
            ([], CanonicalMixedResourceRun::MissingResponse(actual)) => {
                shorter += 1;
                assert!(actual.pure.is_none());
                assert_eq!(actual.allocations_consumed, 0);
                assert!(actual.retired.is_empty());
                assert_eq!(actual.site, artifact.mixed.reserves[0]);
                assert_eq!((actual.owner, actual.target), (1, 1));
                assert_eq!(
                    actual.state,
                    [ResourceFixtureSnapshot {
                        id: 1,
                        capacity: 0,
                        bytes: vec![]
                    }]
                );
                assert_eq!(actual.owners, [(artifact.mixed.reserves[0].owner, 1)]);
            }
            ([ReserveResponse::Denied], CanonicalMixedResourceRun::Complete(actual)) => {
                complete += 1;
                assert!(actual.pure.is_none());
                assert_eq!(
                    (actual.resource.elf.exit_arg, actual.resource.elf.exit),
                    (0, 0)
                );
                assert_eq!(actual.resource.allocations_consumed, 1);
                assert_eq!(actual.resource.unused_allocations, 0);
                assert_eq!(actual.resource.retired, [1]);
            }
            ([ReserveResponse::Available], CanonicalMixedResourceRun::Complete(actual)) => {
                complete += 1;
                assert_eq!(
                    (actual.resource.elf.exit_arg, actual.resource.elf.exit),
                    (73, 73)
                );
                assert_eq!(actual.resource.allocations_consumed, 1);
                assert_eq!(actual.resource.unused_allocations, 0);
                assert_eq!(actual.resource.retired, [1]);
                let ordinary = actual.pure.expect("real converted ordinary call absent");
                assert_eq!(ordinary.caller, 1);
                assert_eq!(ordinary.callee_global, 2);
                assert_eq!(ordinary.arguments, [1]);
                assert_eq!((ordinary.status, ordinary.result), (0, 73));
                assert_eq!(ordinary.dest, artifact.mixed.pure.dest);
                assert_eq!(ordinary.result_store, artifact.mixed.pure.result_store);
                assert_eq!(ordinary.offset, artifact.mixed.pure.offset);
                assert!(ordinary.instructions > 0);
                assert_eq!(
                    ordinary.before,
                    [ResourceFixtureSnapshot {
                        id: 1,
                        capacity: 1,
                        bytes: vec![42]
                    }]
                );
                assert_eq!(ordinary.after, ordinary.before);
                assert_eq!(
                    ordinary.owners_before,
                    [(artifact.mixed.reserves[0].owner, 1)]
                );
                assert_eq!(ordinary.owners_after, ordinary.owners_before);
                assert_eq!(
                    ordinary.nested,
                    [
                        MixedPureNestedObservation {
                            global: 0,
                            mir_index: 0,
                            caller_mir: Some(1),
                            arguments: vec![1],
                            result: 73
                        },
                        MixedPureNestedObservation {
                            global: 2,
                            mir_index: 1,
                            caller_mir: None,
                            arguments: vec![1],
                            result: 73
                        },
                    ]
                );
            }
            unexpected => panic!("unexpected exact mixed run {unexpected:?}"),
        }
    }
    assert_eq!((complete, shorter), (2, 1));
    artifact.check().unwrap();
}

#[test]
fn private_canonical_mixed_resource_rejects_changed_decoder_metadata_and_histories_without_launch()
{
    use rable_semantics::ResourceFixtureSnapshot;
    let graph = rable_mir::canonical_program::lower_source(MIXED_SOURCE).unwrap();
    let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
    let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    let artifact = prepare_mixed(&proof).unwrap();
    let success = proof
        .histories()
        .iter()
        .find(|h| h.responses() == [ReserveResponse::Available])
        .unwrap();
    let missing = proof
        .histories()
        .iter()
        .find(|h| h.responses().is_empty())
        .unwrap();
    let equal_but_detached = (*success).clone();
    assert!(artifact.observe(&equal_but_detached).is_err());
    let complete = artifact.observe(success).unwrap();
    let shorter = artifact.observe(missing).unwrap();
    // The following deliberately malformed observations cannot substitute
    // for the original decoder output; each must fail the independent gate.
    for mutation in 0..3 {
        let mut bad = complete.clone();
        let CanonicalMixedResourceRun::Complete(actual) = &mut bad else {
            panic!("expected complete fixture")
        };
        let ordinary = actual.pure.as_mut().unwrap();
        match mutation {
            0 => ordinary.result = 74,
            1 => ordinary.after.push(ResourceFixtureSnapshot {
                id: 2,
                capacity: 1,
                bytes: vec![99],
            }),
            2 => ordinary.owners_after.push((artifact.mixed.pure.dest, 2)),
            _ => unreachable!(),
        }
        assert!(
            graph::compare_canonical_mixed_history(&proof, &artifact.mixed, success, &bad).is_err()
        );
    }
    for mutation in 0..3 {
        let mut bad = shorter.clone();
        let CanonicalMixedResourceRun::MissingResponse(actual) = &mut bad else {
            panic!("expected shorter fixture")
        };
        match mutation {
            0 => actual.target = 2,
            1 => actual.site.success = artifact.mixed.pure.dest,
            2 => actual.state[0].bytes.push(42),
            _ => unreachable!(),
        }
        assert!(
            graph::compare_canonical_mixed_history(&proof, &artifact.mixed, missing, &bad).is_err()
        );
    }
    for mutation in 0..2 {
        let mut plan = artifact.mixed.clone();
        if mutation == 0 {
            plan.pure.offset += 1;
        } else {
            plan.pure.result_store += 1;
        }
        // Raw independent decoder negative, never a successful gate input.
        assert!(
            model_closed_canonical_resource_elf_checked(
                &artifact.bytes,
                FUEL,
                &plan,
                &[ResourceFixtureAllocation::Available]
            )
            .is_err()
        );
    }
    let file = ElfFile64::<cranelift_object::object::Endianness>::parse(&*artifact.bytes).unwrap();
    let main = file
        .symbols()
        .find(|s| s.name() == Ok("rable_main"))
        .unwrap();
    let section = file
        .section_by_index(main.section_index().unwrap())
        .unwrap();
    let (start, _) = section.file_range().unwrap();
    let offset = usize::try_from(start + main.address() - section.address()).unwrap()
        + artifact.mixed.pure.offset as usize;
    let mut bad = artifact.bytes.clone();
    bad[offset + 1] ^= 1;
    assert!(bind_companion(&artifact.companion_object, &bad, &artifact.mixed).is_err());
    assert!(
        model_closed_canonical_resource_elf_checked(
            &bad,
            FUEL,
            &artifact.mixed,
            &[ResourceFixtureAllocation::Available]
        )
        .is_err()
    );
    artifact.check().unwrap();
}

#[path = "closed_resource_mixed_own_fixture.rs"]
mod own;
