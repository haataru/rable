//! Opt-in comparison of one actual decoded canonical mixed image history.
//! The first observer supports a single resource frame and one scalar
//! boundary. This module grants no source, executable, or launch authority.
use super::*;
use rable_logic::canonical_resource::{CanonicalAllocationHistory, VerifiedCanonicalResource};
use rable_mir::{
    ExprKind, Place, Statement, Terminator, Ty,
    canonical_program::{BodyKind, CallKind, CanonicalProgram},
    resource_execution::{CanonicalFramePlan, CanonicalInstruction, PureCallPlan, lower_canonical},
};
use rable_semantics::{
    CanonicalMixedResourcePlan, CanonicalMixedResourceRun, MixedPureCallObservation,
    MixedPureFunction, MixedPureNestedObservation, MixedReserveSite, ResourceFixtureArgument,
    ResourceFixtureRole as Role, ResourceGraphResult, ResourceGraphTarget,
};

fn narrow(value: usize) -> Result<u16, String> {
    u16::try_from(value).map_err(|_| "canonical mixed role/site exceeds u16".into())
}
fn role(ty: rp::ScalarType) -> Role {
    match ty {
        rp::ScalarType::U8 => Role::U8,
        rp::ScalarType::U64 => Role::U64,
        rp::ScalarType::Bool => Role::Bool,
    }
}
fn ordinary_role(ty: &Ty) -> Result<Role, String> {
    Ok(match ty {
        Ty::U8 => Role::U8,
        Ty::U64 => Role::U64,
        Ty::Bool => Role::Bool,
        _ => return Err("unsupported ordinary mixed role".into()),
    })
}
fn word(value: Value) -> Result<u64, String> {
    match scalar(value) {
        Word::Scalar(n) => Ok(n),
        _ => Err("expected canonical scalar value".into()),
    }
}
fn argument(o: ex::ScalarOperand) -> Result<ResourceFixtureArgument, String> {
    use ex::ScalarOperand as O;
    Ok(match o {
        O::Slot(slot) => ResourceFixtureArgument::ScalarSlot(narrow(slot.index())?),
        O::U8(n) => ResourceFixtureArgument::ScalarLiteral(u64::from(n)),
        O::U64(n) => ResourceFixtureArgument::ScalarLiteral(n),
        O::Bool(b) => ResourceFixtureArgument::ScalarLiteral(u64::from(b)),
    })
}

struct Catalog {
    source: CanonicalFramePlan,
    pure: PureCallPlan,
    owner: u16,
    leaf_mir: u16,
}

fn function_catalog(
    graph: &CanonicalProgram,
    outer: u16,
) -> Result<(Vec<MixedPureFunction>, u16), String> {
    let mut helpers = Vec::new();
    for declaration in graph.functions() {
        let BodyKind::Pure { mir_index } = declaration.body() else {
            continue;
        };
        let f = graph
            .pure_program()
            .functions
            .get(mir_index)
            .ok_or("ordinary MIR absent")?;
        require!(f.name == declaration.name() && f.total && f.verified);
        let params = f
            .params
            .iter()
            .map(|&id| {
                let local = f.locals.get(id).ok_or("ordinary scalar parameter absent")?;
                require!(!local.mutable);
                ordinary_role(&local.ty)
            })
            .collect::<Result<Vec<_>, String>>()?;
        let calls = graph
            .calls()
            .iter()
            .filter(|s| s.kind == CallKind::PureToPure && s.caller == declaration.id())
            .map(|s| {
                narrow(
                    graph
                        .pure_function_index(s.callee)
                        .ok_or("ordinary nested target absent")?,
                )
            })
            .collect::<Result<Vec<_>, String>>()?;
        helpers.push(MixedPureFunction {
            global: narrow(declaration.id())?,
            mir_index: narrow(mir_index)?,
            params,
            result: ordinary_role(&f.ret)?,
            calls,
        });
    }
    // First actual image has a single ordinary pass-through wrapper
    // and one leaf. No guess about arguments from function names, or
    // claim of arbitrary nested ordinary call traces.
    require!(helpers.len() == 2);
    let entry = helpers
        .iter()
        .find(|h| h.mir_index == outer)
        .ok_or("ordinary entry missing")?;
    let [leaf_mir] = entry.calls.as_slice() else {
        return Err("expected one ordinary direct nested call".into());
    };
    let leaf = helpers
        .iter()
        .find(|h| h.mir_index == *leaf_mir)
        .ok_or("ordinary leaf missing")?;
    require!(leaf.calls.is_empty() && leaf.params == entry.params && leaf.result == entry.result);
    let wrapper = &graph.pure_program().functions[usize::from(outer)];
    let leaf_function = &graph.pure_program().functions[usize::from(*leaf_mir)];
    // Track value provenance, not local names. Ordinary lowering
    // materializes calls via fresh immutable scalar temporaries. Copies
    // are admitted only when source is initialized and exact typed local;
    // no mutation, arithmetic, literal substitution, or reinitialization.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Origin {
        Parameter(usize),
        LeafResult,
    }
    fn origin(
        wrapper: &rable_mir::Function,
        aliases: &BTreeMap<usize, Origin>,
        value: &rable_mir::Expr,
    ) -> Result<Origin, String> {
        let ExprKind::Local(id) = value.kind else {
            return Err("ordinary forwarding requires exact initialized local".into());
        };
        let local = wrapper
            .locals
            .get(id)
            .ok_or("ordinary forwarding local absent")?;
        require!(!local.mutable && local.ty == value.ty);
        ordinary_role(&local.ty)?;
        aliases
            .get(&id)
            .copied()
            .ok_or("ordinary forwarding local uninitialized".into())
    }
    let mut aliases = BTreeMap::new();
    for (index, &id) in wrapper.params.iter().enumerate() {
        let l = wrapper
            .locals
            .get(id)
            .ok_or("ordinary forwarding parameter absent")?;
        require!(!l.mutable);
        ordinary_role(&l.ty)?;
        require!(aliases.insert(id, Origin::Parameter(index)).is_none());
    }
    let mut block = wrapper.entry;
    let mut seen = std::collections::BTreeSet::new();
    let mut destination = None;
    loop {
        require!(seen.insert(block));
        let b = wrapper
            .blocks
            .get(block)
            .ok_or("ordinary wrapper block missing")?;
        for statement in &b.statements {
            match statement {
                Statement::Call {
                    dest,
                    function,
                    args,
                } => {
                    require!(
                        destination.is_none()
                            && *function == leaf_function.name
                            && args.len() == wrapper.params.len()
                    );
                    for (index, (arg, &formal)) in
                        args.iter().zip(&leaf_function.params).enumerate()
                    {
                        let formal = leaf_function
                            .locals
                            .get(formal)
                            .ok_or("ordinary leaf parameter absent")?;
                        require!(!formal.mutable && arg.ty == formal.ty);
                        require!(origin(wrapper, &aliases, arg)? == Origin::Parameter(index));
                    }
                    let local = wrapper
                        .locals
                        .get(*dest)
                        .ok_or("ordinary forwarding call destination absent")?;
                    require!(
                        !local.mutable
                            && local.ty == leaf_function.ret
                            && !aliases.contains_key(dest)
                    );
                    ordinary_role(&local.ty)?;
                    aliases.insert(*dest, Origin::LeafResult);
                    destination = Some(*dest);
                }
                Statement::Assign {
                    place: Place::Local(dest),
                    value,
                } => {
                    let local = wrapper
                        .locals
                        .get(*dest)
                        .ok_or("ordinary forwarding copy destination absent")?;
                    require!(!local.mutable && local.ty == value.ty && !aliases.contains_key(dest));
                    ordinary_role(&local.ty)?;
                    let copied = origin(wrapper, &aliases, value)?;
                    aliases.insert(*dest, copied);
                }
                Statement::Check { .. } => (), // verified, no scalar write
                _ => return Err("ordinary wrapper is not a direct scalar forwarding call".into()),
            }
        }
        match &b.terminator {
            Terminator::Goto(next) => block = *next,
            Terminator::Return(value) => {
                require!(
                    destination.is_some()
                        && value.ty == wrapper.ret
                        && origin(wrapper, &aliases, value)? == Origin::LeafResult
                );
                break;
            }
            _ => return Err("ordinary wrapper is not direct forwarding".into()),
        }
    }
    let leaf_index = *leaf_mir;
    helpers.sort_by_key(|h| h.mir_index);
    Ok((helpers, leaf_index))
}

fn validate_catalog(
    graph: &CanonicalProgram,
    actual: &CanonicalMixedResourcePlan,
) -> Result<Catalog, String> {
    let plan =
        lower_canonical(graph).map_err(|e| format!("canonical role plan rejected: {e:?}"))?;
    require!(std::ptr::eq(plan.source(), graph) && plan.frames().count() == 1);
    let frame = plan
        .frame(plan.entry())
        .ok_or("canonical resource entry missing")?;
    same!(actual.frame.function, narrow(frame.function)?);
    require!(
        frame.params.is_empty()
            && actual.frame.parameter_slots.is_empty()
            && frame.return_identity.is_none()
            && actual.frame.return_owner.is_none()
            && actual.frame.return_origin.is_none()
    );
    let rp::ResultMode::Scalar(result) = frame.result else {
        return Err("canonical mixed resource result must be scalar".into());
    };
    same!(
        actual.frame.result,
        ResourceGraphResult::Scalar(role(result))
    );
    let mut owners = Vec::new();
    let roles = frame
        .slots
        .iter()
        .enumerate()
        .map(|(i, slot)| {
            Ok(match *slot {
                ex::FrameSlot::Scalar { slot, ty, .. } => {
                    same!(slot.index(), i);
                    role(ty)
                }
                ex::FrameSlot::Owner { slot, .. } => {
                    same!(slot.index(), i);
                    owners.push(narrow(i)?);
                    Role::Owner
                }
                _ => return Err("first canonical mixed frame has no loan roles".into()),
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    same!(actual.frame.roles, roles);
    same!(usize::from(actual.frame.slot_words), roles.len());
    let [owner] = owners.as_slice() else {
        return Err("first canonical mixed observer binds exactly one owner slot".into());
    };
    let mut pure = None;
    let mut required_sites = Vec::new();
    let mut reserves = Vec::new();
    for (block, b) in frame.blocks.iter().enumerate() {
        for (instruction, op) in b.instructions.iter().enumerate() {
            let b = narrow(block)?;
            let i = narrow(instruction)?;
            let mut add = |primitive, slot: usize| -> Result<(), String> {
                required_sites.push((b, i, primitive, narrow(slot)?));
                Ok(())
            };
            match op {
                CanonicalInstruction::PureCall(p) => {
                    require!(pure.replace(p.clone()).is_none());
                    same!(
                        (p.site.caller, p.site.block, p.site.operation),
                        (frame.function, block, instruction)
                    );
                }
                CanonicalInstruction::Resource(op) => match *op {
                    ex::Instruction::Create { dest } => add(P::New, dest.index())?,
                    ex::Instruction::ReserveTo {
                        owner: ex::WriteAccess::Owned(owner),
                        capacity,
                        success,
                    } => {
                        add(P::Cap, owner.index())?;
                        if capacity != ex::ScalarOperand::U64(0) {
                            add(P::Grow, owner.index())?;
                            reserves.push((b, i, narrow(owner.index())?, narrow(success.index())?));
                        }
                    }
                    ex::Instruction::Push {
                        owner: ex::WriteAccess::Owned(owner),
                        ..
                    } => add(P::Push, owner.index())?,
                    ex::Instruction::Len {
                        owner: ex::ReadAccess::Owned(owner),
                        ..
                    } => add(P::Len, owner.index())?,
                    ex::Instruction::At {
                        owner: ex::ReadAccess::Owned(owner),
                        ..
                    } => add(P::Read, owner.index())?,
                    ex::Instruction::Retire { owner } => add(P::Release, owner.index())?,
                    ex::Instruction::Copy { .. }
                    | ex::Instruction::Binary { .. }
                    | ex::Instruction::Not { .. } => (),
                    _ => return Err("first canonical mixed operation not admitted".into()),
                },
            }
        }
    }
    let pure = pure.ok_or("canonical ordinary call absent")?;
    let p = &actual.pure;
    same!(p.callee_global, narrow(pure.site.callee)?);
    same!(
        (p.block, p.instruction),
        (narrow(pure.site.block)?, narrow(pure.site.operation)?)
    );
    same!(
        p.arguments,
        pure.args
            .iter()
            .map(|&o| argument(o))
            .collect::<Result<Vec<_>, _>>()?
    );
    same!(p.dest, narrow(pure.dest.index())?);
    same!(
        p.params,
        pure.params.iter().copied().map(role).collect::<Vec<_>>()
    );
    same!(p.result, role(pure.result));
    require!(p.result_store > p.offset);
    same!(
        actual.entry_mir,
        narrow(
            graph
                .pure_function_index(pure.site.callee)
                .ok_or("ordinary MIR id missing")?
        )?
    );
    let (helpers, leaf_mir) = function_catalog(graph, actual.entry_mir)?;
    let mut raw_helpers = actual.helpers.clone();
    raw_helpers.sort_by_key(|h| h.mir_index);
    same!(raw_helpers, helpers);

    let mut seen_offsets = std::collections::BTreeSet::new();
    require!(seen_offsets.insert(p.offset) && seen_offsets.insert(p.result_store));
    // Compare every primitive source role, not just aggregate operation counts.
    for site in &actual.frame.calls {
        let ResourceGraphTarget::Primitive(primitive) = site.target else {
            return Err(
                "mixed resource call unexpectedly has an ordinary/resource function target".into(),
            );
        };
        require!(
            seen_offsets.insert(site.offset)
                && site.arguments.is_empty()
                && site.owner_result.is_none()
        );
        let owner = site.owner.ok_or("captured resource owner role absent")?;
        let index = required_sites
            .iter()
            .position(|&s| s == (site.block, site.instruction, primitive, owner))
            .ok_or("captured primitive site differs from canonical role")?;
        required_sites.remove(index);
    }
    require!(required_sites.is_empty());
    let mut seen_reserves = std::collections::BTreeSet::new();
    for site in &actual.reserves {
        require!(seen_reserves.insert(site.offset));
        require!(actual.frame.calls.iter().any(|s| s.offset == site.offset
            && s.target == ResourceGraphTarget::Primitive(P::Grow)
            && s.owner == Some(site.owner)
            && s.block == site.block
            && s.instruction == site.instruction));
        let index = reserves
            .iter()
            .position(|&r| r == (site.block, site.instruction, site.owner, site.success))
            .ok_or("captured missing reserve role differs")?;
        reserves.remove(index);
    }
    require!(reserves.is_empty());
    Ok(Catalog {
        source: frame.clone(),
        pure,
        owner: *owner,
        leaf_mir,
    })
}

fn eval_leaf(graph: &CanonicalProgram, leaf: u16, args: &[Value]) -> Result<u64, String> {
    use rable_semantics::{Outcome, Value as V, execute};
    let f = graph
        .pure_program()
        .functions
        .get(usize::from(leaf))
        .ok_or("ordinary leaf absent")?;
    let values = args
        .iter()
        .map(|v| {
            Ok(match *v {
                Value::U8(n) => V::U8(n),
                Value::U64(n) => V::U64(n),
                Value::Bool(b) => V::Bool(b),
                _ => return Err("ordinary unit argument".into()),
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    match execute(graph.pure_program(), &f.name, &values, 65_536) {
        Outcome::Returned(V::U8(n)) => Ok(u64::from(n)),
        Outcome::Returned(V::U64(n)) => Ok(n),
        Outcome::Returned(V::Bool(b)) => Ok(u64::from(b)),
        e => Err(format!(
            "ordinary nested reference did not return scalar: {e:?}"
        )),
    }
}

fn ordinary(
    graph: &CanonicalProgram,
    catalog: &Catalog,
    plan: &CanonicalMixedResourcePlan,
    source: &source::OrdinaryCallEvent,
    reads: &[StorageReadEvent],
    p: &Projection<Identity>,
    actual: &MixedPureCallObservation,
) -> Result<(), String> {
    same!(source.site, catalog.pure.site);
    same!(source.dest, catalog.pure.dest.index());
    let active = p
        .stack
        .last()
        .ok_or("ordinary source call outside resource activation")?;
    same!(
        (source.activation, source.site.caller),
        (active.activation, usize::from(active.function))
    );
    // Fixed first mixed scope obtains its ordinary argument from the
    // immediately preceding owned Len, not a literal guessed from exit code.
    let [ex::ScalarOperand::Slot(input)] = catalog.pure.args.as_slice() else {
        return Err("ordinary operand is not exact Len destination".into());
    };
    let mut matching = reads
        .iter()
        .filter(|r| r.legacy_events_before == source.legacy_events_before);
    let read = matching
        .next()
        .ok_or("source ordinary call lacks completed Len")?;
    require!(matching.next().is_none());
    let Some(CanonicalInstruction::Resource(ex::Instruction::Len {
        owner: ex::ReadAccess::Owned(owner),
        dest,
    })) = catalog
        .source
        .blocks
        .get(read.site.block)
        .and_then(|b| b.instructions.get(read.site.instruction))
    else {
        return Err("ordinary input source Len role absent".into());
    };
    same!(read.site.block, source.site.block);
    same!(
        read.site.instruction.checked_add(1),
        Some(source.site.operation)
    );
    same!(read.site.function, source.site.caller);
    same!(read.site.activation, source.activation);
    same!(read.role, StorageReadRole::Owned);
    same!(
        (owner.index(), dest.index()),
        (read.site.owner, read.site.dest)
    );
    same!(*dest, *input);
    same!(read.site.owner, usize::from(catalog.owner));
    let StorageRead::Len { result } = read.operation else {
        return Err("ordinary operand is not Len".into());
    };
    same!(source.arguments, [Value::U64(result)]);
    same!(result, read.owner.bytes.len() as u64);
    let id = source_check(p, &read.owner)?;
    let live = source
        .live
        .iter()
        .map(|s| source_snap(p, s))
        .collect::<Result<Vec<_>, _>>()?;
    same!(live, p.current());
    same!(actual.event_index, p.events.len());
    same!(
        (
            actual.activation,
            actual.caller,
            actual.callee_global,
            actual.block,
            actual.instruction,
            actual.offset
        ),
        (
            source.activation,
            narrow(source.site.caller)?,
            narrow(source.site.callee)?,
            narrow(source.site.block)?,
            narrow(source.site.operation)?,
            plan.pure.offset
        )
    );
    same!(
        actual.arguments,
        source
            .arguments
            .iter()
            .map(|&v| word(v))
            .collect::<Result<Vec<_>, _>>()?
    );
    same!(
        (
            actual.status,
            actual.result,
            actual.dest,
            actual.result_store
        ),
        (
            0,
            word(source.result)?,
            narrow(source.dest)?,
            plan.pure.result_store
        )
    );
    same!(actual.before, live);
    same!(actual.after, live);
    same!(actual.owners_before, [(catalog.owner, id)]);
    same!(actual.owners_after, actual.owners_before);
    require!(actual.instructions > 0 && source.ordinary_fuel_used > 0);

    // Independent typed interpreter for the actual leaf. The wrapper was
    // proved above to call it once with the exact forwarding arguments.
    let leaf_result = eval_leaf(graph, catalog.leaf_mir, &source.arguments)?;
    same!(leaf_result, word(source.result)?);
    let leaf = plan
        .helpers
        .iter()
        .find(|h| h.mir_index == catalog.leaf_mir)
        .ok_or("ordinary leaf identity missing")?;
    let expected = [
        MixedPureNestedObservation {
            global: leaf.global,
            mir_index: leaf.mir_index,
            caller_mir: Some(plan.entry_mir),
            arguments: actual.arguments.clone(),
            result: leaf_result,
        },
        MixedPureNestedObservation {
            global: plan.pure.callee_global,
            mir_index: plan.entry_mir,
            caller_mir: None,
            arguments: actual.arguments.clone(),
            result: word(source.result)?,
        },
    ];
    same!(actual.nested, expected);
    Ok(())
}

pub(crate) fn compare_canonical_mixed_history(
    proof: &VerifiedCanonicalResource<'_, '_>,
    plan: &CanonicalMixedResourcePlan,
    history: &CanonicalAllocationHistory,
    actual: &CanonicalMixedResourceRun,
) -> Result<(), String> {
    require!(std::ptr::eq(proof.graph(), proof.pure().graph()));
    require!(proof.histories().iter().any(|h| std::ptr::eq(h, history)));
    let graph = proof.graph();
    let catalog = validate_catalog(graph, plan)?;
    let observation = history.observation();
    let (actual_pure, actual_events, actual_retired, consumed) = match actual {
        CanonicalMixedResourceRun::Complete(a) => (
            &a.pure,
            &a.resource.events,
            &a.resource.retired,
            a.resource.allocations_consumed,
        ),
        CanonicalMixedResourceRun::MissingResponse(a) => {
            (&a.pure, &a.events, &a.retired, a.allocations_consumed)
        }
    };
    same!(consumed, observation.resource.report.reserves_consumed);
    same!(consumed, history.responses().len());
    require!(
        observation.ordinary_calls.len() <= 1
            && actual_pure.is_none() == observation.ordinary_calls.is_empty()
    );
    let mut calls = observation.ordinary_calls.iter().peekable();
    let mut p = source_projection_with(
        |id| graph.resource_function(id),
        &observation.resource,
        |at, p| {
            if let Some(call) = calls.next_if(|c| c.legacy_events_before == at) {
                ordinary(
                    graph,
                    &catalog,
                    plan,
                    call,
                    &observation.resource.reads,
                    p,
                    actual_pure.as_ref().ok_or("ordinary observation missing")?,
                )?;
            }
            Ok(())
        },
    )?;
    require!(calls.next().is_none());
    same!(actual_retired, &p.retired);
    match (observation.resource.report.completion, actual) {
        (source::Completion::Returned(result), CanonicalMixedResourceRun::Complete(a)) => {
            require!(
                p.stack.is_empty()
                    && p.live.is_empty()
                    && observation.resource.report.live.is_empty()
                    && observation.missing_reserve.is_none()
            );
            same!(a.resource.unused_allocations, 0);
            let result = word(result)?;
            require!(result <= u64::from(u8::MAX));
            same!(a.resource.elf.exit_arg, result);
            same!(a.resource.elf.exit, result as u8);
        }
        (
            source::Completion::Incomplete(source::Incomplete::MissingReserveResponse),
            CanonicalMixedResourceRun::MissingResponse(a),
        ) => {
            let boundary = observation
                .missing_reserve
                .as_ref()
                .ok_or("source missing reserve absent")?;
            let active = p
                .stack
                .last()
                .ok_or("missing response outside resource activation")?;
            same!(
                (boundary.activation, boundary.function),
                (active.activation, usize::from(active.function))
            );
            let Some(CanonicalInstruction::Resource(ex::Instruction::ReserveTo {
                owner: ex::WriteAccess::Owned(owner),
                capacity: ex::ScalarOperand::U64(target),
                success,
            })) = catalog
                .source
                .blocks
                .get(boundary.block)
                .and_then(|b| b.instructions.get(boundary.instruction))
            else {
                return Err("missing response not exact supported positive reserve".into());
            };
            same!(
                (owner.index(), success.index(), *target),
                (boundary.owner, boundary.success, boundary.target)
            );
            require!(boundary.target > boundary.before.capacity);
            let expected = plan
                .reserves
                .iter()
                .filter(|site| {
                    (usize::from(site.block), usize::from(site.instruction))
                        == (boundary.block, boundary.instruction)
                })
                .collect::<Vec<_>>();
            let [expected] = expected.as_slice() else {
                return Err("missing capture not unique".into());
            };
            same!(&a.site, *expected);
            same!(
                (
                    usize::from(a.site.owner),
                    usize::from(a.site.success),
                    a.target
                ),
                (boundary.owner, boundary.success, boundary.target)
            );
            let id = source_check(&p, &boundary.before)?;
            same!(a.owner, id);
            let expected_live = observation
                .resource
                .report
                .live
                .iter()
                .map(|s| source_snap(&p, s))
                .collect::<Result<Vec<_>, _>>()?;
            same!(expected_live, p.current());
            same!(a.state, expected_live);
            same!(a.owners, [(catalog.owner, id)]);
            // At a missing positive allocation the decoded caller has read
            // capacity, but has not entered the actual Grow or updated state.
            p.primitive(
                P::Cap,
                id,
                None,
                boundary.before.capacity as i64,
                p.current(),
            );
        }
        _ => return Err("source/decoded mixed completion kind differs".into()),
    }
    same_events("canonical mixed decoded/source", actual_events, &p.events)
}
#[cfg(test)]
mod tests {
    use super::*;
    use rable_semantics::{
        CanonicalMixedMissingResponse, CanonicalMixedResourceObservation, ElfObservation,
        MixedPureCallSite, ResourceGraphFrame, ResourceGraphObservation, ResourceGraphSite,
    };
    // Hand-authored decoded-observation stand-ins for rejection tests only.
    // The true actual image replay is a separate retained-image gate.
    fn synthetic_plan(graph: &CanonicalProgram) -> CanonicalMixedResourcePlan {
        let f = graph.resource_function(graph.entry_id()).unwrap();
        let roles = f
            .locals
            .iter()
            .map(|l| match l.kind {
                rp::LocalKind::Owner => Role::Owner,
                rp::LocalKind::Scalar(t) => role(t),
                _ => panic!("unsupported fixed fixture role"),
            })
            .collect::<Vec<_>>();
        let mut calls = Vec::new();
        let mut reserves = Vec::new();
        let mut pure = None;
        for (block, b) in f.blocks.iter().enumerate() {
            for (instruction, op) in b.ops.iter().enumerate() {
                let b = block as u16;
                let i = instruction as u16;
                let mut site = |primitive, owner: usize| {
                    let offset = 10 + 16 * calls.len() as u32;
                    calls.push(ResourceGraphSite {
                        offset,
                        target: ResourceGraphTarget::Primitive(primitive),
                        owner: Some(owner as u16),
                        block: b,
                        instruction: i,
                        arguments: vec![],
                        owner_result: None,
                    });
                    offset
                };
                match op {
                    rp::ResourceOp::Empty { owner } => {
                        site(P::New, *owner);
                    }
                    rp::ResourceOp::ReserveTo {
                        owner,
                        capacity: rp::Operand::U64(1),
                        success,
                    } => {
                        site(P::Cap, *owner);
                        let offset = site(P::Grow, *owner);
                        reserves.push(MixedReserveSite {
                            offset,
                            block: b,
                            instruction: i,
                            owner: *owner as u16,
                            success: *success as u16,
                        });
                    }
                    rp::ResourceOp::Push { owner, .. } => {
                        site(P::Push, *owner);
                    }
                    rp::ResourceOp::Len { owner, .. } => {
                        site(P::Len, *owner);
                    }
                    rp::ResourceOp::Drop { owner } => {
                        site(P::Release, *owner);
                    }
                    rp::ResourceOp::Call {
                        callee: 2,
                        args,
                        dest: call_dest,
                    } => {
                        let rp::CallDest::Scalar(dest) = *call_dest else {
                            panic!()
                        };
                        let [rp::CallArg::Scalar(rp::Operand::Local(input))] = args.as_slice()
                        else {
                            panic!()
                        };
                        pure = Some(MixedPureCallSite {
                            offset: 500,
                            callee_global: 2,
                            block: b,
                            instruction: i,
                            arguments: vec![ResourceFixtureArgument::ScalarSlot(*input as u16)],
                            dest: dest as u16,
                            params: vec![Role::U64],
                            result: Role::U64,
                            result_store: 550,
                        });
                    }
                    _ => (),
                }
            }
        }
        assert_eq!(reserves.len(), 1);
        assert!(
            calls
                .iter()
                .any(|s| s.target == ResourceGraphTarget::Primitive(P::Len))
        );
        CanonicalMixedResourcePlan {
            frame: ResourceGraphFrame {
                function: 1,
                frame_size: 128,
                slot_offset: 0,
                slot_words: roles.len() as u16,
                roles,
                calls,
                parameter_slots: vec![],
                result: ResourceGraphResult::Scalar(Role::U64),
                return_owner: None,
                return_origin: None,
            },
            pure: pure.unwrap(),
            entry_mir: 1,
            helpers: vec![
                MixedPureFunction {
                    global: 0,
                    mir_index: 0,
                    params: vec![Role::U64],
                    result: Role::U64,
                    calls: vec![],
                },
                MixedPureFunction {
                    global: 2,
                    mir_index: 1,
                    params: vec![Role::U64],
                    result: Role::U64,
                    calls: vec![0],
                },
            ],
            reserves,
        }
    }

    fn snapshot(capacity: u64, bytes: &[u8]) -> Vec<Snapshot> {
        vec![Snapshot {
            id: 1,
            capacity,
            bytes: bytes.to_vec(),
        }]
    }
    fn primitive(
        operation: P,
        argument: Option<u64>,
        result: i64,
        before: Vec<Snapshot>,
        after: Vec<Snapshot>,
    ) -> MachineEvent {
        MachineEvent::Primitive {
            operation,
            owner: 1,
            argument,
            result,
            before,
            after,
        }
    }
    fn prefix() -> Vec<MachineEvent> {
        vec![
            MachineEvent::Enter {
                activation: 0,
                function: 1,
                arguments: vec![],
                state: vec![],
            },
            primitive(P::New, Some(0), 1, vec![], snapshot(0, &[])),
            primitive(P::Cap, None, 0, snapshot(0, &[]), snapshot(0, &[])),
        ]
    }
    fn synthetic_complete(plan: &CanonicalMixedResourcePlan) -> CanonicalMixedResourceRun {
        let mut events = prefix();
        events.extend([
            primitive(P::Grow, Some(1), 0, snapshot(0, &[]), snapshot(1, &[])),
            primitive(P::Push, Some(42), 0, snapshot(1, &[]), snapshot(1, &[42])),
            primitive(P::Len, None, 1, snapshot(1, &[42]), snapshot(1, &[42])),
            primitive(P::Release, None, 0, snapshot(1, &[42]), vec![]),
            MachineEvent::Return {
                activation: 0,
                function: 1,
                result: Word::Scalar(73),
                state: vec![],
            },
        ]);
        let owner = plan.reserves[0].owner;
        CanonicalMixedResourceRun::Complete(CanonicalMixedResourceObservation {
            resource: ResourceGraphObservation {
                elf: ElfObservation {
                    exit: 73,
                    exit_arg: 73,
                    instructions: 100,
                },
                events,
                allocations_consumed: 1,
                unused_allocations: 0,
                retired: vec![1],
            },
            pure: Some(MixedPureCallObservation {
                event_index: 6,
                activation: 0,
                caller: 1,
                callee_global: 2,
                block: plan.pure.block,
                instruction: plan.pure.instruction,
                offset: plan.pure.offset,
                arguments: vec![1],
                status: 0,
                result: 73,
                dest: plan.pure.dest,
                result_store: plan.pure.result_store,
                before: snapshot(1, &[42]),
                after: snapshot(1, &[42]),
                owners_before: vec![(owner, 1)],
                owners_after: vec![(owner, 1)],
                nested: vec![
                    MixedPureNestedObservation {
                        global: 0,
                        mir_index: 0,
                        caller_mir: Some(1),
                        arguments: vec![1],
                        result: 73,
                    },
                    MixedPureNestedObservation {
                        global: 2,
                        mir_index: 1,
                        caller_mir: None,
                        arguments: vec![1],
                        result: 73,
                    },
                ],
                instructions: 10,
            }),
        })
    }

    #[test]
    fn synthetic_complete_literal_observation_and_tampered_pure_roles_rejected() {
        let graph =
            rable_mir::canonical_program::lower_source(crate::canonical_mixed_native::MIXED_SOURCE)
                .unwrap();
        let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
        let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
        let plan = synthetic_plan(&graph);
        let history = proof
            .histories()
            .iter()
            .find(|h| h.responses() == [R::Available])
            .unwrap();
        let exact = synthetic_complete(&plan);
        let compare = crate::closed_resource_fixture::graph::compare_canonical_mixed_history;
        compare(&proof, &plan, history, &exact).unwrap();
        for change in 0..10 {
            let mut bad = exact.clone();
            let CanonicalMixedResourceRun::Complete(a) = &mut bad else {
                panic!()
            };
            let call = a.pure.as_mut().unwrap();
            match change {
                0 => call.result = 72,
                1 => call.block = call.block.wrapping_add(1),
                2 => call.arguments[0] = 2,
                3 => call.status = 1,
                4 => call.dest = call.dest.wrapping_add(1),
                5 => call.after[0].bytes[0] = 41,
                6 => call.owners_before[0].1 = 2,
                7 => call.event_index -= 1,
                8 => call.nested[0].result = 72,
                9 => call.activation = 1,
                _ => unreachable!(),
            }
            assert!(
                compare(&proof, &plan, history, &bad).is_err(),
                "change {change}"
            );
        }
        // Denied growth closes the source before ordinary execution; a
        // fabricated ordinary event here must not be accepted.
        let denied = proof
            .histories()
            .iter()
            .find(|h| h.responses() == [R::Denied])
            .unwrap();
        let mut events = prefix();
        events.extend([
            primitive(P::Grow, Some(1), -7, snapshot(0, &[]), snapshot(0, &[])),
            primitive(P::Release, None, 0, snapshot(0, &[]), vec![]),
            MachineEvent::Return {
                activation: 0,
                function: 1,
                result: Word::Scalar(0),
                state: vec![],
            },
        ]);
        let actual = CanonicalMixedResourceRun::Complete(CanonicalMixedResourceObservation {
            resource: ResourceGraphObservation {
                elf: ElfObservation {
                    exit: 0,
                    exit_arg: 0,
                    instructions: 100,
                },
                events,
                allocations_consumed: 1,
                unused_allocations: 0,
                retired: vec![1],
            },
            pure: None,
        });
        compare(&proof, &plan, denied, &actual).unwrap();
        let clone = history.clone();
        assert!(compare(&proof, &plan, &clone, &exact).is_err());
    }

    #[test]
    fn synthetic_missing_prefix_and_exact_reserve_site_tamper_rejected() {
        let graph =
            rable_mir::canonical_program::lower_source(crate::canonical_mixed_native::MIXED_SOURCE)
                .unwrap();
        let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
        let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
        let plan = synthetic_plan(&graph);
        let history = proof
            .histories()
            .iter()
            .find(|h| h.responses().is_empty())
            .unwrap();
        let exact = CanonicalMixedResourceRun::MissingResponse(CanonicalMixedMissingResponse {
            events: prefix(),
            pure: None,
            allocations_consumed: 0,
            retired: vec![],
            site: plan.reserves[0],
            owner: 1,
            target: 1,
            state: snapshot(0, &[]),
            owners: vec![(plan.reserves[0].owner, 1)],
        });
        compare_canonical_mixed_history(&proof, &plan, history, &exact).unwrap();
        for change in 0..7 {
            let mut bad = exact.clone();
            let CanonicalMixedResourceRun::MissingResponse(a) = &mut bad else {
                panic!()
            };
            match change {
                0 => a.site.success = a.site.success.wrapping_add(1),
                1 => a.site.instruction = a.site.instruction.wrapping_add(1),
                2 => a.owner = 2,
                3 => a.target = 2,
                4 => {
                    a.events.pop().unwrap();
                }
                5 => a.state[0].capacity = 1,
                6 => a.allocations_consumed = 1,
                _ => unreachable!(),
            }
            assert!(
                compare_canonical_mixed_history(&proof, &plan, history, &bad).is_err(),
                "change {change}"
            );
        }
        let mut bad_plan = plan.clone();
        bad_plan.reserves[0].success = 0;
        assert!(compare_canonical_mixed_history(&proof, &bad_plan, history, &exact).is_err());
    }
}

#[test]
fn forwarding_catalog_only_admits_initialized_exact_immutable_scalar_copies() {
    let source = crate::canonical_mixed_native::MIXED_SOURCE;
    let copied = source.replace(
        "return rate(n);",
        "let x:u64=n; let y:u64=x; return rate(y);",
    );
    assert_ne!(copied, source);
    let graph = rable_mir::canonical_program::lower_source(&copied).unwrap();
    function_catalog(&graph, 1).unwrap();
    for changed in [
        source.replace("return rate(n);", "return rate(0);"),
        source.replace("return rate(n);", "return rate(n+1);"),
        source.replace("return rate(n);", "return rate(n)+1;"),
        source.replace("return rate(n);", "let mut x:u64=n; return rate(x);"),
    ] {
        assert_ne!(changed, source);
        let graph = rable_mir::canonical_program::lower_source(&changed).unwrap();
        assert!(function_catalog(&graph, 1).is_err());
    }
}
