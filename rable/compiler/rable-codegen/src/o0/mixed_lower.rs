//! Exact first canonical resource-to-ordinary O0 source plan. The
//! original closed proof, canonical roles and all finite observations
//! remain authoritative. No fabricated resource program or byte-graph
//! projection, object emission, image execution, or public route.
use super::asm::{FrameLayout, StackSlot};
use rable_logic::{ClosedResourcePrimitive as P, canonical_resource::VerifiedCanonicalResource};
use rable_mir::{
    canonical_program::CallKind,
    resource_execution::{self as ex, CanonicalFramePlan, CanonicalInstruction as I, PureCallPlan},
    resource_program as rp,
};
use rable_semantics::{
    byte_vec::Value,
    resource_reference::{Completion, Incomplete, ReserveResponse, StorageRead, StorageReadRole},
};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
fn err(why: &str) -> String {
    format!("private mixed O0 source plan: {why}")
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct PrimitiveSite {
    pub(super) block: usize,
    pub(super) operation: usize,
    pub(super) primitive: P,
    pub(super) owner: Option<usize>,
}
#[derive(Debug)]
pub(super) struct MixedPlan<'r, 'p, 'g> {
    proof: &'r VerifiedCanonicalResource<'p, 'g>,
    frame: CanonicalFramePlan,
    source: &'r rp::ResourceFunction,
    layout: FrameLayout,
    order: Vec<usize>,
    sites: Vec<PrimitiveSite>,
    pure: PureCallPlan,
}
impl<'r, 'p, 'g> MixedPlan<'r, 'p, 'g> {
    pub(super) fn proof(&self) -> &'r VerifiedCanonicalResource<'p, 'g> {
        self.proof
    }
    pub(super) fn frame(&self) -> &CanonicalFramePlan {
        &self.frame
    }
    pub(super) fn source(&self) -> &'r rp::ResourceFunction {
        self.source
    }
    pub(super) fn layout(&self) -> FrameLayout {
        self.layout
    }
    pub(super) fn order(&self) -> &[usize] {
        &self.order
    }
    pub(super) fn pure(&self) -> &PureCallPlan {
        &self.pure
    }
    pub(super) fn primitive_sites(&self) -> &[PrimitiveSite] {
        &self.sites
    }
    pub(super) fn role(&self, local: usize) -> R<StackSlot> {
        if local >= self.frame.slots.len() {
            return Err(err("local outside canonical role frame"));
        }
        self.layout
            .slot(self.frame.slots.len() - local)
            .map_err(|why| format!("{why:?}"))
    }
    pub(super) fn scratch(&self) -> StackSlot {
        self.layout.slot(0).expect("validated scratch geometry")
    }
    pub(super) fn observer_offset(&self, local: usize) -> R<i32> {
        Ok(self.role(local)?.displacement())
    }
    /// Existing resource observer base relative to bottom of frame.
    pub(super) fn role_offset(&self) -> R<u32> {
        let bytes =
            u32::try_from(self.layout.slot_count() * 8).map_err(|_| err("frame overflow"))?;
        self.layout
            .frame_bytes()
            .checked_sub(bytes)
            .ok_or_else(|| err("role base underflow"))
    }
}
fn successors(exit: &ex::Exit) -> Vec<usize> {
    match exit {
        ex::Exit::Goto(n) => vec![*n],
        ex::Exit::Branch {
            then_block,
            else_block,
            ..
        } if then_block == else_block => vec![*then_block],
        ex::Exit::Branch {
            then_block,
            else_block,
            ..
        } => vec![*then_block, *else_block],
        ex::Exit::Close(_) => vec![],
    }
}
fn order(frame: &CanonicalFramePlan) -> R<Vec<usize>> {
    fn visit(
        frame: &CanonicalFramePlan,
        block: usize,
        state: &mut [u8],
        post: &mut Vec<usize>,
    ) -> R<()> {
        let status = *state
            .get(block)
            .ok_or_else(|| err("edge outside original frame"))?;
        if status == 1 {
            return Err(err("fixed mixed CFG is not acyclic"));
        }
        if status == 2 {
            return Ok(());
        }
        state[block] = 1;
        for next in successors(&frame.blocks[block].exit) {
            visit(frame, next, state, post)?;
        }
        state[block] = 2;
        post.push(block);
        Ok(())
    }
    let mut state = vec![0; frame.blocks.len()];
    let mut post = vec![];
    visit(frame, frame.entry, &mut state, &mut post)?;
    post.reverse();
    Ok(post)
}
fn local_id(slot: ex::FrameSlot) -> usize {
    match slot {
        ex::FrameSlot::Scalar { slot, .. } => slot.index(),
        ex::FrameSlot::Owner { slot, .. } => slot.index(),
        ex::FrameSlot::Shared(slot) => slot.index(),
        ex::FrameSlot::Exclusive(slot) => slot.index(),
    }
}
fn scalar(frame: &CanonicalFramePlan, local: usize) -> R<rp::ScalarType> {
    match frame.slots.get(local) {
        Some(ex::FrameSlot::Scalar { slot, ty, .. }) if slot.index() == local => Ok(*ty),
        _ => Err(err("scalar local has different source role")),
    }
}
fn owner(frame: &CanonicalFramePlan, local: usize, write: bool) -> R<()> {
    match frame.slots.get(local) {
        Some(ex::FrameSlot::Owner { slot, mutable })
            if slot.index() == local && (!write || *mutable) =>
        {
            Ok(())
        }
        _ => Err(err("owner local has different source role")),
    }
}
fn operand(frame: &CanonicalFramePlan, value: ex::ScalarOperand) -> R<rp::ScalarType> {
    Ok(match value {
        ex::ScalarOperand::Slot(s) => scalar(frame, s.index())?,
        ex::ScalarOperand::U64(_) => rp::ScalarType::U64,
        ex::ScalarOperand::U8(_) => rp::ScalarType::U8,
        ex::ScalarOperand::Bool(_) => rp::ScalarType::Bool,
    })
}
fn source_operand(value: ex::ScalarOperand) -> rp::Operand {
    match value {
        ex::ScalarOperand::Slot(s) => rp::Operand::Local(s.index()),
        ex::ScalarOperand::U64(v) => rp::Operand::U64(v),
        ex::ScalarOperand::U8(v) => rp::Operand::U8(v),
        ex::ScalarOperand::Bool(v) => rp::Operand::Bool(v),
    }
}
fn permits(frame: &CanonicalFramePlan, op: &ex::Instruction) -> R<Vec<(P, usize)>> {
    use rp::ScalarType as T;
    let sites = match *op {
        ex::Instruction::Copy { dest, value }
            if scalar(frame, dest.index())? == operand(frame, value)? =>
        {
            vec![]
        }
        ex::Instruction::Not { dest, value }
            if scalar(frame, dest.index())? == T::Bool && operand(frame, value)? == T::Bool =>
        {
            vec![]
        }
        ex::Instruction::Create { dest } => {
            owner(frame, dest.index(), false)?;
            vec![(P::NewEmpty, dest.index())]
        }
        ex::Instruction::ReserveTo {
            owner: ex::WriteAccess::Owned(o),
            capacity: ex::ScalarOperand::U64(1),
            success,
        } if scalar(frame, success.index())? == T::Bool => {
            owner(frame, o.index(), true)?;
            vec![(P::Capacity, o.index()), (P::Grow, o.index())]
        }
        ex::Instruction::Push {
            owner: ex::WriteAccess::Owned(o),
            byte,
            success,
        } if operand(frame, byte)? == T::U8 && scalar(frame, success.index())? == T::Bool => {
            owner(frame, o.index(), true)?;
            vec![(P::Push, o.index())]
        }
        ex::Instruction::Len {
            owner: ex::ReadAccess::Owned(o),
            dest,
        } if scalar(frame, dest.index())? == T::U64 => {
            owner(frame, o.index(), false)?;
            vec![(P::Len, o.index())]
        }
        ex::Instruction::Retire { owner: o } => {
            owner(frame, o.index(), false)?;
            vec![(P::Release, o.index())]
        }
        _ => return Err(err("stored operation outside fixed mixed subset")),
    };
    Ok(sites)
}
fn fixed_histories(
    proof: &VerifiedCanonicalResource<'_, '_>,
    frame: &CanonicalFramePlan,
    pure: &PureCallPlan,
) -> R<()> {
    let [ex::ScalarOperand::Slot(input)] = pure.args.as_slice() else {
        return Err(err("actual pure argument is not original scalar local"));
    };
    if proof.histories().len() != 3
        || proof.complete_histories() != 2
        || proof.shorter_histories() != 1
    {
        return Err(err("exact three finite histories required"));
    }
    for (response, expected) in [
        (
            vec![],
            Completion::Incomplete(Incomplete::MissingReserveResponse),
        ),
        (
            vec![ReserveResponse::Available],
            Completion::Returned(Value::U64(73)),
        ),
        (
            vec![ReserveResponse::Denied],
            Completion::Returned(Value::U64(0)),
        ),
    ] {
        let mut histories = proof
            .histories()
            .iter()
            .filter(|h| h.responses() == response);
        let observation = histories
            .next()
            .ok_or_else(|| err("missing exact history"))?
            .observation();
        let report = &observation.resource.report;
        if histories.next().is_some()
            || report.completion != expected
            || report.reserves_consumed != response.len()
        {
            return Err(err("history response/result mismatch"));
        }
        match expected {
            Completion::Returned(Value::U64(73)) => {
                let [call] = observation.ordinary_calls.as_slice() else {
                    return Err(err("one actual call required on success"));
                };
                let [live] = call.live.as_slice() else {
                    return Err(err("ordinary helper must preserve one live owner"));
                };
                let [read] = observation.resource.reads.as_slice() else {
                    return Err(err("one actual prior Len required"));
                };
                let Some(I::Resource(ex::Instruction::Len {
                    owner: ex::ReadAccess::Owned(o),
                    dest,
                })) = frame
                    .blocks
                    .get(read.site.block)
                    .and_then(|b| b.instructions.get(read.site.instruction))
                else {
                    return Err(err("Len source site differs"));
                };
                if call.site != pure.site
                    || call.dest != pure.dest.index()
                    || call.arguments != [Value::U64(1)]
                    || call.result != Value::U64(73)
                    || call.ordinary_fuel_used == 0
                    || live.capacity != 1
                    || live.bytes != [42]
                    || read.site.function != frame.function
                    || read.site.dest != input.index()
                    || *dest != *input
                    || read.site.owner != o.index()
                    || read.role != StorageReadRole::Owned
                    || read.site.activation != call.activation
                    || read.owner != *live
                    || read.legacy_events_before != call.legacy_events_before
                    || read.operation != (StorageRead::Len { result: 1 })
                    || !report.live.is_empty()
                    || observation.missing_reserve.is_some()
                {
                    return Err(err("exact source call, Len and live owner snapshot differ"));
                }
            }
            Completion::Returned(Value::U64(0)) => {
                if !observation.ordinary_calls.is_empty()
                    || !report.live.is_empty()
                    || observation.missing_reserve.is_some()
                {
                    return Err(err("denial must not call helper or leave owner"));
                }
            }
            Completion::Incomplete(Incomplete::MissingReserveResponse) => {
                let m = observation
                    .missing_reserve
                    .as_ref()
                    .ok_or_else(|| err("missing reserve boundary evidence"))?;
                let Some(I::Resource(ex::Instruction::ReserveTo {
                    owner: ex::WriteAccess::Owned(o),
                    capacity: ex::ScalarOperand::U64(target),
                    success,
                })) = frame
                    .blocks
                    .get(m.block)
                    .and_then(|b| b.instructions.get(m.instruction))
                else {
                    return Err(err("missing response source reserve differs"));
                };
                if m.function != frame.function
                    || m.owner != o.index()
                    || m.success != success.index()
                    || m.target != *target
                    || *target != 1
                    || m.before.capacity != 0
                    || !m.before.bytes.is_empty()
                    || report.live != [m.before.clone()]
                    || !observation.ordinary_calls.is_empty()
                {
                    return Err(err("incomplete exact boundary owner snapshot differs"));
                }
            }
            _ => return Err(err("unsupported completion")),
        }
    }
    Ok(())
}
fn check_flow(frame: &CanonicalFramePlan, order: &[usize]) -> R<()> {
    fn live(state: &[bool], id: usize) -> R<()> {
        if state.get(id) == Some(&true) {
            Ok(())
        } else {
            Err(err("read of vacant/uninitialized exact role"))
        }
    }
    fn value(state: &[bool], v: ex::ScalarOperand) -> R<()> {
        if let ex::ScalarOperand::Slot(s) = v {
            live(state, s.index())?;
        }
        Ok(())
    }
    let mut incoming = BTreeMap::from([(frame.entry, vec![false; frame.slots.len()])]);
    for &id in order {
        let mut state = incoming
            .remove(&id)
            .ok_or_else(|| err("live block missing source predecessor state"))?;
        let block = &frame.blocks[id];
        for i in &block.instructions {
            match i {
                I::PureCall(p) => {
                    for &arg in &p.args {
                        value(&state, arg)?;
                    }
                    // Ordinary scalar calls cannot consume or alias an owner;
                    // retain every owning bit unchanged.
                    state[p.dest.index()] = true;
                }
                I::Resource(i) => match *i {
                    ex::Instruction::Copy { dest, value: v }
                    | ex::Instruction::Not { dest, value: v } => {
                        value(&state, v)?;
                        state[dest.index()] = true;
                    }
                    ex::Instruction::Create { dest } => {
                        if state[dest.index()] {
                            return Err(err("Create into live owner"));
                        }
                        state[dest.index()] = true;
                    }
                    ex::Instruction::ReserveTo {
                        owner: ex::WriteAccess::Owned(o),
                        capacity,
                        success,
                    } => {
                        live(&state, o.index())?;
                        value(&state, capacity)?;
                        state[success.index()] = true;
                    }
                    ex::Instruction::Push {
                        owner: ex::WriteAccess::Owned(o),
                        byte,
                        success,
                    } => {
                        live(&state, o.index())?;
                        value(&state, byte)?;
                        state[success.index()] = true;
                    }
                    ex::Instruction::Len {
                        owner: ex::ReadAccess::Owned(o),
                        dest,
                    } => {
                        live(&state, o.index())?;
                        state[dest.index()] = true;
                    }
                    ex::Instruction::Retire { owner } => {
                        live(&state, owner.index())?;
                        state[owner.index()] = false;
                    }
                    _ => return Err(err("operation absent from fixed flow")),
                },
            }
        }
        match &block.exit {
            ex::Exit::Branch { condition, .. } => value(&state, *condition)?,
            ex::Exit::Close(close) => {
                let ex::ReturnValue::Scalar(v) = close.result else {
                    return Err(err("expected scalar normal return"));
                };
                value(&state, v)?;
                if frame
                    .slots
                    .iter()
                    .any(|r| matches!(r, ex::FrameSlot::Owner{slot,..} if state[slot.index()]))
                {
                    return Err(err("normal return without explicit retire"));
                }
            }
            ex::Exit::Goto(_) => {}
        }
        for next in successors(&block.exit) {
            if let Some(prior) = incoming.get_mut(&next) {
                for (idx, (a, b)) in prior.iter_mut().zip(&state).enumerate() {
                    if matches!(frame.slots[idx], ex::FrameSlot::Owner { .. }) && *a != *b {
                        return Err(err("owner liveness differs at original join"));
                    }
                    *a &= *b;
                }
            } else {
                incoming.insert(next, state.clone());
            }
        }
    }
    if !incoming.is_empty() {
        return Err(err("incomplete exact source schedule"));
    }
    Ok(())
}
pub(super) fn plan_mixed<'r, 'p, 'g>(
    proof: &'r VerifiedCanonicalResource<'p, 'g>,
) -> R<MixedPlan<'r, 'p, 'g>> {
    let graph = proof.graph();
    if graph.source() != crate::canonical_mixed_native::MIXED_SOURCE
        || !std::ptr::eq(graph, proof.pure().graph())
        || proof.pure().ordinary_proof().program() != graph.pure_program()
        || graph.entry_id() != 1
    {
        return Err(err("not exact fixed canonical source with both proofs"));
    }
    let lowered = ex::lower_canonical(graph).map_err(|why| format!("{why:?}"))?;
    if !std::ptr::eq(lowered.source(), graph) || lowered.frames().count() != 1 {
        return Err(err("exact original canonical frame inventory differs"));
    }
    let frame = lowered
        .frame(graph.entry_id())
        .ok_or_else(|| err("entry not original resource frame"))?
        .clone();
    let source = graph
        .resource_function(frame.function)
        .ok_or_else(|| err("source resource function absent"))?;
    if frame.function != graph.entry_id()
        || !source.params.is_empty()
        || !frame.params.is_empty()
        || frame.return_identity.is_some()
        || frame.result != rp::ResultMode::Scalar(rp::ScalarType::U64)
        || source.result != frame.result
        || frame.slots.is_empty()
        || frame.slots.len() > 256
        || frame.slots.len() != source.locals.len()
        || frame.blocks.len() != source.blocks.len()
        || frame.entry != source.entry
    {
        return Err(err("closed source entry ABI differs"));
    }
    for (id, (&role, local)) in frame.slots.iter().zip(&source.locals).enumerate() {
        let expected = match role {
            ex::FrameSlot::Scalar { ty, mutable, .. } => rp::ResourceLocal {
                kind: rp::LocalKind::Scalar(ty),
                mutable,
            },
            ex::FrameSlot::Owner { mutable, .. } => rp::ResourceLocal {
                kind: rp::LocalKind::Owner,
                mutable,
            },
            _ => return Err(err("fixed entry has no loan formal")),
        };
        if local_id(role) != id || *local != expected {
            return Err(err("canonical role/source type differs"));
        }
    }
    let order = order(&frame)?;
    let live: BTreeSet<_> = order.iter().copied().collect();
    let mut sites = vec![];
    let mut pure = None;
    for (block, (roles, original)) in frame.blocks.iter().zip(&source.blocks).enumerate() {
        if roles.instructions.len() != original.ops.len() {
            return Err(err("original operation count differs"));
        }
        for (operation, (instruction, op)) in
            roles.instructions.iter().zip(&original.ops).enumerate()
        {
            match instruction {
                I::Resource(i) => {
                    let primitives = permits(&frame, i)?;
                    if live.contains(&block) {
                        sites.extend(primitives.into_iter().map(|(primitive, owner)| {
                            PrimitiveSite {
                                block,
                                operation,
                                primitive,
                                owner: Some(owner),
                            }
                        }));
                    }
                }
                I::PureCall(p) => {
                    let rp::ResourceOp::Call {
                        callee,
                        args,
                        dest: rp::CallDest::Scalar(dest),
                    } = op
                    else {
                        return Err(err("pure plan not original scalar call"));
                    };
                    if !live.contains(&block)
                        || p.site.kind != CallKind::ResourceToPure
                        || p.site.caller != frame.function
                        || p.site.block != block
                        || p.site.operation != operation
                        || p.site.callee != *callee
                        || *callee != 2
                        || *dest != p.dest.index()
                        || !graph.calls().contains(&p.site)
                        || p.params != [rp::ScalarType::U64]
                        || p.result != rp::ScalarType::U64
                        || p.args.len() != 1
                        || args != &[rp::CallArg::Scalar(source_operand(p.args[0]))]
                        || operand(&frame, p.args[0])? != rp::ScalarType::U64
                        || scalar(&frame, *dest)? != p.result
                        || pure.replace(p.clone()).is_some()
                    {
                        return Err(err(
                            "stored canonical pure call/source argument or result differs",
                        ));
                    }
                }
            }
        }
        if match (&roles.exit, original.exit) {
            (ex::Exit::Goto(a), rp::ResourceExit::Goto(b)) => *a != b,
            (
                ex::Exit::Branch {
                    condition,
                    then_block,
                    else_block,
                },
                rp::ResourceExit::Branch {
                    condition: c,
                    then_block: y,
                    else_block: n,
                },
            ) => {
                source_operand(*condition) != c
                    || *then_block != y
                    || *else_block != n
                    || operand(&frame, *condition)? != rp::ScalarType::Bool
            }
            (ex::Exit::Close(c), rp::ResourceExit::ReturnScalar(v)) => {
                !c.loans.is_empty()
                    || !matches!(c.result, ex::ReturnValue::Scalar(value) if source_operand(value) == v && operand(&frame, value) == Ok(rp::ScalarType::U64))
            }
            _ => true,
        } {
            return Err(err("original exit/condition/result differs"));
        }
    }
    let pure = pure.ok_or_else(|| err("no exact canonical pure call"))?;
    if [
        P::NewEmpty,
        P::Capacity,
        P::Grow,
        P::Push,
        P::Len,
        P::Release,
    ]
    .into_iter()
    .any(|p| !sites.iter().any(|s| s.primitive == p))
    {
        return Err(err("required fixed primitive inventory incomplete"));
    }
    fixed_histories(proof, &frame, &pure)?;
    check_flow(&frame, &order)?;
    let layout = FrameLayout::new(frame.slots.len() + 1).map_err(|why| format!("{why:?}"))?;
    if layout.frame_bytes() > 4096 {
        return Err(err("observer frame extent exceeds bound"));
    }
    let plan = MixedPlan {
        proof,
        source,
        frame,
        layout,
        order,
        sites,
        pure,
    };
    for local in 0..plan.frame.slots.len() {
        if plan.observer_offset(local)?
            != -(plan.layout.frame_bytes() as i32) + plan.role_offset()? as i32 + (local * 8) as i32
            || plan.role(local)? == plan.scratch()
        {
            return Err(err("observer role geometry differs from assembler slot"));
        }
    }
    Ok(plan)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::{
        canonical_pure::verify_canonical_pure, canonical_resource::verify_canonical_resource,
    };
    use rable_mir::canonical_program::lower_source;
    const SOURCE: &str = crate::canonical_mixed_native::MIXED_SOURCE;

    #[test]
    fn exact_canonical_roles_and_history_binding() {
        let graph = lower_source(SOURCE).unwrap();
        let pure = verify_canonical_pure(&graph).unwrap();
        let proof = verify_canonical_resource(&pure).unwrap();
        let plan = plan_mixed(&proof).unwrap();
        assert!(std::ptr::eq(plan.proof(), &proof));
        assert!(std::ptr::eq(
            plan.source(),
            graph.resource_function(1).unwrap()
        ));
        assert_eq!(plan.frame().function, 1);
        assert_eq!(plan.pure().site.callee, 2);
        assert_eq!(plan.order()[0], plan.frame().entry);
        for (i, _) in plan.frame().slots.iter().enumerate() {
            assert_ne!(plan.role(i).unwrap(), plan.scratch());
            assert_eq!(
                plan.observer_offset(i).unwrap(),
                -(plan.layout().frame_bytes() as i32)
                    + plan.role_offset().unwrap() as i32
                    + (i * 8) as i32
            );
        }
        assert!(
            plan.primitive_sites()
                .iter()
                .any(|s| s.primitive == P::Grow)
        );
        assert_eq!(
            plan.primitive_sites()
                .iter()
                .filter(|s| s.primitive == P::Release)
                .count(),
            3
        );
    }
    #[test]
    fn different_proved_source_is_not_the_fixed_admission() {
        let different = format!("{SOURCE}\n");
        let graph = lower_source(&different).unwrap();
        let pure = verify_canonical_pure(&graph).unwrap();
        let proof = verify_canonical_resource(&pure).unwrap();
        assert!(plan_mixed(&proof).is_err());
    }
}
