//! Original three-frame canonical mixed resource source plan. Preserve
//! the exact finite proof and ordinary roots, owner transfer/borrow and
//! original global function identities; no projection to a fabricated
//! resource-only graph, no emission, no default/public or host admission.
use super::asm::{FrameLayout, StackSlot};
use rable_logic::{ClosedResourcePrimitive as P, canonical_resource::VerifiedCanonicalResource};
use rable_mir::{
    BinOp,
    canonical_program::{CallKind, CallSite},
    resource_execution::{self as ex, CanonicalFramePlan, CanonicalInstruction as I, PureCallPlan},
    resource_program as rp,
};
use rable_semantics::{
    byte_vec::Value,
    resource_reference::{
        Argument, Completion, Event, Incomplete, Permission, ReserveResponse, ReturnValue,
        StorageRead, StorageReadRole,
    },
};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
fn err(why: &str) -> String {
    format!("private nested mixed O0 source plan: {why}")
}
const STAGE: usize = 2;
const SCRATCH: usize = STAGE;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct PrimitiveSite {
    pub(super) function: usize,
    pub(super) block: usize,
    pub(super) operation: usize,
    pub(super) primitive: P,
    pub(super) owner: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ResourceSite {
    pub(super) site: CallSite,
    pub(super) call: ex::Call,
}
#[derive(Debug)]
pub(super) struct NestedFrame<'r> {
    frame: CanonicalFramePlan,
    source: &'r rp::ResourceFunction,
    layout: FrameLayout,
    order: Vec<usize>,
    take_witnesses: BTreeMap<usize, StackSlot>,
    sites: Vec<PrimitiveSite>,
}
impl<'r> NestedFrame<'r> {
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
    pub(super) fn primitive_sites(&self) -> &[PrimitiveSite] {
        &self.sites
    }
    pub(super) fn role(&self, id: usize) -> R<StackSlot> {
        if id >= self.frame.slots.len() {
            return Err(err("role outside canonical frame"));
        }
        self.layout
            .slot(self.layout.slot_count() - 1 - id)
            .map_err(|why| format!("{why:?}"))
    }
    pub(super) fn observer_offset(&self, local: usize) -> R<i32> {
        Ok(self.role(local)?.displacement())
    }
    pub(super) fn role_offset(&self) -> R<u32> {
        let bytes =
            u32::try_from(self.layout.slot_count() * 8).map_err(|_| err("frame overflow"))?;
        self.layout
            .frame_bytes()
            .checked_sub(bytes)
            .ok_or_else(|| err("role base underflow"))
    }
    pub(super) fn stage(&self, position: usize) -> R<StackSlot> {
        if position >= STAGE {
            return Err(err("argument staging position exceeds exact ABI"));
        }
        self.layout.slot(position).map_err(|why| format!("{why:?}"))
    }
    pub(super) fn scratch(&self) -> StackSlot {
        self.layout
            .slot(SCRATCH)
            .expect("validated scratch geometry")
    }
    pub(super) fn take_witness(&self, formal: usize) -> Option<StackSlot> {
        self.take_witnesses.get(&formal).copied()
    }
}
#[derive(Debug)]
pub(super) struct NestedMixedPlan<'r, 'p, 'g> {
    proof: &'r VerifiedCanonicalResource<'p, 'g>,
    frames: Vec<NestedFrame<'r>>,
    pure_sites: Vec<PureCallPlan>,
    resource_sites: Vec<ResourceSite>,
}
impl<'r, 'p, 'g> NestedMixedPlan<'r, 'p, 'g> {
    pub(super) fn proof(&self) -> &'r VerifiedCanonicalResource<'p, 'g> {
        self.proof
    }
    pub(super) fn entry(&self) -> usize {
        self.proof.graph().entry_id()
    }
    pub(super) fn frame(&self, id: usize) -> Option<&NestedFrame<'r>> {
        self.frames.iter().find(|f| f.frame.function == id)
    }
    pub(super) fn frames(&self) -> &[NestedFrame<'r>] {
        &self.frames
    }
    pub(super) fn pure_sites(&self) -> &[PureCallPlan] {
        &self.pure_sites
    }
    pub(super) fn resource_sites(&self) -> &[ResourceSite] {
        &self.resource_sites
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
        seen: &mut [u8],
        post: &mut Vec<usize>,
    ) -> R<()> {
        match seen.get(block) {
            Some(2) => return Ok(()),
            Some(0) => {}
            _ => return Err(err("invalid/cyclic exact CFG")),
        }
        seen[block] = 1;
        for next in successors(&frame.blocks[block].exit) {
            visit(frame, next, seen, post)?;
        }
        seen[block] = 2;
        post.push(block);
        Ok(())
    }
    let mut seen = vec![0; frame.blocks.len()];
    let mut post = vec![];
    visit(frame, frame.entry, &mut seen, &mut post)?;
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
fn param_id(param: ex::Parameter) -> usize {
    match param {
        ex::Parameter::Scalar { slot, .. } => slot.index(),
        ex::Parameter::Take(slot) => slot.index(),
        ex::Parameter::Share(slot) => slot.index(),
        ex::Parameter::Mut(slot) => slot.index(),
    }
}
fn scalar(frame: &CanonicalFramePlan, id: usize) -> R<rp::ScalarType> {
    match frame.slots.get(id) {
        Some(ex::FrameSlot::Scalar { slot, ty, .. }) if slot.index() == id => Ok(*ty),
        _ => Err(err("scalar source role differs")),
    }
}
fn owner(frame: &CanonicalFramePlan, id: usize, write: bool) -> R<()> {
    match frame.slots.get(id) {
        Some(ex::FrameSlot::Owner { slot, mutable })
            if slot.index() == id && (!write || *mutable) =>
        {
            Ok(())
        }
        _ => Err(err("owning source role differs")),
    }
}
fn read_role(frame: &CanonicalFramePlan, role: ex::ReadAccess) -> R<usize> {
    match role {
        ex::ReadAccess::Owned(o) => {
            owner(frame, o.index(), false)?;
            Ok(o.index())
        }
        ex::ReadAccess::Shared(s)
            if frame.slots.get(s.index()) == Some(&ex::FrameSlot::Shared(s)) =>
        {
            Ok(s.index())
        }
        _ => Err(err("read outside selected Owned/Shared profile")),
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
fn original(value: ex::ScalarOperand) -> rp::Operand {
    match value {
        ex::ScalarOperand::Slot(s) => rp::Operand::Local(s.index()),
        ex::ScalarOperand::U64(v) => rp::Operand::U64(v),
        ex::ScalarOperand::U8(v) => rp::Operand::U8(v),
        ex::ScalarOperand::Bool(v) => rp::Operand::Bool(v),
    }
}
fn primitive_roles(
    frame: &CanonicalFramePlan,
    source: &rp::ResourceOp,
    op: &ex::Instruction,
) -> R<Vec<(P, usize)>> {
    use ex::Instruction as E;
    use rp::{ResourceOp as O, ScalarType as T};
    Ok(match (op, source) {
        (E::Copy { dest, value }, O::Assign { dest: d, value: v })
            if dest.index() == *d
                && original(*value) == *v
                && scalar(frame, *d)? == operand(frame, *value)? =>
        {
            vec![]
        }
        (
            E::Binary {
                dest,
                op: BinOp::Eq,
                left,
                right,
            },
            O::Binary {
                dest: d,
                op: BinOp::Eq,
                left: l,
                right: r,
            },
        ) if dest.index() == *d
            && original(*left) == *l
            && original(*right) == *r
            && operand(frame, *left)? == operand(frame, *right)?
            && scalar(frame, *d)? == T::Bool =>
        {
            vec![]
        }
        (E::Not { dest, value }, O::Not { dest: d, value: v })
            if dest.index() == *d
                && original(*value) == *v
                && scalar(frame, *d)? == T::Bool
                && operand(frame, *value)? == T::Bool =>
        {
            vec![]
        }
        (E::Create { dest }, O::Empty { owner: id }) if dest.index() == *id => {
            owner(frame, *id, false)?;
            vec![(P::NewEmpty, *id)]
        }
        (
            E::Transfer { source: s, dest: d },
            O::Move {
                source: from,
                dest: to,
            },
        ) if s.index() == *from && d.index() == *to && from != to => {
            owner(frame, *from, false)?;
            owner(frame, *to, false)?;
            vec![]
        }
        (
            E::ReserveTo {
                owner: ex::WriteAccess::Owned(o),
                capacity,
                success,
            },
            O::ReserveTo {
                owner: id,
                capacity: c,
                success: s,
            },
        ) if o.index() == *id
            && success.index() == *s
            && original(*capacity) == *c
            && operand(frame, *capacity)? == T::U64
            && scalar(frame, *s)? == T::Bool =>
        {
            owner(frame, *id, true)?;
            if *capacity == ex::ScalarOperand::U64(0) {
                vec![(P::Capacity, *id)]
            } else {
                vec![(P::Capacity, *id), (P::Grow, *id)]
            }
        }
        (
            E::Push {
                owner: ex::WriteAccess::Owned(o),
                byte,
                success,
            },
            O::Push {
                owner: id,
                byte: v,
                success: s,
            },
        ) if o.index() == *id
            && success.index() == *s
            && original(*byte) == *v
            && operand(frame, *byte)? == T::U8
            && scalar(frame, *s)? == T::Bool =>
        {
            owner(frame, *id, true)?;
            vec![(P::Push, *id)]
        }
        (E::Len { owner: o, dest }, O::Len { owner: id, dest: d })
            if read_role(frame, *o)? == *id
                && dest.index() == *d
                && scalar(frame, *d)? == T::U64 =>
        {
            vec![(P::Len, *id)]
        }
        (E::Retire { owner: o }, O::Drop { owner: id }) if o.index() == *id => {
            owner(frame, *id, false)?;
            vec![(P::Release, *id)]
        }
        _ => {
            return Err(err(
                "unsupported/different stored original resource operation",
            ));
        }
    })
}
fn bind_resource_call(
    frame: &CanonicalFramePlan,
    target: &CanonicalFramePlan,
    source: &rp::ResourceOp,
    call: &ex::Call,
) -> R<()> {
    let rp::ResourceOp::Call { callee, args, dest } = source else {
        return Err(err("resource call lost original source"));
    };
    if call.callee != *callee
        || target.function != *callee
        || call.bindings.len() != args.len()
        || args.len() != target.params.len()
        || args.len() > STAGE
    {
        return Err(err("actual call arity/global identity differs"));
    }
    for ((binding, arg), formal) in call.bindings.iter().zip(args).zip(&target.params) {
        match (binding, arg, formal) {
            (
                ex::CallBinding::Take { actual, formal },
                rp::CallArg::Take(a),
                ex::Parameter::Take(f),
            ) if actual.index() == *a && formal == f => {
                owner(frame, *a, false)?;
                owner(target, f.index(), false)?;
            }
            (
                ex::CallBinding::Share { actual, formal },
                rp::CallArg::Share(a),
                ex::Parameter::Share(f),
            ) if actual.index() == *a && formal == f => {
                owner(frame, *a, false)?;
                if target.slots.get(f.index()) != Some(&ex::FrameSlot::Shared(*f)) {
                    return Err(err("shared actual formal role differs"));
                }
            }
            _ => return Err(err("unsupported source binding in selected nested ABI")),
        }
    }
    match (call.result, dest, target.result, target.return_identity) {
        (ex::CallResult::Scalar(d), rp::CallDest::Scalar(id), rp::ResultMode::Scalar(ty), None)
            if d.index() == *id && scalar(frame, *id)? == ty => {}
        (
            ex::CallResult::Owner {
                dest: d,
                identity: ex::CallIdentity::Transferred { formal, actual },
            },
            rp::CallDest::Owner(id),
            rp::ResultMode::Owner,
            Some(ex::ReturnIdentity::TransferParam(f)),
        ) if d.index() == *id && formal == f => {
            owner(frame, *id, false)?;
            if !call.bindings.iter().any(|b| matches!(b,ex::CallBinding::Take{actual:a,formal:f} if *a==actual && *f==formal)) {
                return Err(err("owner return has no exact transferred actual witness"));
            }
        }
        _ => {
            return Err(err(
                "nested call return identity differs from original formal",
            ));
        }
    }
    Ok(())
}
fn bind_pure_call(
    frame: &CanonicalFramePlan,
    source: &rp::ResourceOp,
    p: &PureCallPlan,
    site: CallSite,
) -> R<()> {
    let rp::ResourceOp::Call {
        callee,
        args,
        dest: rp::CallDest::Scalar(d),
    } = source
    else {
        return Err(err("pure edge not original source scalar call"));
    };
    if site != p.site
        || site.callee != *callee
        || p.dest.index() != *d
        || p.args.len() != args.len()
        || args.len() != p.params.len()
        || args.len() != 1
        || scalar(frame, *d)? != p.result
    {
        return Err(err("pure call exact role inventory differs"));
    }
    for ((arg, planned), ty) in args.iter().zip(&p.args).zip(&p.params) {
        if *arg != rp::CallArg::Scalar(original(*planned)) || operand(frame, *planned)? != *ty {
            return Err(err("pure actual formal identity/type differs"));
        }
    }
    Ok(())
}
fn bind_exit(
    frame: &CanonicalFramePlan,
    original_exit: rp::ResourceExit,
    exit: &ex::Exit,
) -> R<()> {
    match (exit, original_exit) {
        (ex::Exit::Goto(n), rp::ResourceExit::Goto(a)) if *n == a => {}
        (
            ex::Exit::Branch {
                condition,
                then_block,
                else_block,
            },
            rp::ResourceExit::Branch {
                condition: c,
                then_block: t,
                else_block: e,
            },
        ) if original(*condition) == c
            && *then_block == t
            && *else_block == e
            && operand(frame, *condition)? == rp::ScalarType::Bool => {}
        (ex::Exit::Close(close), rp::ResourceExit::ReturnScalar(v)) => {
            let ex::ReturnValue::Scalar(value) = close.result else {
                return Err(err("return scalar mode differs"));
            };
            if original(value) != v
                || frame.result != rp::ResultMode::Scalar(operand(frame, value)?)
            {
                return Err(err("exact return scalar operand differs"));
            }
            let loans = frame
                .params
                .iter()
                .filter_map(|p| match p {
                    ex::Parameter::Share(s) => Some(ex::LoanSlot::Shared(*s)),
                    _ => None,
                })
                .collect::<Vec<_>>();
            if close.loans != loans {
                return Err(err("exact scoped loan close differs"));
            }
        }
        (ex::Exit::Close(close), rp::ResourceExit::ReturnOwner(v)) => {
            let ex::ReturnValue::Owner {
                owner: returned,
                identity,
            } = close.result
            else {
                return Err(err("return owner mode differs"));
            };
            owner(frame, v, false)?;
            if returned.index() != v
                || frame.return_identity != Some(identity)
                || frame.result != rp::ResultMode::Owner
                || !close.loans.is_empty()
            {
                return Err(err("exact owner origin/return differs"));
            }
        }
        _ => return Err(err("original exit not selected nested profile")),
    }
    Ok(())
}
fn check_flow(frame: &CanonicalFramePlan, order: &[usize]) -> R<()> {
    fn live(state: &[bool], id: usize) -> R<()> {
        if state.get(id) == Some(&true) {
            Ok(())
        } else {
            Err(err("uninitialized/vacant original role read"))
        }
    }
    fn value(state: &[bool], v: ex::ScalarOperand) -> R<()> {
        if let ex::ScalarOperand::Slot(s) = v {
            live(state, s.index())?;
        }
        Ok(())
    }
    let mut state = vec![false; frame.slots.len()];
    for &p in &frame.params {
        state[param_id(p)] = true;
    }
    let mut incoming = BTreeMap::from([(frame.entry, state)]);
    for &id in order {
        let mut state = incoming
            .remove(&id)
            .ok_or_else(|| err("missing original block state"))?;
        let block = &frame.blocks[id];
        for i in &block.instructions {
            match i {
                I::PureCall(p) => {
                    for &arg in &p.args {
                        value(&state, arg)?;
                    }
                    state[p.dest.index()] = true;
                }
                I::Resource(i) => match i {
                    ex::Instruction::Copy { dest, value: v }
                    | ex::Instruction::Not { dest, value: v } => {
                        value(&state, *v)?;
                        state[dest.index()] = true;
                    }
                    ex::Instruction::Binary {
                        dest, left, right, ..
                    } => {
                        value(&state, *left)?;
                        value(&state, *right)?;
                        state[dest.index()] = true;
                    }
                    ex::Instruction::Create { dest } => {
                        if state[dest.index()] {
                            return Err(err("Create into live owner"));
                        }
                        state[dest.index()] = true;
                    }
                    ex::Instruction::Transfer { source, dest } => {
                        live(&state, source.index())?;
                        if state[dest.index()] {
                            return Err(err("Move into live owner"));
                        }
                        state[source.index()] = false;
                        state[dest.index()] = true;
                    }
                    ex::Instruction::ReserveTo {
                        owner: ex::WriteAccess::Owned(o),
                        capacity,
                        success,
                    } => {
                        live(&state, o.index())?;
                        value(&state, *capacity)?;
                        state[success.index()] = true;
                    }
                    ex::Instruction::Push {
                        owner: ex::WriteAccess::Owned(o),
                        byte,
                        success,
                    } => {
                        live(&state, o.index())?;
                        value(&state, *byte)?;
                        state[success.index()] = true;
                    }
                    ex::Instruction::Len { owner: o, dest } => {
                        live(&state, read_role(frame, *o)?)?;
                        state[dest.index()] = true;
                    }
                    ex::Instruction::Retire { owner: o } => {
                        live(&state, o.index())?;
                        state[o.index()] = false;
                    }
                    ex::Instruction::Call(call) => {
                        for b in &call.bindings {
                            match *b {
                                ex::CallBinding::Take { actual, .. }
                                | ex::CallBinding::Share { actual, .. } => {
                                    live(&state, actual.index())?
                                }
                                _ => return Err(err("unsupported selected call binding flow")),
                            }
                        }
                        for b in &call.bindings {
                            if let ex::CallBinding::Take { actual, .. } = b {
                                state[actual.index()] = false;
                            }
                        }
                        match call.result {
                            ex::CallResult::Scalar(dest) => state[dest.index()] = true,
                            ex::CallResult::Owner { dest, .. } => {
                                if state[dest.index()] {
                                    return Err(err("call returns owner to occupied role"));
                                }
                                state[dest.index()] = true;
                            }
                            _ => return Err(err("unsupported selected call result")),
                        }
                    }
                    _ => return Err(err("operation absent from selected flow")),
                },
            }
        }
        match &block.exit {
            ex::Exit::Branch { condition, .. } => value(&state, *condition)?,
            ex::Exit::Close(close) => {
                match close.result {
                    ex::ReturnValue::Owner { owner, .. } => {
                        live(&state, owner.index())?;
                        state[owner.index()] = false;
                    }
                    ex::ReturnValue::Scalar(v) => value(&state, v)?,
                    _ => return Err(err("unsupported nested normal return")),
                }
                for &loan in &close.loans {
                    let ex::LoanSlot::Shared(s) = loan else {
                        return Err(err("unsupported loan close"));
                    };
                    live(&state, s.index())?;
                    state[s.index()] = false;
                }
                if frame
                    .slots
                    .iter()
                    .any(|s| !matches!(s, ex::FrameSlot::Scalar { .. }) && state[local_id(*s)])
                {
                    return Err(err("normal exit with live owner/holder"));
                }
            }
            _ => {}
        }
        for next in successors(&block.exit) {
            if let Some(prior) = incoming.get_mut(&next) {
                for (idx, (a, b)) in prior.iter_mut().zip(&state).enumerate() {
                    if !matches!(frame.slots[idx], ex::FrameSlot::Scalar { .. }) && *a != *b {
                        return Err(err("resource states differ at join"));
                    }
                    *a &= *b;
                }
            } else {
                incoming.insert(next, state.clone());
            }
        }
    }
    if !incoming.is_empty() {
        return Err(err("unfinished source CFG schedule"));
    }
    Ok(())
}
fn history_bind(plan: &NestedMixedPlan<'_, '_, '_>) -> R<()> {
    use ReserveResponse::{Available as A, Denied as D};
    let proof = plan.proof();
    if proof.histories().len() != 7
        || proof.complete_histories() != 4
        || proof.shorter_histories() != 3
    {
        return Err(err("exact nested response tree differs"));
    }
    for (response, expected, count) in [
        (
            vec![],
            Completion::Incomplete(Incomplete::MissingReserveResponse),
            0,
        ),
        (vec![D], Completion::Returned(Value::U64(0)), 0),
        (
            vec![A],
            Completion::Incomplete(Incomplete::MissingReserveResponse),
            0,
        ),
        (vec![A, D], Completion::Returned(Value::U64(0)), 0),
        (
            vec![A, A],
            Completion::Incomplete(Incomplete::MissingReserveResponse),
            1,
        ),
        (vec![A, A, D], Completion::Returned(Value::U64(73)), 3),
        (vec![A, A, A], Completion::Returned(Value::U64(73)), 3),
    ] {
        let mut matches = proof
            .histories()
            .iter()
            .filter(|h| h.responses() == response);
        let observation = matches
            .next()
            .ok_or_else(|| err("proof response history absent"))?
            .observation();
        let report = &observation.resource.report;
        if matches.next().is_some()
            || report.completion != expected
            || report.reserves_consumed != response.len()
            || observation.ordinary_calls.len() != count
        {
            return Err(err("proof exact response/completion inventory differs"));
        }
        for (i, call) in observation.ordinary_calls.iter().enumerate() {
            let p = &plan.pure_sites()[i];
            if call.site != p.site
                || call.dest != p.dest.index()
                || call.ordinary_fuel_used == 0
                || call.live.len() != 2
                || call.live[0].id == call.live[1].id
                || call.live[0].bytes != [42]
                || call.live[1].bytes != [11]
                || call.live[1].capacity != 1
            {
                return Err(err("exact ordinary observation owner/peer/site differs"));
            }
            let (activation, arg, result) = match i {
                0 => (1, Value::U64(1), Value::U64(73)),
                1 => (
                    1,
                    Value::Bool(response[2] == A),
                    Value::Bool(response[2] == D),
                ),
                2 => (0, Value::U64(1), Value::U64(73)),
                _ => return Err(err("unexpected ordinary site count")),
            };
            if call.activation != activation || call.arguments != [arg] || call.result != result {
                return Err(err("ordinary actual argument/result/activation differs"));
            }
        }
        if count > 0 {
            let first = &observation.ordinary_calls[0];
            let take = report
                .events
                .iter()
                .find_map(|e| match e {
                    Event::Enter {
                        activation: 1,
                        function: 1,
                        arguments,
                    } => Some(arguments),
                    _ => None,
                })
                .ok_or_else(|| err("transferred ingress missing from exact trace"))?;
            if take != &[Argument::Take(first.live[0].clone())] || first.live[0].capacity != 1 {
                return Err(err("Take original owner/peer snapshot differs"));
            }
            let initial_read = observation
                .resource
                .reads
                .first()
                .ok_or_else(|| err("enrich Len absent"))?;
            let read_plan = plan
                .frame(1)
                .ok_or_else(|| err("enrich frame absent"))?
                .frame();
            let Some(I::Resource(ex::Instruction::Len {
                owner: ex::ReadAccess::Owned(o),
                dest,
            })) = read_plan
                .blocks
                .get(initial_read.site.block)
                .and_then(|b| b.instructions.get(initial_read.site.instruction))
            else {
                return Err(err("enrich Len not original source operation"));
            };
            if o.index() != initial_read.site.owner
                || dest.index() != initial_read.site.dest
                || plan.pure_sites()[0].args != [ex::ScalarOperand::Slot(*dest)]
                || initial_read.site.function != 1
                || initial_read.site.activation != 1
                || initial_read.role != StorageReadRole::Owned
                || initial_read.owner != first.live[0]
                || initial_read.operation != (StorageRead::Len { result: 1 })
                || initial_read.legacy_events_before != first.legacy_events_before
            {
                return Err(err(
                    "dynamic scalar argument not exact observed owner length",
                ));
            }
            if count == 3 {
                let after = &observation.ordinary_calls[1].live[0];
                let expected_cap = if response[2] == A { 2 } else { 1 };
                let caller = &observation.ordinary_calls[2];
                if after.id != first.live[0].id
                    || after.bytes != first.live[0].bytes
                    || after.capacity != expected_cap
                    || observation.ordinary_calls[1].live[1] != first.live[1]
                    || caller.live != observation.ordinary_calls[1].live
                {
                    return Err(err(
                        "conditional reserve changed provenance/peer or denial bytes",
                    ));
                }
                let returned=report.events.iter().any(|e| matches!(e,Event::Return{activation:1,function:1,result:ReturnValue::Owner(o),borrowed} if o==after&&borrowed.is_empty()));
                let borrowed=report.events.iter().any(|e|matches!(e,Event::Enter{activation:2,function:3,arguments} if arguments==&[Argument::Borrow(Permission::Shared,after.clone())]));
                let restored=report.events.iter().any(|e|matches!(e,Event::Return{activation:2,function:3,result:ReturnValue::Scalar(Value::U64(1)),borrowed} if borrowed==std::slice::from_ref(after)));
                if !returned || !borrowed || !restored {
                    return Err(err("Take return / scoped Shared restoration differs"));
                }
                let [_, read] = observation.resource.reads.as_slice() else {
                    return Err(err("two exact source Len observations required"));
                };
                let read_plan = plan
                    .frame(3)
                    .ok_or_else(|| err("inspect frame absent"))?
                    .frame();
                let Some(I::Resource(ex::Instruction::Len {
                    owner: ex::ReadAccess::Shared(o),
                    dest,
                })) = read_plan
                    .blocks
                    .get(read.site.block)
                    .and_then(|b| b.instructions.get(read.site.instruction))
                else {
                    return Err(err("inspect Len not original source operation"));
                };
                let ex::CallResult::Scalar(inspected) = plan.resource_sites()[1].call.result else {
                    return Err(err("inspect result not exact scalar destination"));
                };
                if o.index() != read.site.owner
                    || dest.index() != read.site.dest
                    || plan.pure_sites()[2].args != [ex::ScalarOperand::Slot(inspected)]
                    || read.site.function != 3
                    || read.site.activation != 2
                    || read.role != StorageReadRole::Shared
                    || read.owner != *after
                    || read.operation != (StorageRead::Len { result: 1 })
                {
                    return Err(err("Shared exact source Len and owner identity differs"));
                }
                let drops = report
                    .events
                    .iter()
                    .filter_map(|e| match e {
                        Event::Drop(o) => Some(o),
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                if drops != [after, &first.live[1]] {
                    return Err(err("exact returned owner / peer cleanup differs"));
                }
            }
        }
        match expected {
            Completion::Returned(_) => {
                if !report.live.is_empty() || observation.missing_reserve.is_some() {
                    return Err(err("normal proof return without cleanup"));
                }
            }
            Completion::Incomplete(Incomplete::MissingReserveResponse) => {
                let m = observation
                    .missing_reserve
                    .as_ref()
                    .ok_or_else(|| err("exact missing boundary absent"))?;
                let frame = plan
                    .frame(m.function)
                    .ok_or_else(|| err("missing boundary global frame absent"))?;
                let Some(I::Resource(ex::Instruction::ReserveTo {
                    owner: ex::WriteAccess::Owned(o),
                    capacity,
                    success,
                })) = frame
                    .frame()
                    .blocks
                    .get(m.block)
                    .and_then(|b| b.instructions.get(m.instruction))
                else {
                    return Err(err("missing boundary not original reserve"));
                };
                let expected_target = if response.len() == 2 { 2 } else { 1 };
                if o.index() != m.owner
                    || success.index() != m.success
                    || m.target != expected_target
                    || m.target <= m.before.capacity
                    || !report.live.contains(&m.before)
                    || (response.len() == 2
                        && (m.function != 1
                            || m.activation != 1
                            || !matches!(capacity, ex::ScalarOperand::Slot(_))
                            || m.before != observation.ordinary_calls[0].live[0]
                            || report.live != observation.ordinary_calls[0].live))
                    || (response.len() < 2
                        && (m.function != 4
                            || m.activation != 0
                            || *capacity != ex::ScalarOperand::U64(1)
                            || m.before.capacity != 0
                            || !m.before.bytes.is_empty()))
                {
                    return Err(err("missing-response source role / live snapshot differs"));
                }
            }
            _ => return Err(err("unexpected nested canonical proof outcome")),
        }
    }
    Ok(())
}
pub(super) fn plan_nested<'r, 'p, 'g>(
    proof: &'r VerifiedCanonicalResource<'p, 'g>,
) -> R<NestedMixedPlan<'r, 'p, 'g>> {
    let graph = proof.graph();
    if graph.source() != crate::canonical_mixed_native::NESTED_SOURCE
        || !std::ptr::eq(graph, proof.pure().graph())
        || proof.pure().ordinary_proof().program() != graph.pure_program()
        || graph.entry_id() != 4
    {
        return Err(err("not exact original nested source and both proofs"));
    }
    let ex = ex::lower_canonical(graph).map_err(|why| format!("{why:?}"))?;
    if !std::ptr::eq(ex.source(), graph)
        || ex.frames().map(|f| f.function).collect::<Vec<_>>() != [1, 3, 4]
    {
        return Err(err("exact original resource frame set differs"));
    }
    let mut plan = NestedMixedPlan {
        proof,
        frames: vec![],
        pure_sites: vec![],
        resource_sites: vec![],
    };
    for frame in ex.frames() {
        let source = graph
            .resource_function(frame.function)
            .ok_or_else(|| err("missing original global frame"))?;
        if frame.slots.is_empty()
            || frame.slots.len() > 256
            || frame.slots.len() != source.locals.len()
            || frame.blocks.len() != source.blocks.len()
            || frame.params.len() != source.params.len()
            || frame.params.len() > STAGE
            || frame.entry != source.entry
            || frame.result != source.result
        {
            return Err(err("source frame ABI extent differs"));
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
                ex::FrameSlot::Shared(_) => rp::ResourceLocal {
                    kind: rp::LocalKind::Shared,
                    mutable: false,
                },
                _ => return Err(err("unsupported selected nested role")),
            };
            if local_id(role) != id || expected != *local {
                return Err(err("exact nominal source role differs"));
            }
        }
        for (&formal, original) in frame.params.iter().zip(&source.params) {
            if param_id(formal) != original.local
                || !matches!(
                    (formal, original.mode),
                    (ex::Parameter::Take(_), rp::ParamMode::Take)
                        | (ex::Parameter::Share(_), rp::ParamMode::Share)
                )
            {
                return Err(err("exact parameter binding mode differs"));
            }
        }
        if match (frame.return_identity, source.return_origin) {
            (None, None) => false,
            (
                Some(ex::ReturnIdentity::TransferParam(p)),
                Some(rp::ReturnOrigin::TransferParam(o)),
            ) => p.index() != o || !frame.params.contains(&ex::Parameter::Take(p)),
            _ => true,
        } {
            return Err(err("exact owner origin mode differs"));
        }
        let order = order(frame)?;
        let live: BTreeSet<_> = order.iter().copied().collect();
        let mut sites = vec![];
        for (block, (body, original)) in frame.blocks.iter().zip(&source.blocks).enumerate() {
            if body.instructions.len() != original.ops.len() {
                return Err(err("exact source op count differs"));
            }
            for (operation, (i, op)) in body.instructions.iter().zip(&original.ops).enumerate() {
                let actual_site = || {
                    let mut found = graph.calls().iter().filter(|s| {
                        s.caller == frame.function && s.block == block && s.operation == operation
                    });
                    let site = found
                        .next()
                        .copied()
                        .ok_or_else(|| err("original call site absent"))?;
                    if found.next().is_some() || !live.contains(&block) {
                        return Err(err("duplicate/dead original call site"));
                    }
                    Ok(site)
                };
                match i {
                    I::PureCall(p) => {
                        let site = actual_site()?;
                        if site.kind != CallKind::ResourceToPure {
                            return Err(err("wrong original pure edge kind"));
                        }
                        bind_pure_call(frame, op, p, site)?;
                        plan.pure_sites.push(p.clone());
                    }
                    I::Resource(ex::Instruction::Call(call)) => {
                        let site = actual_site()?;
                        if site.kind != CallKind::ResourceToResource || site.callee != call.callee {
                            return Err(err("wrong original resource edge kind"));
                        }
                        let target = ex
                            .frame(call.callee)
                            .ok_or_else(|| err("original callee absent"))?;
                        bind_resource_call(frame, target, op, call)?;
                        plan.resource_sites.push(ResourceSite {
                            site,
                            call: call.clone(),
                        });
                    }
                    I::Resource(op_plan) => {
                        let roles = primitive_roles(frame, op, op_plan)?;
                        if live.contains(&block) {
                            sites.extend(roles.into_iter().map(|(primitive, owner)| {
                                PrimitiveSite {
                                    function: frame.function,
                                    block,
                                    operation,
                                    primitive,
                                    owner,
                                }
                            }));
                        }
                    }
                }
            }
            bind_exit(frame, original.exit, &body.exit)?;
        }
        check_flow(frame, &order)?;
        let takes = frame
            .params
            .iter()
            .filter_map(|p| {
                if let ex::Parameter::Take(o) = p {
                    Some(o.index())
                } else {
                    None
                }
            })
            .collect::<Vec<_>>();
        let count = STAGE + 1 + takes.len() + frame.slots.len();
        let layout = FrameLayout::new(count).map_err(|why| format!("{why:?}"))?;
        if layout.frame_bytes() > 4096 {
            return Err(err("selected observer frame exceeds cap"));
        }
        let take_witnesses = takes
            .into_iter()
            .enumerate()
            .map(|(idx, id)| {
                Ok((
                    id,
                    layout
                        .slot(STAGE + 1 + idx)
                        .map_err(|why| format!("{why:?}"))?,
                ))
            })
            .collect::<R<BTreeMap<_, _>>>()?;
        let nested = NestedFrame {
            frame: frame.clone(),
            source,
            layout,
            order,
            take_witnesses,
            sites,
        };
        for id in 0..frame.slots.len() {
            if nested.observer_offset(id)?
                != -(layout.frame_bytes() as i32) + nested.role_offset()? as i32 + (id * 8) as i32
                || nested.role(id)? == nested.scratch()
                || nested.role(id)? == nested.stage(0)?
                || nested.role(id)? == nested.stage(1)?
                || nested
                    .take_witnesses
                    .values()
                    .any(|w| Some(*w) == nested.role(id).ok())
            {
                return Err(err("observer role geometry overlaps private banks"));
            }
        }
        plan.frames.push(nested);
    }
    if plan
        .pure_sites
        .iter()
        .map(|p| (p.site.caller, p.site.callee))
        .collect::<Vec<_>>()
        != [(1, 0), (1, 2), (4, 0)]
        || plan
            .resource_sites
            .iter()
            .map(|p| (p.site.caller, p.site.callee))
            .collect::<Vec<_>>()
            != [(4, 1), (4, 3)]
    {
        return Err(err(
            "exact acyclic nested cross-domain call inventory differs",
        ));
    }
    history_bind(&plan)?;
    Ok(plan)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::{
        canonical_pure::verify_canonical_pure, canonical_resource::verify_canonical_resource,
    };
    use rable_mir::canonical_program::lower_source;
    const SOURCE: &str = crate::canonical_mixed_native::NESTED_SOURCE;
    #[test]
    fn exact_three_frames_formals_take_witness_and_pure_sites() {
        let graph = lower_source(SOURCE).unwrap();
        let pure = verify_canonical_pure(&graph).unwrap();
        let proof = verify_canonical_resource(&pure).unwrap();
        let p = plan_nested(&proof).unwrap();
        assert!(std::ptr::eq(p.proof(), &proof));
        assert_eq!(p.entry(), 4);
        assert!(p.frame(0).is_none());
        assert_eq!(p.frames().len(), 3);
        assert_eq!(p.pure_sites().len(), 3);
        assert_eq!(p.resource_sites().len(), 2);
        for f in p.frames() {
            assert!(std::ptr::eq(
                f.source(),
                graph.resource_function(f.frame().function).unwrap()
            ));
            assert_eq!(f.order()[0], f.frame().entry);
            assert!(f.layout().frame_bytes().is_multiple_of(16));
            assert_ne!(f.stage(0).unwrap(), f.stage(1).unwrap());
            assert_ne!(f.scratch(), f.stage(0).unwrap());
            for &formal in &f.frame().params {
                let witness = f.take_witness(param_id(formal));
                assert_eq!(witness.is_some(), matches!(formal, ex::Parameter::Take(_)));
                if let Some(w) = witness {
                    assert_ne!(w, f.role(param_id(formal)).unwrap());
                }
            }
            assert!(!f.primitive_sites().is_empty());
        }
    }
    #[test]
    fn distinct_proved_source_refused() {
        let changed = format!("{SOURCE}\n");
        let graph = lower_source(&changed).unwrap();
        let pure = verify_canonical_pure(&graph).unwrap();
        let proof = verify_canonical_resource(&pure).unwrap();
        assert!(plan_nested(&proof).is_err());
    }
}
