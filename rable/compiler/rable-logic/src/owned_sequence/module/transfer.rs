//! Exact owner transfer packets and immutable entry observations. A
//! snapshot is specification data, never a second owner or address.
use super::super::{Buffer, Slot, TypedValue};
use super::{
    Context, Identity, LoanBinding, LoanPlace, OwnedSequenceProofError, SequenceModuleSite,
    SequenceSite, State, charge, value_work,
};
use rable_mir::LocalId;
use rable_mir::owned_sequence::{
    CallArg, CallDest, CapacityTerm, CopyTerm, FunctionId, FunctionResult, LoanMode, LocalKind,
    OwnerFlavor, OwnerOrigin, OwnerType, PrefixTerm, ReturnAlternative, ReturnRelation,
    SequenceFunction, ShapeId, Value,
};
use std::collections::BTreeSet;

type Result<T> = super::super::Result<T>;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SequenceOwnerSnapshot {
    pub identity: u64,
    pub shape: ShapeId,
    pub flavor: OwnerFlavor,
    pub capacity: u64,
    pub prefix: Vec<Value>,
}

impl SequenceOwnerSnapshot {
    pub fn owner_type(&self) -> OwnerType {
        OwnerType {
            shape: self.shape,
            flavor: self.flavor,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SequenceModuleArgument {
    Copy { shape: ShapeId, value: Value },
    Take(SequenceOwnerSnapshot),
    Share(SequenceOwnerSnapshot),
    Mut(SequenceOwnerSnapshot),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SequenceModuleResult {
    Unit,
    Copy { shape: ShapeId, value: Value },
    Owner(SequenceOwnerSnapshot),
}

/// The descriptor itself, not its ghost snapshot, moves exactly once.
pub(super) enum Packet {
    Copy(TypedValue),
    Owner {
        id: Identity,
        buffer: Buffer,
    },
    /// Relocation of the sole actual descriptor for temporary access, not
    /// ownership transfer; the suspended lender retains logical identity.
    Loan {
        binding: LoanBinding,
        buffer: Buffer,
    },
}

impl Packet {
    pub(super) fn loan_binding(&self) -> Option<LoanBinding> {
        match self {
            Self::Loan { binding, .. } => Some(*binding),
            _ => None,
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct CallBoundary {
    pub(super) caller: SequenceModuleSite,
    pub(super) callee: FunctionId,
    pub(super) activation: usize,
}

pub(super) enum ReturnPacket {
    Unit,
    Value(Packet),
}

enum Prepared {
    Copy(TypedValue),
    Take { local: LocalId, id: Identity },
    Loan(LoanBinding),
}

pub(super) fn owner_bearing(function: &SequenceFunction) -> bool {
    matches!(function.result, FunctionResult::Owner(_))
        || function.params.iter().any(|id| {
            matches!(function.locals[*id].kind, LocalKind::Owner(_))
                || function.locals[*id].kind.loan().is_some()
        })
}

fn invalid(site: SequenceSite) -> OwnedSequenceProofError {
    OwnedSequenceProofError::InvalidState(site)
}

pub(super) fn snapshot(
    ctx: &mut Context<'_>,
    id: Identity,
    buffer: &Buffer,
    site: SequenceSite,
) -> Result<SequenceOwnerSnapshot> {
    charge(&mut ctx.work, 1)?;
    for v in &buffer.prefix {
        ctx.validate_value(buffer.shape, v, site)?;
        value_work(v, &mut ctx.work)?;
    }
    if buffer.flavor == OwnerFlavor::Utf8Text && !ctx.valid_text_prefix(buffer, site)? {
        return Err(invalid(site));
    }
    Ok(SequenceOwnerSnapshot {
        identity: id,
        shape: buffer.shape,
        flavor: buffer.flavor,
        capacity: buffer.capacity,
        prefix: buffer.prefix.clone(),
    })
}

pub(super) fn snapshot_work(s: &SequenceOwnerSnapshot, work: &mut usize) -> Result<()> {
    charge(work, 1)?;
    for value in &s.prefix {
        value_work(value, work)?;
    }
    Ok(())
}

pub(super) fn arguments_work(args: &[SequenceModuleArgument], work: &mut usize) -> Result<()> {
    charge(work, args.len())?;
    for arg in args {
        match arg {
            SequenceModuleArgument::Copy { value, .. } => value_work(value, work)?,
            SequenceModuleArgument::Take(s)
            | SequenceModuleArgument::Share(s)
            | SequenceModuleArgument::Mut(s) => snapshot_work(s, work)?,
        }
    }
    Ok(())
}

pub(super) fn result_work(result: &SequenceModuleResult, work: &mut usize) -> Result<()> {
    charge(work, 1)?;
    match result {
        SequenceModuleResult::Unit => Ok(()),
        SequenceModuleResult::Copy { value, .. } => value_work(value, work),
        SequenceModuleResult::Owner(s) => snapshot_work(s, work),
    }
}

/// Validate the complete packet and capture all old data before taking
/// or lending any descriptor. Only Take consumes an owning slot; a loan
/// temporarily suspends the exact lender.
pub(super) fn take_arguments(
    ctx: &mut Context<'_>,
    state: &mut State,
    function: &SequenceFunction,
    args: &[CallArg],
    dest: CallDest,
    boundary: CallBoundary,
) -> Result<(Vec<Packet>, Vec<SequenceModuleArgument>)> {
    let site = boundary.caller.site;
    if args.len() != function.params.len() {
        return Err(invalid(site));
    }
    charge(&mut ctx.work, args.len())?;
    match (dest, function.result) {
        (CallDest::Unit, FunctionResult::Unit) => {}
        (CallDest::Copy(local), FunctionResult::Copy(shape)) => {
            let decl = ctx.locals.get(local).ok_or_else(|| invalid(site))?;
            if decl.kind != LocalKind::Value(shape) || !decl.mutable && state.slots[local].is_some()
            {
                return Err(invalid(site));
            }
        }
        (CallDest::Owner(local), FunctionResult::Owner(shape)) => {
            if ctx.owner_type(local, false, site)? != shape || state.slots[local].is_some() {
                return Err(invalid(site));
            }
        }
        _ => return Err(invalid(site)),
    }
    let mut seen = BTreeSet::new();
    let mut prepared = Vec::new();
    let mut captures = Vec::new();
    for (&param, actual) in function.params.iter().zip(args) {
        let formal = function.locals.get(param).ok_or_else(|| invalid(site))?;
        if formal.mutable {
            return Err(invalid(site));
        }
        match (formal.kind, actual) {
            (LocalKind::Value(shape), CallArg::Copy(operand)) => {
                let v = ctx.value(state, operand, site)?;
                if v.shape != shape {
                    return Err(invalid(site));
                }
                value_work(&v.value, &mut ctx.work)?;
                captures.push(SequenceModuleArgument::Copy {
                    shape,
                    value: v.value.clone(),
                });
                prepared.push(Prepared::Copy(v));
            }
            (LocalKind::Owner(owner), CallArg::Take(local)) => {
                let id = ctx.owner(state, *local, false, site)?;
                if !seen.insert(id) || state.live[&id].owner_type() != owner {
                    return Err(invalid(site));
                }
                captures.push(SequenceModuleArgument::Take(snapshot(
                    ctx,
                    id,
                    &state.live[&id],
                    site,
                )?));
                prepared.push(Prepared::Take { local: *local, id });
            }
            (kind, CallArg::Share(local) | CallArg::Mut(local)) => {
                let mode = if matches!(actual, CallArg::Mut(_)) {
                    LoanMode::Exclusive
                } else {
                    LoanMode::Shared
                };
                let Some((expected, shape)) = kind.loan() else {
                    return Err(invalid(site));
                };
                if expected != mode {
                    return Err(invalid(site));
                }
                // Owner-only lookup: no reborrow, forward, alias or
                // borrowing an already suspended or moved-from role.
                let id = ctx.owner(state, *local, mode == LoanMode::Exclusive, site)?;
                if !seen.insert(id) || state.live[&id].owner_type() != OwnerType::vector(shape) {
                    return Err(invalid(site));
                }
                let before = snapshot(ctx, id, &state.live[&id], site)?;
                captures.push(match mode {
                    LoanMode::Shared => SequenceModuleArgument::Share(before),
                    LoanMode::Exclusive => SequenceModuleArgument::Mut(before),
                });
                prepared.push(Prepared::Loan(LoanBinding {
                    lender: LoanPlace {
                        function: boundary.caller.function,
                        activation: boundary.caller.activation,
                        local: *local,
                    },
                    holder: LoanPlace {
                        function: boundary.callee,
                        activation: boundary.activation,
                        local: param,
                    },
                    mode,
                    shape,
                    identity: id,
                }));
            }
            _ => return Err(invalid(site)),
        }
    }
    let mut packets = Vec::new();
    for arg in prepared {
        packets.push(match arg {
            Prepared::Copy(v) => Packet::Copy(v),
            Prepared::Take { local, id } => {
                let buffer = state.live.remove(&id).ok_or_else(|| invalid(site))?;
                state.slots[local] = Some(Slot::Spent);
                Packet::Owner { id, buffer }
            }
            Prepared::Loan(binding) => {
                let buffer = state
                    .live
                    .remove(&binding.identity)
                    .ok_or_else(|| invalid(site))?;
                state.slots[binding.lender.local] = Some(Slot::SuspendedLoan {
                    id: binding.identity,
                    mode: binding.mode,
                    holder: binding.holder,
                });
                Packet::Loan { binding, buffer }
            }
        });
    }
    ctx.invariant(state, site)?;
    Ok((packets, captures))
}

/// Validate that the exact packet about to become a formal is the one
/// captured at the caller, including the complete old owner prefix.
pub(super) fn check_entry_packet(
    ctx: &mut Context<'_>,
    param: LocalId,
    packet: &Packet,
    captured: &SequenceModuleArgument,
    site: SequenceSite,
) -> Result<()> {
    let decl = ctx.locals.get(param).ok_or_else(|| invalid(site))?;
    if decl.mutable {
        return Err(invalid(site));
    }
    let valid = match (decl.kind, packet, captured) {
        (
            LocalKind::Value(shape),
            Packet::Copy(v),
            SequenceModuleArgument::Copy {
                shape: saved_shape,
                value,
            },
        ) if shape == v.shape && shape == *saved_shape => {
            equal_value(&v.value, value, &mut ctx.work)?
        }
        (
            LocalKind::Owner(shape),
            Packet::Owner { id, buffer },
            SequenceModuleArgument::Take(s),
        ) if shape == buffer.owner_type() && shape == s.owner_type() => {
            *id == s.identity
                && buffer.capacity == s.capacity
                && equal_prefix(&buffer.prefix, &s.prefix, &mut ctx.work)?
        }
        (
            kind,
            Packet::Loan { binding, buffer },
            SequenceModuleArgument::Share(s) | SequenceModuleArgument::Mut(s),
        ) if kind.loan() == Some((binding.mode, binding.shape))
            && binding.holder.local == param
            && OwnerType::vector(binding.shape) == buffer.owner_type()
            && OwnerType::vector(binding.shape) == s.owner_type()
            && binding.identity == s.identity
            && matches!(
                (binding.mode, captured),
                (LoanMode::Shared, SequenceModuleArgument::Share(_))
                    | (LoanMode::Exclusive, SequenceModuleArgument::Mut(_))
            ) =>
        {
            buffer.capacity == s.capacity && equal_prefix(&buffer.prefix, &s.prefix, &mut ctx.work)?
        }
        _ => false,
    };
    if valid { Ok(()) } else { Err(invalid(site)) }
}

pub(super) fn bind_value(
    ctx: &mut Context<'_>,
    state: &mut State,
    dest: LocalId,
    packet: Packet,
    site: SequenceSite,
) -> Result<()> {
    match packet {
        Packet::Copy(v) => ctx.write(state, dest, v, site),
        Packet::Owner { id, buffer } => {
            if ctx.owner_type(dest, false, site)? != buffer.owner_type()
                || state.slots[dest].is_some()
                || id >= state.next_id
                || state.live.contains_key(&id)
            {
                return Err(invalid(site));
            }
            state.live.insert(id, buffer);
            state.slots[dest] = Some(Slot::Owner(id));
            Ok(())
        }
        Packet::Loan { binding, buffer } => {
            if ctx
                .locals
                .get(dest)
                .is_none_or(|d| d.mutable || d.kind.loan() != Some((binding.mode, binding.shape)))
                || binding.holder.local != dest
                || OwnerType::vector(binding.shape) != buffer.owner_type()
                || !state.slots.get(dest).is_some_and(Option::is_none)
                || binding.identity >= state.next_id
                || state.live.contains_key(&binding.identity)
            {
                return Err(invalid(site));
            }
            state.live.insert(binding.identity, buffer);
            state.slots[dest] = Some(Slot::Borrowed {
                id: binding.identity,
                mode: binding.mode,
            });
            Ok(())
        }
    }
}

fn captured<'a>(
    function: &SequenceFunction,
    args: &'a [SequenceModuleArgument],
    parameter: LocalId,
    site: SequenceSite,
    work: &mut usize,
) -> Result<&'a SequenceModuleArgument> {
    charge(work, function.params.len())?;
    let pos = function
        .params
        .iter()
        .position(|p| *p == parameter)
        .ok_or_else(|| invalid(site))?;
    args.get(pos).ok_or_else(|| invalid(site))
}

/// Exact immutable entry snapshot for an actual loan formal/mode.
pub(super) fn loan_capture<'a>(
    function: &SequenceFunction,
    args: &'a [SequenceModuleArgument],
    binding: LoanBinding,
    site: SequenceSite,
    work: &mut usize,
) -> Result<&'a SequenceOwnerSnapshot> {
    let snapshot = match (
        binding.mode,
        captured(function, args, binding.holder.local, site, work)?,
    ) {
        (LoanMode::Shared, SequenceModuleArgument::Share(s))
        | (LoanMode::Exclusive, SequenceModuleArgument::Mut(s)) => s,
        _ => return Err(invalid(site)),
    };
    if snapshot.identity != binding.identity
        || snapshot.owner_type() != OwnerType::vector(binding.shape)
    {
        return Err(invalid(site));
    }
    Ok(snapshot)
}

fn owner_arg<'a>(
    function: &SequenceFunction,
    args: &'a [SequenceModuleArgument],
    parameter: LocalId,
    owner_type: OwnerType,
    site: SequenceSite,
    work: &mut usize,
) -> Result<&'a SequenceOwnerSnapshot> {
    match captured(function, args, parameter, site, work)? {
        SequenceModuleArgument::Take(s) if s.owner_type() == owner_type => Ok(s),
        _ => Err(invalid(site)),
    }
}

fn copy_arg<'a>(
    function: &SequenceFunction,
    args: &'a [SequenceModuleArgument],
    parameter: LocalId,
    shape: ShapeId,
    site: SequenceSite,
    work: &mut usize,
) -> Result<&'a Value> {
    match captured(function, args, parameter, site, work)? {
        SequenceModuleArgument::Copy {
            shape: actual,
            value,
        } if *actual == shape => Ok(value),
        _ => Err(invalid(site)),
    }
}

fn copy_term<'a>(
    ctx: &mut Context<'_>,
    function: &SequenceFunction,
    args: &'a [SequenceModuleArgument],
    term: &'a CopyTerm,
    shape: ShapeId,
    site: SequenceSite,
) -> Result<&'a Value> {
    let value = match term {
        CopyTerm::Literal(v) => v,
        CopyTerm::Param(param) => copy_arg(function, args, *param, shape, site, &mut ctx.work)?,
    };
    ctx.validate_value(shape, value, site)?;
    Ok(value)
}

fn equal_value(a: &Value, b: &Value, work: &mut usize) -> Result<bool> {
    value_work(a, work)?;
    value_work(b, work)?;
    Ok(a == b)
}

fn equal_prefix(a: &[Value], b: &[Value], work: &mut usize) -> Result<bool> {
    charge(work, 1)?;
    if a.len() != b.len() {
        return Ok(false);
    }
    for (a, b) in a.iter().zip(b) {
        if !equal_value(a, b, work)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn prefix_holds(
    ctx: &mut Context<'_>,
    function: &SequenceFunction,
    args: &[SequenceModuleArgument],
    actual: &SequenceOwnerSnapshot,
    expected: &PrefixTerm,
    site: SequenceSite,
) -> Result<bool> {
    let shape = actual.shape;
    match expected {
        PrefixTerm::Literal(terms) => {
            if actual.prefix.len() != terms.len() {
                return Ok(false);
            }
            for (a, term) in actual.prefix.iter().zip(terms) {
                let expected = copy_term(ctx, function, args, term, shape, site)?;
                if !equal_value(a, expected, &mut ctx.work)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        PrefixTerm::OldPrefix(param) => {
            let old = owner_arg(
                function,
                args,
                *param,
                actual.owner_type(),
                site,
                &mut ctx.work,
            )?;
            equal_prefix(&actual.prefix, &old.prefix, &mut ctx.work)
        }
        PrefixTerm::Append { owner_param, value } => {
            let old = owner_arg(
                function,
                args,
                *owner_param,
                actual.owner_type(),
                site,
                &mut ctx.work,
            )?;
            let Some((last, prefix)) = actual.prefix.split_last() else {
                return Ok(false);
            };
            if !equal_prefix(prefix, &old.prefix, &mut ctx.work)? {
                return Ok(false);
            }
            let appended = copy_term(ctx, function, args, value, shape, site)?;
            equal_value(last, appended, &mut ctx.work)
        }
    }
}

pub(super) enum ReturnInput<'a> {
    Copy(Option<&'a ir::Operand>),
    Owner(LocalId),
}

use rable_mir::owned_sequence as ir;

/// Materialize the exact actual result but leave a returning owner in
/// its live slot until the provenance and complete state relation hold.
pub(super) fn observe_return(
    ctx: &mut Context<'_>,
    state: &State,
    result: FunctionResult,
    input: &ReturnInput<'_>,
    site: SequenceSite,
) -> Result<SequenceModuleResult> {
    ctx.invariant(state, site)?;
    let owned = state
        .slots
        .iter()
        .flatten()
        .filter(|slot| matches!(slot, Slot::Owner(_)))
        .count();
    match (result, input) {
        (FunctionResult::Unit, ReturnInput::Copy(None)) if owned == 0 => {
            Ok(SequenceModuleResult::Unit)
        }
        (FunctionResult::Copy(shape), ReturnInput::Copy(Some(op))) if owned == 0 => {
            let v = ctx.value(state, op, site)?;
            if v.shape != shape {
                return Err(invalid(site));
            }
            Ok(SequenceModuleResult::Copy {
                shape,
                value: v.value,
            })
        }
        (FunctionResult::Owner(shape), ReturnInput::Owner(local)) if owned == 1 => {
            let id = ctx.owner(state, *local, false, site)?;
            let buffer = &state.live[&id];
            if buffer.owner_type() != shape {
                return Err(invalid(site));
            }
            Ok(SequenceModuleResult::Owner(snapshot(
                ctx, id, buffer, site,
            )?))
        }
        _ if owned != 0 => Err(OwnedSequenceProofError::LiveOwnerAtReturn(site)),
        _ => Err(invalid(site)),
    }
}

pub(super) fn relation_holds(
    ctx: &mut Context<'_>,
    function: &SequenceFunction,
    captures: &[SequenceModuleArgument],
    actual: &SequenceModuleResult,
    frontier: Identity,
    site: SequenceSite,
) -> Result<bool> {
    match (&function.returns, function.result, actual) {
        (ReturnRelation::Unit, FunctionResult::Unit, SequenceModuleResult::Unit) => Ok(true),
        (
            ReturnRelation::Copy(alternatives),
            FunctionResult::Copy(shape),
            SequenceModuleResult::Copy {
                shape: actual_shape,
                value,
            },
        ) if shape == *actual_shape => {
            for alternative in alternatives {
                charge(&mut ctx.work, 1)?;
                let candidate = match alternative {
                    ReturnAlternative::Literal(v) => v,
                    ReturnAlternative::Param(param) => {
                        copy_arg(function, captures, *param, shape, site, &mut ctx.work)?
                    }
                };
                ctx.validate_value(shape, candidate, site)?;
                if equal_value(value, candidate, &mut ctx.work)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        (
            ReturnRelation::Owner(relation),
            FunctionResult::Owner(shape),
            SequenceModuleResult::Owner(actual),
        ) if shape == actual.owner_type() => {
            let origin = match relation.origin {
                OwnerOrigin::Fresh => actual.identity >= frontier,
                OwnerOrigin::TransferParam(param) => {
                    actual.identity
                        == owner_arg(function, captures, param, shape, site, &mut ctx.work)?
                            .identity
                }
            };
            if !origin {
                return Ok(false);
            }
            for expected in &relation.states {
                charge(&mut ctx.work, 1)?;
                let capacity = match expected.capacity {
                    CapacityTerm::Literal(cap) => cap,
                    CapacityTerm::OldCapacity(param) => {
                        owner_arg(function, captures, param, shape, site, &mut ctx.work)?.capacity
                    }
                };
                if actual.capacity == capacity
                    && prefix_holds(ctx, function, captures, actual, &expected.prefix, site)?
                {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        _ => Err(invalid(site)),
    }
}

/// Once the exact relation is true, package the result descriptor or
/// a copy. Nothing can move a snapshot into an actual owner slot.
pub(super) fn complete_return(
    ctx: &mut Context<'_>,
    state: &mut State,
    input: ReturnInput<'_>,
    actual: &SequenceModuleResult,
    site: SequenceSite,
) -> Result<ReturnPacket> {
    let packet = match (input, actual) {
        (ReturnInput::Copy(None), SequenceModuleResult::Unit) => ReturnPacket::Unit,
        (ReturnInput::Copy(Some(_)), SequenceModuleResult::Copy { shape, value }) => {
            value_work(value, &mut ctx.work)?;
            ReturnPacket::Value(Packet::Copy(TypedValue {
                shape: *shape,
                value: value.clone(),
            }))
        }
        (ReturnInput::Owner(local), SequenceModuleResult::Owner(s)) => {
            let id = ctx.owner(state, local, false, site)?;
            let actual = &state.live[&id];
            if id != s.identity
                || actual.owner_type() != s.owner_type()
                || actual.capacity != s.capacity
                || (actual.flavor == OwnerFlavor::Utf8Text
                    && !equal_prefix(&actual.prefix, &s.prefix, &mut ctx.work)?)
            {
                return Err(invalid(site));
            }
            let buffer = state.live.remove(&id).ok_or_else(|| invalid(site))?;
            state.slots[local] = Some(Slot::Spent);
            ReturnPacket::Value(Packet::Owner { id, buffer })
        }
        _ => return Err(invalid(site)),
    };
    if !state.live.is_empty() {
        return Err(OwnedSequenceProofError::LiveOwnerAtReturn(site));
    }
    ctx.invariant(state, site)?;
    Ok(packet)
}

/// The actual backing allocation of a normally completed loan. The
/// snapshot is observation data; restoration moves only buffer.
pub(super) struct ReturnedLoan {
    binding: LoanBinding,
    buffer: Buffer,
    after: SequenceOwnerSnapshot,
}

/// Validate every actual holder and the whole capture relation before
/// extracting any descriptor from the returning frame. Shared storage
/// remains bit-for-bit unchanged as typed values. The first exclusive
/// profile supports only monotone reserve and append, so the complete
/// old prefix is additionally preserved as an exact prefix of the
/// actual current value sequence.
pub(super) fn complete_loan_returns(
    ctx: &mut Context<'_>,
    state: &mut State,
    function: &SequenceFunction,
    captures: &[SequenceModuleArgument],
    bindings: &[LoanBinding],
    site: SequenceSite,
) -> Result<Vec<ReturnedLoan>> {
    let count = state
        .slots
        .iter()
        .flatten()
        .filter(|s| matches!(s, Slot::Borrowed { .. }))
        .count();
    if bindings.len() != count {
        return Err(invalid(site));
    }
    if bindings.is_empty() {
        return Ok(Vec::new());
    }
    charge(&mut ctx.work, state.slots.len() + bindings.len())?;
    ctx.invariant(state, site)?;
    let mut ids = BTreeSet::new();
    let mut holders = BTreeSet::new();
    let mut captured_returns = Vec::new();
    for &binding in bindings {
        let local = binding.holder.local;
        if !ids.insert(binding.identity)
            || !holders.insert(local)
            || ctx
                .locals
                .get(local)
                .is_none_or(|d| d.mutable || d.kind.loan() != Some((binding.mode, binding.shape)))
            || ctx.storage(state, local, false, site)? != binding.identity
        {
            return Err(invalid(site));
        }
        let before = loan_capture(function, captures, binding, site, &mut ctx.work)?;
        let current = state
            .live
            .get(&binding.identity)
            .ok_or_else(|| invalid(site))?;
        let after = snapshot(ctx, binding.identity, current, site)?;
        let preserves = match binding.mode {
            LoanMode::Shared => {
                before.capacity == after.capacity
                    && equal_prefix(&before.prefix, &after.prefix, &mut ctx.work)?
            }
            LoanMode::Exclusive => {
                before.capacity <= after.capacity
                    && before.prefix.len() <= after.prefix.len()
                    && equal_prefix(
                        &before.prefix,
                        &after.prefix[..before.prefix.len()],
                        &mut ctx.work,
                    )?
            }
        };
        if !preserves || after.owner_type() != OwnerType::vector(binding.shape) {
            return Err(invalid(site));
        }
        captured_returns.push((binding, after));
    }
    let mut returned = Vec::new();
    for (binding, after) in captured_returns {
        let buffer = state
            .live
            .remove(&binding.identity)
            .ok_or_else(|| invalid(site))?;
        state.slots[binding.holder.local] = None;
        returned.push(ReturnedLoan {
            binding,
            buffer,
            after,
        });
    }
    ctx.invariant(state, site)?;
    Ok(returned)
}

fn preflight_returned_buffer(
    ctx: &mut Context<'_>,
    buffer: &Buffer,
    site: SequenceSite,
) -> Result<usize> {
    if buffer.prefix.len() as u64 > buffer.capacity
        || buffer.capacity > ctx.max_capacity(buffer.shape, site)?
    {
        return Err(invalid(site));
    }
    for value in &buffer.prefix {
        ctx.validate_value(buffer.shape, value, site)?;
    }
    if buffer.flavor == OwnerFlavor::Utf8Text && !ctx.valid_text_prefix(buffer, site)? {
        return Err(invalid(site));
    }
    let cost = ctx
        .checked
        .shapes
        .get(buffer.shape)
        .ok_or_else(|| invalid(site))?
        .cost;
    (buffer.capacity as usize)
        .checked_mul(cost)
        .ok_or(OwnedSequenceProofError::ResourceLimit)
}

/// Validate the complete result and loan return packet against the actual
/// suspended caller before any caller state changes. Restore the original
/// descriptor into each exact lender slot, then accept the ordinary
/// result. Every other caller slot and descriptor is framed.
pub(super) fn restore_loans_and_result(
    ctx: &mut Context<'_>,
    state: &mut State,
    caller: SequenceModuleSite,
    holder: SequenceModuleSite,
    dest: CallDest,
    packet: ReturnPacket,
    returned: Vec<ReturnedLoan>,
) -> Result<Vec<(LoanBinding, SequenceOwnerSnapshot)>> {
    let site = caller.site;
    charge(&mut ctx.work, state.slots.len() + returned.len())?;
    ctx.invariant(state, site)?;
    let mut lenders = BTreeSet::new();
    let mut ids = BTreeSet::new();
    let mut cells = 0usize;
    for buffer in state.live.values() {
        charge(&mut ctx.work, 1)?;
        let cost = ctx
            .checked
            .shapes
            .get(buffer.shape)
            .ok_or_else(|| invalid(site))?
            .cost;
        cells = cells
            .checked_add(
                (buffer.capacity as usize)
                    .checked_mul(cost)
                    .ok_or(OwnedSequenceProofError::ResourceLimit)?,
            )
            .ok_or(OwnedSequenceProofError::ResourceLimit)?;
    }
    let suspended_count = state
        .slots
        .iter()
        .flatten()
        .filter(|s| matches!(s, Slot::SuspendedLoan { .. }))
        .count();
    if returned.len() != suspended_count {
        return Err(invalid(site));
    }
    for loan in &returned {
        let b = loan.binding;
        let local = b.lender.local;
        if b.lender.function != caller.function
            || b.lender.activation != caller.activation
            || b.holder.function != holder.function
            || b.holder.activation != holder.activation
            || !lenders.insert(local)
            || !ids.insert(b.identity)
            || ctx.owner_type(local, b.mode == LoanMode::Exclusive, site)?
                != OwnerType::vector(b.shape)
            || state.slots.get(local).and_then(Option::as_ref)
                != Some(&Slot::SuspendedLoan {
                    id: b.identity,
                    mode: b.mode,
                    holder: b.holder,
                })
            || state.live.contains_key(&b.identity)
            || b.identity >= state.next_id
            || loan.buffer.owner_type() != OwnerType::vector(b.shape)
            || loan.after.identity != b.identity
            || loan.after.owner_type() != OwnerType::vector(b.shape)
            || loan.buffer.capacity != loan.after.capacity
            || !equal_prefix(&loan.buffer.prefix, &loan.after.prefix, &mut ctx.work)?
        {
            return Err(invalid(site));
        }
        cells = cells
            .checked_add(preflight_returned_buffer(ctx, &loan.buffer, site)?)
            .ok_or(OwnedSequenceProofError::ResourceLimit)?;
    }

    // Preflight the entire result against the unchanged suspended caller,
    // including the absence of an alias with any lender or loan identity.
    match (dest, &packet) {
        (CallDest::Unit, ReturnPacket::Unit) => {}
        (CallDest::Copy(local), ReturnPacket::Value(Packet::Copy(value))) => {
            let decl = ctx.locals.get(local).ok_or_else(|| invalid(site))?;
            if lenders.contains(&local)
                || decl.kind != LocalKind::Value(value.shape)
                || (!decl.mutable && state.slots[local].is_some())
            {
                return Err(invalid(site));
            }
            ctx.validate_value(value.shape, &value.value, site)?;
        }
        (CallDest::Owner(local), ReturnPacket::Value(Packet::Owner { id, buffer })) => {
            if lenders.contains(&local)
                || ids.contains(id)
                || state.live.contains_key(id)
                || *id >= state.next_id
                || ctx.owner_type(local, false, site)? != buffer.owner_type()
                || !state.slots.get(local).is_some_and(Option::is_none)
            {
                return Err(invalid(site));
            }
            cells = cells
                .checked_add(preflight_returned_buffer(ctx, buffer, site)?)
                .ok_or(OwnedSequenceProofError::ResourceLimit)?;
        }
        _ => return Err(invalid(site)),
    }

    let resulting_owners = state
        .live
        .len()
        .checked_add(returned.len())
        .and_then(|n| {
            n.checked_add(usize::from(matches!(
                &packet,
                ReturnPacket::Value(Packet::Owner { .. })
            )))
        })
        .ok_or(OwnedSequenceProofError::ResourceLimit)?;
    if resulting_owners > ctx.checked.peak_owners || cells > ctx.checked.peak_cells {
        return Err(invalid(site));
    }
    // Sole descriptor commit for all loans and the ordinary result.
    let mut restored = Vec::new();
    for loan in returned {
        let b = loan.binding;
        state.live.insert(b.identity, loan.buffer);
        state.slots[b.lender.local] = Some(Slot::Owner(b.identity));
        restored.push((b, loan.after));
    }
    match (dest, packet) {
        (CallDest::Unit, ReturnPacket::Unit) => {}
        (CallDest::Copy(local), ReturnPacket::Value(Packet::Copy(value))) => {
            state.slots[local] = Some(Slot::Value(value));
        }
        (CallDest::Owner(local), ReturnPacket::Value(Packet::Owner { id, buffer })) => {
            state.live.insert(id, buffer);
            state.slots[local] = Some(Slot::Owner(id));
        }
        _ => return Err(invalid(site)),
    }
    ctx.invariant(state, site)?;
    Ok(restored)
}
