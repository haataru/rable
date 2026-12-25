//! Exact owner transfer packets and immutable entry observations. A
//! snapshot is specification data, never a second owner or address.
use super::super::{Buffer, Slot, TypedValue};
use super::{Context, Identity, OwnedSequenceProofError, SequenceSite, State, charge, value_work};
use rable_mir::LocalId;
use rable_mir::owned_sequence::{
    CallArg, CallDest, CapacityTerm, CopyTerm, FunctionResult, LocalKind, OwnerOrigin, PrefixTerm,
    ReturnAlternative, ReturnRelation, SequenceFunction, ShapeId, Value,
};
use std::collections::BTreeSet;

type Result<T> = super::super::Result<T>;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SequenceOwnerSnapshot {
    pub identity: u64,
    pub shape: ShapeId,
    pub capacity: u64,
    pub prefix: Vec<Value>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SequenceModuleArgument {
    Copy { shape: ShapeId, value: Value },
    Take(SequenceOwnerSnapshot),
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
    Owner { id: Identity, buffer: Buffer },
}

pub(super) enum ReturnPacket {
    Unit,
    Value(Packet),
}

enum Prepared {
    Copy(TypedValue),
    Take { local: LocalId, id: Identity },
}

pub(super) fn owner_bearing(function: &SequenceFunction) -> bool {
    matches!(function.result, FunctionResult::Owner(_))
        || function
            .params
            .iter()
            .any(|id| matches!(function.locals[*id].kind, LocalKind::Owner(_)))
}

fn invalid(site: SequenceSite) -> OwnedSequenceProofError {
    OwnedSequenceProofError::InvalidState(site)
}

fn snapshot(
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
    Ok(SequenceOwnerSnapshot {
        identity: id,
        shape: buffer.shape,
        capacity: buffer.capacity,
        prefix: buffer.prefix.clone(),
    })
}

fn snapshot_work(s: &SequenceOwnerSnapshot, work: &mut usize) -> Result<()> {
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
            SequenceModuleArgument::Take(s) => snapshot_work(s, work)?,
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
/// any descriptor. Only the original owning slots are consumed.
pub(super) fn take_arguments(
    ctx: &mut Context<'_>,
    state: &mut State,
    function: &SequenceFunction,
    args: &[CallArg],
    dest: CallDest,
    site: SequenceSite,
) -> Result<(Vec<Packet>, Vec<SequenceModuleArgument>)> {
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
            if ctx.owner_shape(local, false, site)? != shape || state.slots[local].is_some() {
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
            (LocalKind::Owner(shape), CallArg::Take(local)) => {
                let id = ctx.owner(state, *local, false, site)?;
                if !seen.insert(id) || state.live[&id].shape != shape {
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
        ) if shape == buffer.shape && shape == s.shape => {
            *id == s.identity
                && buffer.capacity == s.capacity
                && equal_prefix(&buffer.prefix, &s.prefix, &mut ctx.work)?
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
            if ctx.owner_shape(dest, false, site)? != buffer.shape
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

fn owner_arg<'a>(
    function: &SequenceFunction,
    args: &'a [SequenceModuleArgument],
    parameter: LocalId,
    shape: ShapeId,
    site: SequenceSite,
    work: &mut usize,
) -> Result<&'a SequenceOwnerSnapshot> {
    match captured(function, args, parameter, site, work)? {
        SequenceModuleArgument::Take(s) if s.shape == shape => Ok(s),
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
            let old = owner_arg(function, args, *param, shape, site, &mut ctx.work)?;
            equal_prefix(&actual.prefix, &old.prefix, &mut ctx.work)
        }
        PrefixTerm::Append { owner_param, value } => {
            let old = owner_arg(function, args, *owner_param, shape, site, &mut ctx.work)?;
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
    match (result, input) {
        (FunctionResult::Unit, ReturnInput::Copy(None)) if state.live.is_empty() => {
            Ok(SequenceModuleResult::Unit)
        }
        (FunctionResult::Copy(shape), ReturnInput::Copy(Some(op))) if state.live.is_empty() => {
            let v = ctx.value(state, op, site)?;
            if v.shape != shape {
                return Err(invalid(site));
            }
            Ok(SequenceModuleResult::Copy {
                shape,
                value: v.value,
            })
        }
        (FunctionResult::Owner(shape), ReturnInput::Owner(local)) if state.live.len() == 1 => {
            let id = ctx.owner(state, *local, false, site)?;
            let buffer = &state.live[&id];
            if buffer.shape != shape {
                return Err(invalid(site));
            }
            Ok(SequenceModuleResult::Owner(snapshot(
                ctx, id, buffer, site,
            )?))
        }
        _ if !state.live.is_empty() => Err(OwnedSequenceProofError::LiveOwnerAtReturn(site)),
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
        ) if shape == actual.shape => {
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
            if id != s.identity {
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
