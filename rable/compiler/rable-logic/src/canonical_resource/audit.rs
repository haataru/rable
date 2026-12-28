//! Independent structural audit of the closed resource reference trace.
//! Does not evaluate source arithmetic or grant a native observation token.
use super::CanonicalResourceError as Error;
use rable_mir::{
    canonical_program::{CallKind, CanonicalProgram},
    resource_program::{CallArg, CallDest, LocalKind, Operand, ParamMode, ResourceOp, ScalarType},
};
use rable_semantics::{
    byte_vec::Value,
    resource_reference::{
        Argument, BufferSnapshot, CanonicalDetailedReport, Completion, Event, Identity, Incomplete,
        OrdinaryCallEvent, Permission, ReserveResponse, ReturnValue,
    },
};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, Error>;
fn need(ok: bool) -> R<()> {
    if ok { Ok(()) } else { Err(Error::Boundary) }
}
fn scalar_type(value: Value) -> Option<ScalarType> {
    match value {
        Value::U8(_) => Some(ScalarType::U8),
        Value::U64(_) => Some(ScalarType::U64),
        Value::Bool(_) => Some(ScalarType::Bool),
        Value::Unit => None,
    }
}
fn operand_matches(
    function: &rable_mir::resource_program::ResourceFunction,
    operand: Operand,
    value: Value,
) -> bool {
    match operand {
        Operand::U8(n) => value == Value::U8(n),
        Operand::U64(n) => value == Value::U64(n),
        Operand::Bool(b) => value == Value::Bool(b),
        Operand::Local(id) => {
            // Dynamic values were observed by the actual reference frame.
            // Rebind the exact local type here, not a second fabricated value.
            function.locals.get(id).is_some_and(|l| {
                scalar_type(value).is_some_and(|ty| l.kind == LocalKind::Scalar(ty))
            })
        }
    }
}

fn call(
    graph: &CanonicalProgram,
    event: &OrdinaryCallEvent,
    stack: &[(u64, usize)],
    live: &BTreeMap<Identity, BufferSnapshot>,
    seen: &mut BTreeSet<(u64, usize, usize)>,
) -> R<()> {
    need(
        stack.last() == Some(&(event.activation, event.site.caller))
            && event.site.kind == CallKind::ResourceToPure
            && graph.calls().contains(&event.site)
            && seen.insert((event.activation, event.site.block, event.site.operation))
            && event.ordinary_fuel_used > 0
            && live.values().eq(&event.live),
    )?;
    let function = graph
        .resource_function(event.site.caller)
        .ok_or(Error::Boundary)?;
    let Some(ResourceOp::Call {
        callee,
        args,
        dest: CallDest::Scalar(dest),
    }) = function
        .blocks
        .get(event.site.block)
        .and_then(|b| b.ops.get(event.site.operation))
    else {
        return Err(Error::Boundary);
    };
    need(
        *callee == event.site.callee && *dest == event.dest && args.len() == event.arguments.len(),
    )?;
    for (arg, &value) in args.iter().zip(&event.arguments) {
        let CallArg::Scalar(operand) = *arg else {
            return Err(Error::Boundary);
        };
        need(operand_matches(function, operand, value))?;
    }
    need(function.locals.get(event.dest).is_some_and(|l| {
        scalar_type(event.result).is_some_and(|ty| l.kind == LocalKind::Scalar(ty))
    }))
}

fn at_live(live: &BTreeMap<Identity, BufferSnapshot>, value: &BufferSnapshot) -> R<()> {
    need(live.get(&value.id) == Some(value))
}

fn source_missing(
    graph: &CanonicalProgram,
    observation: &CanonicalDetailedReport,
    stack: &[(u64, usize)],
    live: &BTreeMap<Identity, BufferSnapshot>,
    tracked: &BTreeMap<(u64, usize), Identity>,
) -> R<()> {
    let boundary = observation
        .missing_reserve
        .as_ref()
        .ok_or(Error::Boundary)?;
    need(
        stack.last() == Some(&(boundary.activation, boundary.function))
            && boundary.target > boundary.before.capacity
            && boundary.target <= rable_mir::resource_program::MAX_CAPACITY,
    )?;
    at_live(live, &boundary.before)?;
    if let Some(id) = tracked.get(&(boundary.activation, boundary.owner)) {
        need(*id == boundary.before.id)?;
    }
    let function = graph
        .resource_function(boundary.function)
        .ok_or(Error::Boundary)?;
    let Some(ResourceOp::ReserveTo {
        owner,
        capacity,
        success,
    }) = function
        .blocks
        .get(boundary.block)
        .and_then(|b| b.ops.get(boundary.instruction))
    else {
        return Err(Error::Boundary);
    };
    need(
        *owner == boundary.owner
            && *success == boundary.success
            && operand_matches(function, *capacity, Value::U64(boundary.target))
            && function
                .locals
                .get(*success)
                .is_some_and(|l| l.kind == LocalKind::Scalar(ScalarType::Bool)),
    )
}

/// Reconstruct detached live contents and activation chronology from the
/// independent reference's ordinary events. Require exact allocation
/// response sequence, actual call catalog/destination/literal arguments,
/// and exact missing reserve source role. Dynamic scalar values remain
/// the reference machine's actual operands and independent ordinary proof.
pub(super) fn check_history(
    graph: &CanonicalProgram,
    responses: &[ReserveResponse],
    observation: &CanonicalDetailedReport,
) -> R<()> {
    let report = &observation.resource.report;
    let mut stack = Vec::new();
    let mut activations = BTreeSet::new();
    let mut created = BTreeSet::new();
    let mut seen_calls = BTreeSet::new();
    let mut live = BTreeMap::new();
    // Actual Enter/Move events identify known owner-local roles. Empty
    // events lack source coordinates in the legacy trace, so never guess
    // their local identity from allocation order.
    let mut tracked = BTreeMap::new();
    let mut response_index = 0usize;
    let mut call_index = 0usize;
    let mut root_result = None;
    let mut peak_owners = 0usize;
    let mut peak_capacity = 0u64;
    for index in 0..=report.events.len() {
        // Reads and ordinary calls can share a legacy event position.
        // Ordinary calls retain exact order in the observed vector.
        while let Some(event) = observation.ordinary_calls.get(call_index) {
            if event.legacy_events_before != index {
                need(event.legacy_events_before > index)?;
                break;
            }
            call(graph, event, &stack, &live, &mut seen_calls)?;
            call_index += 1;
        }
        let Some(event) = report.events.get(index) else {
            break;
        };
        if !matches!(event, Event::Enter { .. }) {
            need(!stack.is_empty())?;
        }
        match event {
            Event::Enter {
                activation,
                function,
                arguments,
            } => {
                need(
                    graph.resource_function(*function).is_some()
                        && activations.insert(*activation)
                        && (!stack.is_empty() || (index == 0 && *function == graph.entry_id())),
                )?;
                let declaration = graph.resource_function(*function).ok_or(Error::Boundary)?;
                need(arguments.len() == declaration.params.len())?;
                for (arg, param) in arguments.iter().zip(&declaration.params) {
                    need(match (arg, param.mode) {
                        (Argument::Scalar(v), ParamMode::Scalar(ty)) => scalar_type(*v) == Some(ty),
                        (Argument::Take(_), ParamMode::Take)
                        | (Argument::Borrow(Permission::Shared, _), ParamMode::Share)
                        | (Argument::Borrow(Permission::Exclusive, _), ParamMode::Mut) => true,
                        _ => false,
                    })?;
                    if let Argument::Take(snapshot) | Argument::Borrow(_, snapshot) = arg {
                        at_live(&live, snapshot)?;
                        if matches!(arg, Argument::Take(_)) {
                            tracked.retain(|_, id| *id != snapshot.id);
                        }
                        need(
                            tracked
                                .insert((*activation, param.local), snapshot.id)
                                .is_none(),
                        )?;
                    }
                }
                stack.push((*activation, *function));
            }
            Event::Empty(snapshot) => {
                need(
                    !stack.is_empty()
                        && snapshot.capacity == 0
                        && snapshot.bytes.is_empty()
                        && created.insert(snapshot.id)
                        && live.insert(snapshot.id, snapshot.clone()).is_none(),
                )?;
            }
            Event::Move {
                activation,
                source,
                dest,
                id,
            } => {
                need(
                    stack.last().is_some_and(|(active, _)| active == activation)
                        && live.contains_key(id),
                )?;
                if let Some(previous) = tracked.remove(&(*activation, *source)) {
                    need(previous == *id)?;
                }
                need(tracked.insert((*activation, *dest), *id).is_none())?;
            }
            Event::Reserve {
                target,
                response,
                before,
                after,
                success,
            } => {
                at_live(&live, before)?;
                need(
                    *target <= rable_mir::resource_program::MAX_CAPACITY
                        && before.id == after.id
                        && before.bytes == after.bytes,
                )?;
                if *target > before.capacity {
                    let actual = *response.as_ref().ok_or(Error::Boundary)?;
                    need(responses.get(response_index) == Some(&actual))?;
                    response_index += 1;
                    match actual {
                        ReserveResponse::Available => need(*success && after.capacity == *target)?,
                        ReserveResponse::Denied => need(!*success && before == after)?,
                    }
                } else {
                    need(response.is_none() && *success && before == after)?;
                }
                live.insert(after.id, after.clone());
            }
            Event::Push {
                byte,
                before,
                after,
                success,
            } => {
                at_live(&live, before)?;
                need(before.id == after.id && before.capacity == after.capacity)?;
                if *success {
                    need(
                        before.bytes.len() < before.capacity as usize
                            && after.bytes.len() == before.bytes.len() + 1
                            && after.bytes.starts_with(&before.bytes)
                            && after.bytes.last() == Some(byte),
                    )?;
                } else {
                    need(before.bytes.len() == before.capacity as usize && before == after)?;
                }
                live.insert(after.id, after.clone());
            }
            Event::Drop(snapshot) => {
                at_live(&live, snapshot)?;
                live.remove(&snapshot.id);
                tracked.retain(|_, id| *id != snapshot.id);
            }
            Event::Return {
                activation,
                function,
                result,
                borrowed,
            } => {
                need(stack.pop() == Some((*activation, *function)))?;
                if stack.is_empty() {
                    let ReturnValue::Scalar(value) = result else {
                        return Err(Error::Boundary);
                    };
                    need(root_result.replace(*value).is_none())?;
                }
                tracked.retain(|(active, _), _| active != activation);
                if let ReturnValue::Owner(snapshot) = result {
                    at_live(&live, snapshot)?;
                }
                for snapshot in borrowed {
                    at_live(&live, snapshot)?;
                }
            }
        }
        peak_owners = peak_owners.max(live.len());
        peak_capacity = peak_capacity.max(live.values().map(|b| b.capacity).sum());
    }
    need(
        call_index == observation.ordinary_calls.len()
            && response_index == responses.len()
            && response_index == report.reserves_consumed
            && live.values().eq(&report.live)
            && peak_owners == report.peak_owners
            && peak_capacity == report.peak_capacity,
    )?;
    match report.completion {
        Completion::Returned(value) => need(
            stack.is_empty()
                && live.is_empty()
                && observation.missing_reserve.is_none()
                && root_result == Some(value),
        ),
        Completion::Incomplete(Incomplete::MissingReserveResponse) => {
            need(root_result.is_none())?;
            source_missing(graph, observation, &stack, &live, &tracked)
        }
        _ => Err(Error::Boundary),
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        canonical_pure::verify_canonical_pure, canonical_resource::verify_canonical_resource,
    };

    const SOURCE: &str =
        include_str!("../../../rable-semantics/tests/fixtures/canonical_resource_nested.rb");

    #[test]
    fn malformed_missing_boundary_cannot_relabel_source_site_owner_or_peer() {
        let graph = rable_mir::canonical_program::lower_source(SOURCE).unwrap();
        let pure = verify_canonical_pure(&graph).unwrap();
        let proof = verify_canonical_resource(&pure).unwrap();
        let schedule = [ReserveResponse::Available, ReserveResponse::Available];
        let exact = proof
            .histories()
            .iter()
            .find(|h| h.responses() == schedule)
            .unwrap()
            .observation();
        check_history(&graph, &schedule, exact).unwrap();
        for change in 0..6 {
            let mut bad = exact.clone();
            let boundary = bad.missing_reserve.as_mut().unwrap();
            match change {
                0 => boundary.activation = 99,
                1 => boundary.function = graph.entry_id(),
                2 => boundary.instruction = usize::MAX,
                3 => boundary.owner = usize::MAX,
                4 => boundary.success = usize::MAX,
                5 => boundary.before = bad.resource.report.live[1].clone(),
                _ => unreachable!(),
            }
            assert!(
                check_history(&graph, &schedule, &bad).is_err(),
                "change {change}"
            );
        }
        let first = proof
            .histories()
            .iter()
            .find(|h| h.responses().is_empty())
            .unwrap()
            .observation();
        let mut bad = first.clone();
        bad.missing_reserve.as_mut().unwrap().target += 1;
        assert!(check_history(&graph, &[], &bad).is_err());
    }

    #[test]
    fn ordinary_call_chronology_destination_peer_and_duplicates_are_exact() {
        let graph = rable_mir::canonical_program::lower_source(SOURCE).unwrap();
        let pure = verify_canonical_pure(&graph).unwrap();
        let proof = verify_canonical_resource(&pure).unwrap();
        let schedule = [ReserveResponse::Available; 3];
        let exact = proof
            .histories()
            .iter()
            .find(|h| h.responses() == schedule)
            .unwrap()
            .observation();
        check_history(&graph, &schedule, exact).unwrap();
        for change in 0..6 {
            let mut bad = exact.clone();
            match change {
                0 => bad.ordinary_calls[0].dest = usize::MAX,
                1 => bad.ordinary_calls[0].activation = 99,
                2 => bad.ordinary_calls[0].legacy_events_before = 0,
                3 => bad.ordinary_calls[0].live.reverse(),
                4 => bad
                    .ordinary_calls
                    .insert(1, exact.ordinary_calls[0].clone()),
                5 => bad.ordinary_calls[0].result = Value::Bool(true),
                _ => unreachable!(),
            }
            assert!(
                check_history(&graph, &schedule, &bad).is_err(),
                "change {change}"
            );
        }
    }
}
