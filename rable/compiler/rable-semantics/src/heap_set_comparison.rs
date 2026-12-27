//! Independent source-bound Set comparison. The actual observation must
//! come from the separate Set-mode decoder of the retained image. Never
//! convert Set insertion to MapPut, even for an absent key. This module
//! grants no source/emitter/public/host admission.
use crate::{
    dynamic_map_reference::Snapshot,
    heap_map_comparison::{
        Bindings, ComparisonError, Mismatch, wire_events, wire_mapping, wire_table,
    },
    heap_map_reference::{Completion, HeapMapTier, SLOT_BYTES},
    heap_set_footprint::{
        self as reference, CollectionType, Evaluation, Operation, Outcome, ResultRole, Scalar,
        ScalarKind,
    },
    resource_reference::ReserveResponse,
};
use rable_mir::heap_map_graph::{
    self as graph, SetField, SetGraph, SetOperation as G, SetResultKind, SetReturnValue,
};
use rable_x86_model::{
    HeapMapMode, HeapMapModelRun, HeapMapOperation as M, HeapMapOperationObservation,
    HeapSetKeyKind, HeapSetPlan,
};

fn fail(site: usize, mismatch: Mismatch) -> ComparisonError {
    ComparisonError { site, mismatch }
}
fn slot(n: usize) -> Result<u16, Mismatch> {
    u16::try_from(n).map_err(|_| Mismatch::Catalog)
}
fn kind(catalog: &[CollectionType], owner: usize) -> Result<ScalarKind, Mismatch> {
    match catalog.get(owner) {
        Some(CollectionType::Set { key }) => Ok(*key),
        _ => Err(Mismatch::Catalog),
    }
}
fn key_kind(kind: ScalarKind) -> HeapSetKeyKind {
    match kind {
        ScalarKind::Bool => HeapSetKeyKind::Bool,
        ScalarKind::U8 => HeapSetKeyKind::U8,
        ScalarKind::I16 => HeapSetKeyKind::I16,
        ScalarKind::U64 => HeapSetKeyKind::U64,
    }
}
fn project(op: G) -> Operation {
    match op {
        G::Empty { owner } => Operation::Empty { owner },
        G::Reserve { owner, target, .. } => Operation::Reserve { owner, target },
        G::Insert { owner, key, .. } => Operation::Insert { owner, key },
        G::Contains { owner, key, .. } => Operation::Contains { owner, key },
        G::Remove { owner, key, .. } => Operation::Remove { owner, key },
        G::Move { source, dest } => Operation::Move { source, dest },
        G::Drop { owner } => Operation::Drop { owner },
    }
}
fn result_site(op: G) -> Option<(usize, SetResultKind)> {
    match op {
        G::Reserve { dest, .. } => Some((dest, SetResultKind::Reserve)),
        G::Insert { dest, .. } => Some((dest, SetResultKind::Insert)),
        G::Contains { dest, .. } => Some((dest, SetResultKind::Contains)),
        G::Remove { dest, .. } => Some((dest, SetResultKind::Remove)),
        _ => None,
    }
}
fn role_kind(role: ResultRole) -> SetResultKind {
    match role {
        ResultRole::ReserveStatus(_) => SetResultKind::Reserve,
        ResultRole::InsertStatus(_) => SetResultKind::Insert,
        ResultRole::ContainsPresent(_) => SetResultKind::Contains,
        ResultRole::RemovePresent(_) => SetResultKind::Remove,
    }
}

/// Bind all actual catalog roles to the sealed Set source. The existing
/// frame uses two words per result for geometry compatibility, but a Set
/// result writes only its first word; the hidden word is never a value field.
pub fn compare_set_catalog(graph: &SetGraph, plan: &HeapSetPlan) -> Result<(), ComparisonError> {
    let p = &plan.plan;
    let catalog = graph.owner_types();
    if graph.tier() != graph::HeapMapTier::Slots8
        || catalog.is_empty()
        || p.sites.len() != graph.sites().len()
        || p.owner_slots
            != (0..catalog.len())
                .map(slot)
                .collect::<Result<Vec<_>, _>>()
                .map_err(|m| fail(0, m))?
        || plan.owner_keys
            != (0..catalog.len())
                .map(|i| kind(catalog, i).map(key_kind))
                .collect::<Result<Vec<_>, _>>()
                .map_err(|m| fail(0, m))?
    {
        return Err(fail(0, Mismatch::Catalog));
    }
    let marker = slot(catalog.len() + 2 * graph.result_types().len()).map_err(|m| fail(0, m))?;
    if p.marker_slot != marker || p.slot_words != marker + 1 {
        return Err(fail(0, Mismatch::Catalog));
    }
    for (i, (source, a)) in graph.sites().iter().zip(&p.sites).enumerate() {
        let check = || -> Result<(), Mismatch> {
            if source.span.start >= source.span.end
                || source.span.end > graph.source().len()
                || !graph.source().is_char_boundary(source.span.start)
                || !graph.source().is_char_boundary(source.span.end)
            {
                return Err(Mismatch::Source);
            }
            let (operation, owner, dest) = match source.operation {
                G::Empty { owner } => (M::Create, owner, None),
                G::Reserve { owner, .. } => (M::Reserve, owner, None),
                G::Insert { owner, .. } => (M::SetInsert, owner, None),
                G::Contains { owner, .. } => (M::Get, owner, None),
                G::Remove { owner, .. } => (M::Remove, owner, None),
                G::Move { source, dest } => (M::Move, source, Some(slot(dest)?)),
                G::Drop { owner } => (M::Drop, owner, None),
            };
            let status = if let Some((dest, wanted)) = result_site(source.operation) {
                if graph.result_types().get(dest) != Some(&wanted) {
                    return Err(Mismatch::Catalog);
                }
                Some(slot(catalog.len() + 2 * dest)?)
            } else {
                None
            };
            if a.operation != operation
                || a.owner != slot(owner)?
                || a.dest != dest
                || a.status != status
                || a.value.is_some()
                || a.marker.value != slot(i + 1)?
            {
                return Err(Mismatch::Catalog);
            }
            Ok(())
        };
        check().map_err(|m| fail(i, m))?;
    }
    Ok(())
}

fn raw_snapshot(s: &crate::typed_map_reference::Snapshot) -> Result<Snapshot, Mismatch> {
    reference::raw_snapshot(s).map_err(|_| Mismatch::MappingBytes)
}
fn identity(s: &Snapshot, owner: usize) -> Result<u64, Mismatch> {
    s.owners
        .iter()
        .find(|o| o.place == owner)
        .map(|o| o.identity)
        .ok_or(Mismatch::OwnerBinding)
}
fn state(
    b: &Bindings,
    s: &Snapshot,
    owners: &[(u16, u64)],
    tables: &[rable_x86_model::HeapMapTableState],
    maps: &[rable_x86_model::HeapMapMapping],
) -> Result<(), Mismatch> {
    b.state(
        s,
        owners,
        &tables.iter().map(wire_table).collect::<Vec<_>>(),
        &maps.iter().map(wire_mapping).collect::<Vec<_>>(),
    )
}

// The runtime control ledger is shared with the existing map engine:
// sixteen 32-byte descriptors, then the 8-byte monotonic token frontier.
// First-free row on create, no descriptor writes on pure/element operations
// or denied/no-op reserve; exact volatile stores for create/grow/drop.
// The independent decoder also authenticates which actual row was accessed.
const ROW_BYTES: u16 = 32;
const ROWS: usize = 16;
const COUNTER: u16 = 512;
fn row_for(rows: &[Option<u64>; ROWS], id: u64) -> Result<usize, Mismatch> {
    rows.iter()
        .position(|&x| x == Some(id))
        .ok_or(Mismatch::Descriptor)
}
fn row_base(i: usize) -> Result<u16, Mismatch> {
    slot(i).map(|n| n * ROW_BYTES)
}
fn descriptor(
    expected: &reference::Step,
    before: &Snapshot,
    rows: &mut [Option<u64>; ROWS],
) -> Result<Vec<u16>, Mismatch> {
    match (expected.operation, expected.outcome) {
        (Operation::Empty { .. }, Outcome::Created { identity }) => {
            let row = rows
                .iter()
                .position(Option::is_none)
                .ok_or(Mismatch::Descriptor)?;
            rows[row] = Some(identity);
            let base = row_base(row)?;
            Ok((base..base + ROW_BYTES)
                .chain(COUNTER..COUNTER + 8)
                .collect())
        }
        (Operation::Reserve { owner, .. }, Outcome::Result(ResultRole::ReserveStatus(1))) => {
            let base = row_base(row_for(rows, identity(before, owner)?)?)?;
            Ok((base + 8..base + ROW_BYTES).collect())
        }
        (Operation::Drop { owner }, Outcome::Dropped) => {
            let row = row_for(rows, identity(before, owner)?)?;
            rows[row] = None;
            let base = row_base(row)?;
            Ok((base..base + ROW_BYTES).collect())
        }
        _ => Ok(vec![]),
    }
}

fn compare_records(
    graph: &SetGraph,
    expected: &Evaluation,
    plan: &HeapSetPlan,
    actual: &[HeapMapOperationObservation],
) -> Result<(Bindings, [Option<u64>; ROWS]), ComparisonError> {
    if expected.steps.len() != actual.len() {
        return Err(fail(
            expected.steps.len().min(actual.len()),
            Mismatch::StepCount,
        ));
    }
    let mut b = Bindings::new(HeapMapTier::Slots8);
    let mut rows = [None; ROWS];
    for (i, (want, got)) in expected.steps.iter().zip(actual).enumerate() {
        let mut check = || -> Result<(), Mismatch> {
            let source = graph.sites().get(i).ok_or(Mismatch::Source)?;
            let site = plan.plan.sites.get(i).ok_or(Mismatch::Catalog)?;
            if project(source.operation) != want.operation {
                return Err(Mismatch::Source);
            }
            if usize::try_from(got.site).ok() != Some(i) || got.offset != site.offset {
                return Err(Mismatch::Site);
            }
            let before = raw_snapshot(&want.before)?;
            let after = raw_snapshot(&want.after)?;
            state(
                &b,
                &before,
                &got.owners_before,
                &got.table_before,
                &got.before,
            )?;
            let (expected_kind, args) = match want.operation {
                Operation::Empty { .. } => (M::Create, [0; 4]),
                Operation::Reserve { owner, target } => {
                    (M::Reserve, [b.token(&before, owner)?, target, 0, 0])
                }
                Operation::Insert { owner, key }
                | Operation::Contains { owner, key }
                | Operation::Remove { owner, key } => {
                    let k = kind(graph.owner_types(), owner)?;
                    let word = k.encode(key).map_err(|_| Mismatch::Arguments)?;
                    let operation = match want.operation {
                        Operation::Insert { .. } => M::SetInsert,
                        Operation::Contains { .. } => M::Get,
                        Operation::Remove { .. } => M::Remove,
                        _ => return Err(Mismatch::Kind),
                    };
                    (operation, [b.token(&before, owner)?, word, 0, 0])
                }
                Operation::Move { source, .. } => (M::Move, [b.token(&before, source)?, 0, 0, 0]),
                Operation::Drop { owner } => (M::Drop, [b.token(&before, owner)?, 0, 0, 0]),
            };
            if got.kind != expected_kind {
                return Err(Mismatch::Kind);
            }
            if got.args != args {
                return Err(Mismatch::Arguments);
            }
            match want.outcome {
                Outcome::Created { identity } => {
                    // Runtime starts positive frontier 1; semantic identity
                    // starts 0. Both advance only on successful creation.
                    if identity.checked_add(1) != Some(got.result[0]) {
                        return Err(Mismatch::OwnerBinding);
                    }
                    b.bind_owner(identity, got.result)?;
                }
                Outcome::Result(role) => {
                    let (dest, kind) = result_site(source.operation).ok_or(Mismatch::Catalog)?;
                    if role_kind(role) != kind || graph.result_types().get(dest) != Some(&kind) {
                        return Err(Mismatch::Catalog);
                    }
                    if got.result != role.wire() {
                        return Err(Mismatch::Result);
                    }
                }
                Outcome::Moved => {
                    if got.result != [args[0], 0] {
                        return Err(Mismatch::Result);
                    }
                }
                Outcome::Dropped => {
                    let Operation::Drop { owner } = want.operation else {
                        return Err(Mismatch::Kind);
                    };
                    if got.result != [0, 0] {
                        return Err(Mismatch::Result);
                    }
                    b.retire_owner(identity(&before, owner)?, args[0])?;
                }
            }
            if got.descriptor_writes != descriptor(want, &before, &mut rows)? {
                return Err(Mismatch::Descriptor);
            }
            b.events(&want.events, &wire_events(&got.events))?;
            state(&b, &after, &got.owners_after, &got.table_after, &got.after)?;
            Ok(())
        };
        check().map_err(|m| fail(i, m))?;
    }
    Ok((b, rows))
}

fn return_scalar(graph: &SetGraph, expected: &Evaluation) -> Result<Scalar, Mismatch> {
    match graph.return_value() {
        SetReturnValue::Literal(s) if s.kind() == graph.return_kind() => Ok(s),
        SetReturnValue::Field { result, field } => {
            let mut answer = None;
            for (s, step) in graph.sites().iter().zip(&expected.steps) {
                if result_site(s.operation).is_some_and(|(id, _)| id == result) {
                    let Outcome::Result(role) = step.outcome else {
                        return Err(Mismatch::Result);
                    };
                    let value = match (role, field) {
                        (
                            ResultRole::ReserveStatus(s) | ResultRole::InsertStatus(s),
                            SetField::Status,
                        ) => Scalar::U64(s),
                        (ResultRole::ContainsPresent(p), SetField::Present)
                        | (ResultRole::RemovePresent(p), SetField::Removed) => Scalar::Bool(p),
                        _ => return Err(Mismatch::Result),
                    };
                    if value.kind() != graph.return_kind() || answer.replace(value).is_some() {
                        return Err(Mismatch::Result);
                    }
                }
            }
            answer.ok_or(Mismatch::Result)
        }
        _ => Err(Mismatch::Result),
    }
}

/// Check the exact graph/schedule/independent proof reference against actual
/// decoded Set bytes and operations. Re-evaluate the independent narrow
/// footprint for this row to bind every typed before/after state and event;
/// changing even a duplicate's revision is rejected before decoder matching.
/// The codegen gate must separately retain the exact image and authenticate
/// its RO Set-mode marker through the actual decoder, not a caller label.
pub fn compare_set_machine(
    graph: &SetGraph,
    responses: &[ReserveResponse],
    expected: &Evaluation,
    proof_return: Option<Scalar>,
    plan: &HeapSetPlan,
    actual: &HeapMapModelRun,
) -> Result<(), ComparisonError> {
    compare_set_catalog(graph, plan)?;
    if responses.len() > graph.positive_reserve_sites() {
        return Err(fail(0, Mismatch::AllocationConsumption));
    }
    let ops: Vec<_> = graph.sites().iter().map(|s| project(s.operation)).collect();
    let independent = reference::evaluate(graph.owner_types(), &ops, responses)
        .map_err(|_| fail(0, Mismatch::Source))?;
    if *expected != independent {
        return Err(fail(0, Mismatch::Source));
    }
    match actual {
        HeapMapModelRun::Complete(actual) => {
            if actual.mode != HeapMapMode::Set {
                return Err(fail(0, Mismatch::Mode));
            }
            if actual.tier != HeapMapTier::Slots8 {
                return Err(fail(0, Mismatch::Tier));
            }
            let (_, rows) = compare_records(graph, expected, plan, &actual.operations)?;
            let site = expected.steps.len();
            if expected.completion != Completion::Finished
                || expected.missing.is_some()
                || site != graph.sites().len()
                || rows.iter().any(Option::is_some)
                || actual.operations.last().is_none_or(|o| {
                    !o.owners_after.is_empty() || !o.after.is_empty() || !o.table_after.is_empty()
                })
            {
                return Err(fail(site, Mismatch::Completion));
            }
            if actual.allocations_consumed != expected.allocations_consumed
                || actual.unused_allocations != expected.unused_allocations
            {
                return Err(fail(site, Mismatch::AllocationConsumption));
            }
            let returned = return_scalar(graph, expected).map_err(|m| fail(site, m))?;
            let word = graph
                .return_kind()
                .encode(returned)
                .map_err(|_| fail(site, Mismatch::Result))?;
            if proof_return != Some(returned)
                || word > u64::from(u8::MAX)
                || !graph.allowed_returns().contains(&word)
                || actual.elf.exit_arg != word
                || u64::from(actual.elf.exit) != word
                || actual.elf.instructions == 0
            {
                return Err(fail(site, Mismatch::Result));
            }
        }
        HeapMapModelRun::MissingResponse(actual) => {
            if actual.mode != HeapMapMode::Set {
                return Err(fail(0, Mismatch::Mode));
            }
            if actual.tier != HeapMapTier::Slots8 {
                return Err(fail(0, Mismatch::Tier));
            }
            let (b, _) = compare_records(graph, expected, plan, &actual.operations)?;
            let site = expected.steps.len();
            if proof_return.is_some()
                || expected.completion != (Completion::MissingResponse { site })
                || usize::try_from(actual.site).ok() != Some(site)
            {
                return Err(fail(site, Mismatch::Completion));
            }
            let missing = expected.missing.ok_or(fail(site, Mismatch::Completion))?;
            let plan_site = plan
                .plan
                .sites
                .get(site)
                .ok_or(fail(site, Mismatch::Catalog))?;
            let before = raw_snapshot(
                &expected
                    .steps
                    .last()
                    .ok_or(fail(site, Mismatch::Completion))?
                    .after,
            )
            .map_err(|m| fail(site, m))?;
            let args = [
                b.token(&before, missing.owner).map_err(|m| fail(site, m))?,
                missing.target,
                0,
                0,
            ];
            if actual.offset != plan_site.offset || plan_site.operation != M::Reserve {
                return Err(fail(site, Mismatch::Site));
            }
            if actual.args != args || actual.requested_bytes != missing.target * SLOT_BYTES {
                return Err(fail(site, Mismatch::Arguments));
            }
            if actual.allocations_consumed != expected.allocations_consumed
                || actual.allocations_consumed != responses.len()
                || expected.unused_allocations != 0
            {
                return Err(fail(site, Mismatch::AllocationConsumption));
            }
            state(
                &b,
                &before,
                &actual.owners,
                &actual.tables,
                &actual.mappings,
            )
            .map_err(|m| fail(site, m))?;
        }
    }
    Ok(())
}
