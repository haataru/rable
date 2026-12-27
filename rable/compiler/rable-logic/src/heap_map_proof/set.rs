//! Exhaustive finite proof for a sealed SetGraph. The elementary raw State
//! supplies common ownership/allocation transitions, not a map source graph.
//! Set insertion is independent and never uses MapPut (duplicate is read-only).
//! Exact footprints are constructed here before independent Store comparison.
use super::{OperationResult, OwnerSnapshot, Slot, State, find, members, vacancy};
use rable_mir::{
    heap_map_graph::{
        self as graph, HeapMapTier, Operation, SetField, SetGraph, SetOperation, SetResultKind,
        SetReturnValue,
    },
    typed_map_scalar::{CollectionType, Scalar, ScalarKind},
};
use rable_semantics::{
    heap_map_reference as footprint, heap_set_footprint as reference,
    resource_reference::ReserveResponse, typed_map_reference as observation,
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SetProofResult {
    ReserveStatus(u64),
    InsertStatus(u64),
    ContainsPresent(bool),
    RemovePresent(bool),
}
impl SetProofResult {
    fn kind(self) -> SetResultKind {
        match self {
            Self::ReserveStatus(_) => SetResultKind::Reserve,
            Self::InsertStatus(_) => SetResultKind::Insert,
            Self::ContainsPresent(_) => SetResultKind::Contains,
            Self::RemovePresent(_) => SetResultKind::Remove,
        }
    }
    fn field(self, field: SetField) -> R<Scalar> {
        match (self, field) {
            (Self::ReserveStatus(s) | Self::InsertStatus(s), SetField::Status) => {
                Ok(Scalar::U64(s))
            }
            (Self::ContainsPresent(p), SetField::Present)
            | (Self::RemovePresent(p), SetField::Removed) => Ok(Scalar::Bool(p)),
            _ => Err(SetProofError::Invariant),
        }
    }
    fn reference(self) -> reference::ResultRole {
        match self {
            Self::ReserveStatus(s) => reference::ResultRole::ReserveStatus(s),
            Self::InsertStatus(s) => reference::ResultRole::InsertStatus(s),
            Self::ContainsPresent(p) => reference::ResultRole::ContainsPresent(p),
            Self::RemovePresent(p) => reference::ResultRole::RemovePresent(p),
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SetProofOutcome {
    Created { identity: u64 },
    Result { dest: usize, result: SetProofResult },
    Moved,
    Dropped,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SetProofStep {
    pub site: usize,
    pub operation: SetOperation,
    pub outcome: SetProofOutcome,
    pub before: observation::Snapshot,
    pub after: observation::Snapshot,
    pub events: Vec<footprint::Event>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SetCompletion {
    Returned(Scalar),
    MissingResponse {
        site: usize,
        owner: usize,
        target: u64,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SetHistory {
    pub responses: Vec<ReserveResponse>,
    pub consumed: usize,
    pub unused: usize,
    pub steps: Vec<SetProofStep>,
    pub completion: SetCompletion,
    pub final_state: observation::Snapshot,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SetProofError {
    Projection(graph::ProjectionError),
    Invariant,
    Refuted {
        responses: Vec<ReserveResponse>,
        returned: Scalar,
    },
    Reference(reference::Error),
    Disagreement {
        history: usize,
        site: Option<usize>,
    },
}
type R<T> = Result<T, SetProofError>;
fn invariant<T>(r: super::R<T>) -> R<T> {
    r.map_err(|_| SetProofError::Invariant)
}

/// Proof, exact source/type graph and independent histories are immutable.
/// No Map Graph/proof conversion, native admission or publication capability.
#[derive(Debug)]
pub struct VerifiedHeapSet {
    graph: SetGraph,
    histories: Vec<SetHistory>,
    references: Vec<reference::Evaluation>,
}
impl VerifiedHeapSet {
    pub fn graph(&self) -> &SetGraph {
        &self.graph
    }
    pub fn histories(&self) -> &[SetHistory] {
        &self.histories
    }
    pub fn references(&self) -> &[reference::Evaluation] {
        &self.references
    }
}
fn key_kind(catalog: &[CollectionType], owner: usize) -> R<ScalarKind> {
    match catalog.get(owner) {
        Some(CollectionType::Set { key }) => Ok(*key),
        _ => Err(SetProofError::Invariant),
    }
}
fn encode(kind: ScalarKind, value: Scalar) -> R<u64> {
    kind.encode(value).map_err(|_| SetProofError::Invariant)
}
fn decode(kind: ScalarKind, word: u64) -> R<Scalar> {
    kind.decode(word).map_err(|_| SetProofError::Invariant)
}
fn result_role(op: SetOperation) -> Option<(usize, SetResultKind)> {
    match op {
        SetOperation::Reserve { dest, .. } => Some((dest, SetResultKind::Reserve)),
        SetOperation::Insert { dest, .. } => Some((dest, SetResultKind::Insert)),
        SetOperation::Contains { dest, .. } => Some((dest, SetResultKind::Contains)),
        SetOperation::Remove { dest, .. } => Some((dest, SetResultKind::Remove)),
        _ => None,
    }
}
fn check_catalog(graph: &SetGraph) -> R<()> {
    let catalog = graph.owner_types();
    if graph.tier() != HeapMapTier::Slots8
        || catalog.is_empty()
        || catalog.len() > graph::MAX_OWNER_LOCALS
        || graph.sites().is_empty()
        || graph.sites().len() > graph::MAX_OPERATIONS
        || graph.positive_reserve_sites() > graph::MAX_POSITIVE_RESERVE_SITES
        || graph.allowed_returns().is_empty()
    {
        return Err(SetProofError::Invariant);
    }
    for &word in graph.allowed_returns() {
        decode(graph.return_kind(), word)?;
    }
    let mut live = BTreeSet::new();
    let (mut owner_count, mut result_count, mut reserves) = (0, 0, 0);
    for site in graph.sites() {
        let span = site.span;
        if span.start >= span.end
            || span.end > graph.source().len()
            || !graph.source().is_char_boundary(span.start)
            || !graph.source().is_char_boundary(span.end)
        {
            return Err(SetProofError::Invariant);
        }
        match site.operation {
            SetOperation::Empty { owner } => {
                key_kind(catalog, owner)?;
                if owner != owner_count || !live.insert(owner) {
                    return Err(SetProofError::Invariant);
                }
                owner_count += 1;
            }
            SetOperation::Move { source, dest } => {
                if dest != owner_count
                    || !live.remove(&source)
                    || !live.insert(dest)
                    || key_kind(catalog, source)? != key_kind(catalog, dest)?
                {
                    return Err(SetProofError::Invariant);
                }
                owner_count += 1;
            }
            SetOperation::Drop { owner } => {
                if !live.remove(&owner) {
                    return Err(SetProofError::Invariant);
                }
            }
            SetOperation::Reserve { owner, target, .. } => {
                if !live.contains(&owner) || !HeapMapTier::Slots8.allows_capacity(target) {
                    return Err(SetProofError::Invariant);
                }
                reserves += usize::from(target > 0);
            }
            SetOperation::Insert { owner, key, .. }
            | SetOperation::Contains { owner, key, .. }
            | SetOperation::Remove { owner, key, .. } => {
                if !live.contains(&owner) {
                    return Err(SetProofError::Invariant);
                }
                encode(key_kind(catalog, owner)?, key)?;
            }
        }
        if live.len() > graph::MAX_LIVE_OWNERS {
            return Err(SetProofError::Invariant);
        }
        if let Some((dest, kind)) = result_role(site.operation) {
            if dest != result_count || graph.result_types().get(dest) != Some(&kind) {
                return Err(SetProofError::Invariant);
            }
            result_count += 1;
        }
    }
    if !live.is_empty()
        || owner_count != catalog.len()
        || result_count != graph.result_types().len()
        || reserves != graph.positive_reserve_sites()
    {
        return Err(SetProofError::Invariant);
    }
    match graph.return_value() {
        SetReturnValue::Literal(value) => {
            encode(graph.return_kind(), value)?;
        }
        SetReturnValue::Field { result, field } => {
            if graph
                .result_types()
                .get(result)
                .and_then(|kind| kind.field_kind(field))
                != Some(graph.return_kind())
            {
                return Err(SetProofError::Invariant);
            }
        }
    }
    Ok(())
}

// Expected footprint derived from the elementary slots, not reference replay.
fn lane(
    events: &mut Vec<footprint::Event>,
    backing: u64,
    index: usize,
    field: u64,
    value: u64,
    write: bool,
) {
    events.push(footprint::Event::Lane {
        backing,
        offset: index as u64 * graph::SLOT_BYTES + field * 8,
        value,
        write,
    });
}
fn scan(events: &mut Vec<footprint::Event>, old: &OwnerSnapshot, key: u64) -> R<Option<usize>> {
    let found = find(&old.slots, key);
    if let Some(backing) = old.backing {
        for (i, slot) in old.slots.iter().enumerate() {
            lane(events, backing, i, 0, slot.tag, false);
            if slot.tag == 1 {
                lane(events, backing, i, 1, slot.key, false);
            }
        }
        if let Some(i) = found {
            lane(events, backing, i, 2, old.slots[i].value, false);
        }
    } else if found.is_some() || !old.slots.is_empty() {
        return Err(SetProofError::Invariant);
    }
    Ok(found)
}
fn vacant_scan(
    events: &mut Vec<footprint::Event>,
    backing: u64,
    slots: &[Slot],
    key: u64,
) -> Option<usize> {
    let n = slots.len();
    if n == 0 {
        return None;
    }
    let home = (key % n as u64) as usize;
    let chosen = vacancy(slots, key);
    let limit = chosen.map_or(n, |i| (n + i - home) % n + 1);
    for delta in 0..limit {
        let i = (home + delta) % n;
        lane(events, backing, i, 0, slots[i].tag, false);
    }
    chosen
}
fn write_insert(events: &mut Vec<footprint::Event>, backing: u64, i: usize, key: u64) {
    lane(events, backing, i, 1, key, true);
    lane(events, backing, i, 2, 0, true);
    lane(events, backing, i, 0, 1, true);
}
fn release(events: &mut Vec<footprint::Event>, old: &OwnerSnapshot) {
    if let Some(backing) = old.backing {
        events.push(footprint::Event::Release {
            backing,
            bytes: old.slots.len() as u64 * graph::SLOT_BYTES,
        });
    }
}
fn growth(events: &mut Vec<footprint::Event>, old: &OwnerSnapshot, next: &OwnerSnapshot) -> R<()> {
    let backing = next.backing.ok_or(SetProofError::Invariant)?;
    if old.backing == Some(backing) || old.identity != next.identity {
        return Err(SetProofError::Invariant);
    }
    let n = next.slots.len();
    events.push(footprint::Event::Allocate {
        bytes: n as u64 * graph::SLOT_BYTES,
        backing: Some(backing),
    });
    let mut replay = vec![Slot::default(); n];
    for i in 0..n {
        for f in 0..3 {
            lane(events, backing, i, f, 0, true);
        }
    }
    if let Some(old_backing) = old.backing {
        for (i, slot) in old.slots.iter().enumerate() {
            lane(events, old_backing, i, 0, slot.tag, false);
            if slot.tag == 1 {
                lane(events, old_backing, i, 1, slot.key, false);
                lane(events, old_backing, i, 2, slot.value, false);
                let j = vacant_scan(events, backing, &replay, slot.key)
                    .ok_or(SetProofError::Invariant)?;
                write_insert(events, backing, j, slot.key);
                replay[j] = *slot;
            }
        }
        release(events, old);
    }
    if replay != next.slots {
        return Err(SetProofError::Invariant);
    }
    Ok(())
}

#[derive(Default)]
struct SetState {
    raw: State,
    witnesses: BTreeMap<u64, CollectionType>,
}
impl SetState {
    fn snapshot(&self, catalog: &[CollectionType]) -> R<observation::Snapshot> {
        invariant(self.raw.check())?;
        if !self.witnesses.keys().copied().eq(0..self.raw.next_owner) {
            return Err(SetProofError::Invariant);
        }
        let raw = self.raw.snapshot();
        let mut owners = Vec::new();
        for owner in raw.owners {
            let collection = self
                .witnesses
                .get(&owner.identity)
                .copied()
                .ok_or(SetProofError::Invariant)?;
            if catalog.get(owner.place) != Some(&collection) {
                return Err(SetProofError::Invariant);
            }
            let kind = key_kind(catalog, owner.place)?;
            let slots = owner
                .slots
                .iter()
                .map(|slot| {
                    if slot.value != 0 {
                        return Err(SetProofError::Invariant);
                    }
                    Ok(observation::Slot {
                        occupied: slot.tag == 1,
                        key: decode(kind, slot.key)?,
                        value: None,
                    })
                })
                .collect::<R<Vec<_>>>()?;
            owners.push(observation::OwnerSnapshot {
                place: owner.place,
                identity: owner.identity,
                backing: owner.backing,
                revision: owner.revision,
                collection,
                slots,
                len: owner.len,
            });
        }
        Ok(observation::Snapshot {
            owners,
            loans: Vec::new(),
            retired_owners: raw.retired_owners,
            retired_backings: raw.retired_backings,
            ended_loans: Vec::new(),
            witnesses: self.witnesses.iter().map(|(&id, &ty)| (id, ty)).collect(),
            next_owner: raw.next_owner,
            next_backing: raw.next_backing,
            next_loan: 0,
        })
    }
    fn common(&mut self, op: Operation, responses: &[ReserveResponse], used: &mut usize) -> R<()> {
        if invariant(self.raw.operation(op, responses, used))?.is_some() {
            return Err(SetProofError::Invariant);
        }
        Ok(())
    }
    fn step(
        &mut self,
        graph: &SetGraph,
        op: SetOperation,
        responses: &[ReserveResponse],
        used: &mut usize,
        events: &mut Vec<footprint::Event>,
    ) -> R<SetProofOutcome> {
        let catalog = graph.owner_types();
        self.snapshot(catalog)?;
        let result = |dest, result| SetProofOutcome::Result { dest, result };
        let outcome = match op {
            SetOperation::Empty { owner } => {
                let identity = self.raw.next_owner;
                self.common(Operation::Empty { owner }, responses, used)?;
                if self
                    .witnesses
                    .insert(
                        identity,
                        *catalog.get(owner).ok_or(SetProofError::Invariant)?,
                    )
                    .is_some()
                {
                    return Err(SetProofError::Invariant);
                }
                SetProofOutcome::Created { identity }
            }
            SetOperation::Move { source, dest } => {
                if key_kind(catalog, source)? != key_kind(catalog, dest)? {
                    return Err(SetProofError::Invariant);
                }
                self.common(Operation::Move { source, dest }, responses, used)?;
                SetProofOutcome::Moved
            }
            SetOperation::Drop { owner } => {
                release(events, invariant(self.raw.owner(owner))?);
                self.common(Operation::Drop { owner }, responses, used)?;
                SetProofOutcome::Dropped
            }
            SetOperation::Reserve {
                owner,
                target,
                dest,
            } => {
                let old = invariant(self.raw.owner(owner))?.clone();
                let Some((actual, OperationResult { status, value: 0 })) =
                    invariant(self.raw.operation(
                        Operation::Reserve {
                            owner,
                            target,
                            dest,
                        },
                        responses,
                        used,
                    ))?
                else {
                    return Err(SetProofError::Invariant);
                };
                if actual != dest {
                    return Err(SetProofError::Invariant);
                }
                let next = invariant(self.raw.owner(owner))?;
                match status {
                    0 if &old == next => (),
                    1 => growth(events, &old, next)?,
                    2 if &old == next => events.push(footprint::Event::Allocate {
                        bytes: target * graph::SLOT_BYTES,
                        backing: None,
                    }),
                    _ => return Err(SetProofError::Invariant),
                }
                result(dest, SetProofResult::ReserveStatus(status))
            }
            SetOperation::Insert { owner, key, dest } => {
                let bits = encode(key_kind(catalog, owner)?, key)?;
                let old = invariant(self.raw.owner(owner))?.clone();
                let found = scan(events, &old, bits)?;
                let mut expected = invariant(members(&old.slots))?;
                let status = if found.is_some() {
                    // No MapPut, no Same-value write, no new revision.
                    1
                } else if let Some(backing) = old.backing {
                    if let Some(i) = vacant_scan(events, backing, &old.slots, bits) {
                        write_insert(events, backing, i, bits);
                        let next = invariant(self.raw.owner_mut(owner))?;
                        next.slots[i] = Slot {
                            tag: 1,
                            key: bits,
                            value: 0,
                        };
                        next.len += 1;
                        next.revision += 1;
                        if expected.insert(bits, 0).is_some() {
                            return Err(SetProofError::Invariant);
                        }
                        0
                    } else {
                        2
                    }
                } else {
                    2
                };
                let next = invariant(self.raw.owner(owner))?;
                if invariant(members(&next.slots))? != expected || (status != 0 && next != &old) {
                    return Err(SetProofError::Invariant);
                }
                result(dest, SetProofResult::InsertStatus(status))
            }
            SetOperation::Contains { owner, key, dest }
            | SetOperation::Remove { owner, key, dest } => {
                let bits = encode(key_kind(catalog, owner)?, key)?;
                let old = invariant(self.raw.owner(owner))?.clone();
                let found = scan(events, &old, bits)?;
                let deleting = matches!(op, SetOperation::Remove { .. });
                let mut expected = invariant(members(&old.slots))?;
                if deleting && let Some(i) = found {
                    let backing = old.backing.ok_or(SetProofError::Invariant)?;
                    lane(events, backing, i, 0, 0, true);
                    let next = invariant(self.raw.owner_mut(owner))?;
                    next.slots[i].tag = 0;
                    next.len -= 1;
                    next.revision += 1;
                    if expected.remove(&bits) != Some(0) {
                        return Err(SetProofError::Invariant);
                    }
                }
                let next = invariant(self.raw.owner(owner))?;
                if invariant(members(&next.slots))? != expected
                    || ((!deleting || found.is_none()) && next != &old)
                {
                    return Err(SetProofError::Invariant);
                }
                result(
                    dest,
                    if deleting {
                        SetProofResult::RemovePresent(found.is_some())
                    } else {
                        SetProofResult::ContainsPresent(found.is_some())
                    },
                )
            }
        };
        self.snapshot(catalog)?;
        Ok(outcome)
    }
}

fn history(graph: &SetGraph, responses: Vec<ReserveResponse>) -> R<SetHistory> {
    let mut state = SetState {
        raw: State {
            tier: HeapMapTier::Slots8,
            ..State::default()
        },
        ..SetState::default()
    };
    let mut consumed = 0;
    let mut steps = Vec::new();
    let mut results = vec![None; graph.result_types().len()];
    for (site, source) in graph.sites().iter().enumerate() {
        let op = source.operation;
        let before = state.snapshot(graph.owner_types())?;
        if let SetOperation::Reserve { owner, target, .. } = op
            && target > invariant(state.raw.owner(owner))?.slots.len() as u64
            && consumed == responses.len()
        {
            return Ok(SetHistory {
                responses,
                consumed,
                unused: 0,
                steps,
                completion: SetCompletion::MissingResponse {
                    site,
                    owner,
                    target,
                },
                final_state: before,
            });
        }
        let mut events = Vec::new();
        let outcome = state.step(graph, op, &responses, &mut consumed, &mut events)?;
        match (result_role(op), outcome) {
            (Some((expected, kind)), SetProofOutcome::Result { dest, result })
                if expected == dest && kind == result.kind() =>
            {
                if results
                    .get_mut(dest)
                    .ok_or(SetProofError::Invariant)?
                    .replace(result)
                    .is_some()
                {
                    return Err(SetProofError::Invariant);
                }
            }
            (
                None,
                SetProofOutcome::Created { .. } | SetProofOutcome::Moved | SetProofOutcome::Dropped,
            ) => (),
            _ => return Err(SetProofError::Invariant),
        }
        steps.push(SetProofStep {
            site,
            operation: op,
            outcome,
            before,
            after: state.snapshot(graph.owner_types())?,
            events,
        });
    }
    if !state.raw.owners.is_empty() || results.iter().any(Option::is_none) {
        return Err(SetProofError::Invariant);
    }
    let returned = match graph.return_value() {
        SetReturnValue::Literal(value) => value,
        SetReturnValue::Field { result, field } => results
            .get(result)
            .copied()
            .flatten()
            .ok_or(SetProofError::Invariant)?
            .field(field)?,
    };
    if !graph
        .allowed_returns()
        .contains(&encode(graph.return_kind(), returned)?)
    {
        return Err(SetProofError::Refuted {
            responses,
            returned,
        });
    }
    let unused = responses
        .len()
        .checked_sub(consumed)
        .ok_or(SetProofError::Invariant)?;
    Ok(SetHistory {
        responses,
        consumed,
        unused,
        steps,
        completion: SetCompletion::Returned(returned),
        final_state: state.snapshot(graph.owner_types())?,
    })
}
fn reference_op(op: SetOperation) -> reference::Operation {
    match op {
        SetOperation::Empty { owner } => reference::Operation::Empty { owner },
        SetOperation::Reserve { owner, target, .. } => {
            reference::Operation::Reserve { owner, target }
        }
        SetOperation::Insert { owner, key, .. } => reference::Operation::Insert { owner, key },
        SetOperation::Contains { owner, key, .. } => reference::Operation::Contains { owner, key },
        SetOperation::Remove { owner, key, .. } => reference::Operation::Remove { owner, key },
        SetOperation::Move { source, dest } => reference::Operation::Move { source, dest },
        SetOperation::Drop { owner } => reference::Operation::Drop { owner },
    }
}
fn compare(graph: &SetGraph, h: &SetHistory, r: &reference::Evaluation, index: usize) -> R<()> {
    let mismatch = |site| SetProofError::Disagreement {
        history: index,
        site,
    };
    if h.consumed != r.allocations_consumed
        || h.unused != r.unused_allocations
        || h.steps.len() != r.steps.len()
    {
        return Err(mismatch(None));
    }
    let mut results = vec![None; graph.result_types().len()];
    for (site, (proof, expected)) in h.steps.iter().zip(&r.steps).enumerate() {
        if proof.site != site
            || graph
                .sites()
                .get(site)
                .is_none_or(|s| s.operation != proof.operation)
            || reference_op(proof.operation) != expected.operation
            || proof.before != expected.before
            || proof.after != expected.after
            || proof.events != expected.events
        {
            return Err(mismatch(Some(site)));
        }
        match (proof.outcome, expected.outcome) {
            (
                SetProofOutcome::Created { identity },
                reference::Outcome::Created { identity: other },
            ) if identity == other => (),
            (SetProofOutcome::Moved, reference::Outcome::Moved)
            | (SetProofOutcome::Dropped, reference::Outcome::Dropped) => (),
            (SetProofOutcome::Result { dest, result }, reference::Outcome::Result(role))
                if result.reference() == role =>
            {
                if results
                    .get_mut(dest)
                    .ok_or_else(|| mismatch(Some(site)))?
                    .replace(role.scalar())
                    .is_some()
                {
                    return Err(mismatch(Some(site)));
                }
            }
            _ => return Err(mismatch(Some(site))),
        }
    }
    if r.steps.last().is_none_or(|s| s.after != h.final_state) {
        return Err(mismatch(None));
    }
    match (h.completion, r.completion, r.missing) {
        (SetCompletion::Returned(value), footprint::Completion::Finished, None) => {
            if results.iter().any(Option::is_none)
                || !h.final_state.owners.is_empty()
                || h.steps.len() != graph.sites().len()
            {
                return Err(mismatch(None));
            }
            let returned = match graph.return_value() {
                SetReturnValue::Literal(v) => v,
                SetReturnValue::Field { result, field } => {
                    if graph
                        .result_types()
                        .get(result)
                        .and_then(|kind| kind.field_kind(field))
                        != Some(graph.return_kind())
                    {
                        return Err(mismatch(None));
                    }
                    results
                        .get(result)
                        .copied()
                        .flatten()
                        .ok_or_else(|| mismatch(None))?
                }
            };
            if returned != value {
                return Err(mismatch(None));
            }
        }
        (
            SetCompletion::MissingResponse {
                site,
                owner,
                target,
            },
            footprint::Completion::MissingResponse { site: actual },
            Some(footprint::MissingBoundary {
                owner: actual_owner,
                target: actual_target,
            }),
        ) if site == actual
            && owner == actual_owner
            && target == actual_target
            && site == h.steps.len()
            && h.consumed == h.responses.len()
            && h.unused == 0 =>
        {
            ()
        }
        _ => return Err(mismatch(None)),
    }
    Ok(())
}

/// Proof exhaustively checks every full and shorter response history, then
/// independently replays the sealed set operations through the typed Store
/// footprint. No source-to-map conversion and no native side effects.
pub fn verify_set(source: &str) -> R<VerifiedHeapSet> {
    let graph = graph::lower_set_source(source).map_err(SetProofError::Projection)?;
    check_catalog(&graph)?;
    let mut histories = Vec::new();
    for len in 0..=graph.positive_reserve_sites() {
        for mask in 0..(1usize << len) {
            let responses = (0..len)
                .map(|bit| {
                    if mask & (1 << bit) == 0 {
                        ReserveResponse::Available
                    } else {
                        ReserveResponse::Denied
                    }
                })
                .collect();
            histories.push(history(&graph, responses)?);
        }
    }
    if !histories
        .iter()
        .any(|h| matches!(h.completion, SetCompletion::Returned(_)))
        || histories
            .iter()
            .filter(|h| h.responses.len() == graph.positive_reserve_sites())
            .any(|h| !matches!(h.completion, SetCompletion::Returned(_)))
    {
        return Err(SetProofError::Invariant);
    }
    let ops: Vec<_> = graph
        .sites()
        .iter()
        .map(|s| reference_op(s.operation))
        .collect();
    let mut references = Vec::new();
    for (i, h) in histories.iter().enumerate() {
        let expected = reference::evaluate(graph.owner_types(), &ops, &h.responses)
            .map_err(SetProofError::Reference)?;
        compare(&graph, h, &expected, i)?;
        references.push(expected);
    }
    Ok(VerifiedHeapSet {
        graph,
        histories,
        references,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn set_proof_denies_duplicate_write_or_forged_neutral_witness() {
        let source = r#"#[verified] fn main()->bool effects [Alloc] ensures { result==false || result==true } {
            let mut s:HashSet<u8> = set_empty();
            let r:SetReserveResult = set_try_reserve(&mut s,2);
            let i:SetInsertResult = set_insert(&mut s,cast::<u8>(1));
            let dup:SetInsertResult = set_insert(&mut s,cast::<u8>(1));
            let d:SetRemove = set_remove(&mut s,cast::<u8>(1));
            set_drop(s);
            return d.removed;
        }"#;
        let verified = verify_set(source).unwrap();
        let mut actual = verified.histories()[1].clone();
        let reference = &verified.references()[1];
        actual.steps[3].events.push(footprint::Event::Lane {
            backing: 0,
            offset: 24 + 16,
            value: 0,
            write: true,
        });
        assert!(compare(verified.graph(), &actual, reference, 1).is_err());
        let mut actual = verified.histories()[1].clone();
        actual.steps[4].after.owners[0].slots[1].value = Some(Scalar::U64(0));
        assert!(compare(verified.graph(), &actual, reference, 1).is_err());
        let mut actual = verified.histories()[1].clone();
        actual.steps[3].after.owners[0].revision += 1;
        assert!(compare(verified.graph(), &actual, reference, 1).is_err());
    }
}
