//! Independent finite proof of the closed borrowed Map iterator graph.
//! Elementary map State transitions are reused; loan identity/frozen owner,
//! cursor position and exact lane chronology are proved independently of
//! the typed Store/opaque cursor reference. No target execution/admission.
use super::{
    OperationResult, OwnerSnapshot, Slot, find, ids_are_partitioned,
    typed::{ProofState, role, typed_pair},
    vacancy,
};
use rable_mir::{
    heap_map_graph::{
        self as graph, MapIteratorField as F, MapIteratorGraph, MapIteratorOperation as I,
        MapIteratorResultKind as K, MapIteratorReturnValue, Operation as M, TypedResultKind,
    },
    owned_sequence::LoanMode,
    typed_map_scalar::{CollectionType, Scalar, ScalarKind},
};
use rable_semantics::{
    dynamic_map_reference::LoanSnapshot,
    heap_map_reference::Event,
    map_iterator_footprint::{self as reference, Completion, CursorState, IteratorResult, Outcome},
    resource_reference::ReserveResponse,
    typed_heap_map_bridge::TypedResult,
    typed_map_reference as typed,
};
use std::collections::BTreeSet;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MapIteratorProofStep {
    pub site: usize,
    pub operation: I,
    pub before: typed::Snapshot,
    pub after: typed::Snapshot,
    pub cursor_before: Option<CursorState>,
    pub cursor_after: Option<CursorState>,
    pub outcome: Outcome,
    pub events: Vec<Event>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MapIteratorProofHistory {
    pub responses: Vec<ReserveResponse>,
    pub consumed: usize,
    pub unused: usize,
    pub steps: Vec<MapIteratorProofStep>,
    pub completion: Completion,
    pub final_state: typed::Snapshot,
    pub final_cursor: Option<CursorState>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MapIteratorProofError {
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
type R<T> = Result<T, MapIteratorProofError>;
const INV: MapIteratorProofError = MapIteratorProofError::Invariant;

/// The sole constructor below seals the exact graph, elementary proof and
/// independently replayed reference histories together. No conversion to
/// legacy Graph or to a raw/public/native admission proof.
#[derive(Debug)]
pub struct VerifiedMapIterator {
    graph: MapIteratorGraph,
    histories: Vec<MapIteratorProofHistory>,
    references: Vec<reference::Evaluation>,
}
impl VerifiedMapIterator {
    pub fn graph(&self) -> &MapIteratorGraph {
        &self.graph
    }
    pub fn histories(&self) -> &[MapIteratorProofHistory] {
        &self.histories
    }
    pub fn references(&self) -> &[reference::Evaluation] {
        &self.references
    }
}
fn decode(kind: ScalarKind, word: u64) -> R<Scalar> {
    kind.decode(word).map_err(|_| INV)
}
fn shape(graph: &MapIteratorGraph, owner: usize) -> R<(ScalarKind, ScalarKind)> {
    match graph.owner_types().get(owner) {
        Some(CollectionType::Map { key, value }) => Ok((*key, *value)),
        _ => Err(INV),
    }
}
fn holder(graph: &MapIteratorGraph, cursor: usize) -> R<usize> {
    graph.owner_types().len().checked_add(cursor).ok_or(INV)
}

/// Recheck the entire stored graph before every finite allocation prefix.
/// This catalog never uses the independent reference's lowerer or validator.
fn check_catalog(graph: &MapIteratorGraph) -> R<()> {
    if graph.tier() != graph::HeapMapTier::Slots8
        || graph.owner_types().is_empty()
        || graph.owner_types().len() > graph::MAX_OWNER_LOCALS
        || graph.sites().len() > graph::MAX_OPERATIONS
        || graph.cursors().is_empty()
        || graph.cursors().len() > graph::MAX_MAP_CURSOR_ACTIVATIONS
        || graph.positive_reserve_sites() > graph::MAX_POSITIVE_RESERVE_SITES
        || graph.allowed_returns().is_empty()
    {
        return Err(INV);
    }
    for &w in graph.allowed_returns() {
        decode(graph.return_kind(), w)?;
    }
    let mut live = BTreeSet::new();
    let mut owners = 0;
    let mut cursors = 0;
    let mut reserves = 0;
    let mut next_result = 0;
    let mut active: Option<(usize, usize, usize)> = None; // cursor,owner,next_count
    let mut result = |id, kind| {
        if id != next_result || graph.result_types().get(id) != Some(&kind) {
            return Err(INV);
        }
        next_result += 1;
        Ok(())
    };
    let direct = |live: &BTreeSet<usize>, active: Option<(usize, usize, usize)>, owner| {
        if !live.contains(&owner) || active.is_some_and(|(_, l, _)| l == owner) {
            Err(INV)
        } else {
            Ok(())
        }
    };
    for s in graph.sites() {
        let span = s.span;
        if span.start >= span.end || graph.source().get(span.start..span.end).is_none() {
            return Err(INV);
        }
        match s.operation {
            I::Map(M::Empty { owner }) => {
                shape(graph, owner)?;
                if owner != owners || !live.insert(owner) {
                    return Err(INV);
                }
                owners += 1;
            }
            I::Map(M::Move { source, dest }) => {
                direct(&live, active, source)?;
                if dest != owners
                    || shape(graph, source)? != shape(graph, dest)?
                    || !live.remove(&source)
                    || !live.insert(dest)
                {
                    return Err(INV);
                }
                owners += 1;
            }
            I::Map(M::Drop { owner }) => {
                direct(&live, active, owner)?;
                if !live.remove(&owner) {
                    return Err(INV);
                }
            }
            I::Map(M::Reserve {
                owner,
                target,
                dest,
            }) => {
                direct(&live, active, owner)?;
                if !graph.tier().allows_capacity(target) {
                    return Err(INV);
                }
                reserves += usize::from(target > 0);
                result(dest, K::Map(TypedResultKind::Reserve))?;
            }
            I::Map(M::Put {
                owner,
                key,
                value,
                dest,
            }) => {
                direct(&live, active, owner)?;
                let (k, v) = shape(graph, owner)?;
                decode(k, key)?;
                decode(v, value)?;
                result(dest, K::Map(TypedResultKind::Put(v)))?;
            }
            I::Map(M::Get { owner, key, dest } | M::Remove { owner, key, dest }) => {
                direct(&live, active, owner)?;
                let (k, v) = shape(graph, owner)?;
                decode(k, key)?;
                result(dest, K::Map(TypedResultKind::Lookup(v)))?;
            }
            I::Begin { owner, cursor } => {
                direct(&live, active, owner)?;
                let (key, value) = shape(graph, owner)?;
                if active.is_some()
                    || cursor != cursors
                    || graph.cursors().get(cursor)
                        != Some(&graph::MapCursorWitness { owner, key, value })
                {
                    return Err(INV);
                }
                cursors += 1;
                active = Some((cursor, owner, 0));
            }
            I::Next { cursor, dest } => {
                let (id, owner, calls) = active.ok_or(INV)?;
                if cursor != id || calls >= graph::MAX_NEXT_PER_MAP_CURSOR {
                    return Err(INV);
                }
                let (key, value) = shape(graph, owner)?;
                result(dest, K::Next { key, value })?;
                active = Some((cursor, owner, calls + 1));
            }
            I::End { cursor } => {
                if active.is_none_or(|(id, _, _)| id != cursor) {
                    return Err(INV);
                }
                active = None;
            }
        }
        if live.len() > graph::MAX_LIVE_OWNERS {
            return Err(INV);
        }
    }
    if !live.is_empty()
        || active.is_some()
        || owners != graph.owner_types().len()
        || cursors != graph.cursors().len()
        || next_result != graph.result_types().len()
        || reserves != graph.positive_reserve_sites()
    {
        return Err(INV);
    }
    match graph.return_value() {
        MapIteratorReturnValue::Literal(s) if s.kind() == graph.return_kind() => {}
        MapIteratorReturnValue::Field { result, field }
            if graph
                .result_types()
                .get(result)
                .and_then(|k| k.field_kind(field))
                == Some(graph.return_kind()) => {}
        _ => return Err(INV),
    }
    Ok(())
}

#[derive(Clone)]
struct Active {
    view: CursorState,
    frozen: OwnerSnapshot,
    calls: usize,
}
#[derive(Default)]
struct IteratorState {
    map: ProofState,
    active: Option<Active>,
    next_loan: u64,
    ended: BTreeSet<u64>,
}
impl IteratorState {
    fn view(&self) -> Option<CursorState> {
        self.active.as_ref().map(|a| a.view)
    }
    fn snapshot(&self, g: &MapIteratorGraph) -> R<typed::Snapshot> {
        let mut s = self.map.snapshot(g.owner_types()).map_err(|_| INV)?;
        if self.next_loan > graph::MAX_MAP_CURSOR_ACTIVATIONS as u64
            || !ids_are_partitioned(
                &self.ended,
                self.active.iter().map(|a| a.view.loan),
                self.next_loan,
            )
        {
            return Err(INV);
        }
        if let Some(a) = &self.active {
            let v = a.view;
            let raw = self.map.raw.owner(v.owner).map_err(|_| INV)?;
            let w = g.cursors().get(v.cursor).ok_or(INV)?;
            if raw != &a.frozen
                || v.owner != w.owner
                || v.holder != holder(g, v.cursor)?
                || v.loan != v.cursor as u64
                || v.identity != raw.identity
                || v.backing != raw.backing
                || v.revision != raw.revision
                || v.collection
                    != (CollectionType::Map {
                        key: w.key,
                        value: w.value,
                    })
                || v.capacity != raw.slots.len()
                || v.position > v.capacity
                || a.calls > graph::MAX_NEXT_PER_MAP_CURSOR
                || self.map.witnesses.get(&v.identity) != Some(&v.collection)
            {
                return Err(INV);
            }
            s.loans.push(LoanSnapshot {
                id: v.loan,
                holder: v.holder,
                lender: v.owner,
                identity: v.identity,
                mode: LoanMode::Shared,
            });
        }
        s.ended_loans = self.ended.iter().copied().collect();
        s.next_loan = self.next_loan;
        Ok(s)
    }
    fn direct(&self, owner: usize) -> R<()> {
        self.map.raw.owner(owner).map_err(|_| INV)?;
        if self.active.as_ref().is_some_and(|a| a.view.owner == owner) {
            return Err(INV);
        }
        Ok(())
    }
    fn begin(&mut self, g: &MapIteratorGraph, owner: usize, cursor: usize) -> R<Outcome> {
        self.snapshot(g)?;
        self.direct(owner)?;
        let w = g.cursors().get(cursor).ok_or(INV)?;
        let frozen = self.map.raw.owner(owner).map_err(|_| INV)?.clone();
        let collection = CollectionType::Map {
            key: w.key,
            value: w.value,
        };
        let loan = self.next_loan;
        if self.active.is_some()
            || w.owner != owner
            || loan != cursor as u64
            || self.map.witnesses.get(&frozen.identity) != Some(&collection)
        {
            return Err(INV);
        }
        self.next_loan = self.next_loan.checked_add(1).ok_or(INV)?;
        self.active = Some(Active {
            view: CursorState {
                cursor,
                holder: holder(g, cursor)?,
                owner,
                loan,
                identity: frozen.identity,
                backing: frozen.backing,
                revision: frozen.revision,
                capacity: frozen.slots.len(),
                position: 0,
                collection,
            },
            frozen,
            calls: 0,
        });
        self.snapshot(g)?;
        Ok(Outcome::Began { cursor, loan })
    }
    fn next(
        &mut self,
        g: &MapIteratorGraph,
        cursor: usize,
        dest: usize,
        events: &mut Vec<Event>,
    ) -> R<Outcome> {
        let before = self.snapshot(g)?;
        let a = self.active.as_mut().ok_or(INV)?;
        if a.view.cursor != cursor || a.calls >= graph::MAX_NEXT_PER_MAP_CURSOR {
            return Err(INV);
        }
        let CollectionType::Map { key, value } = a.view.collection else {
            return Err(INV);
        };
        if g.result_types().get(dest) != Some(&K::Next { key, value }) {
            return Err(INV);
        }
        let start = a.view.position;
        // Independent elementary proof: select the least occupied index
        // at or after start, then spell precisely the tag prefix and hit
        // lanes. No raw Store cursor or reference scan is called.
        let hit = (start..a.view.capacity).find(|&index| a.frozen.slots[index].tag == 1);
        let stop = hit.map_or(a.view.capacity, |i| i + 1);
        for i in start..stop {
            lane(
                events,
                a.view.backing.ok_or(INV)?,
                i,
                0,
                a.frozen.slots[i].tag,
                false,
            );
        }
        let result = if let Some(i) = hit {
            let slot = a.frozen.slots[i];
            lane(events, a.view.backing.ok_or(INV)?, i, 1, slot.key, false);
            lane(events, a.view.backing.ok_or(INV)?, i, 2, slot.value, false);
            IteratorResult::Next {
                present: true,
                key: decode(key, slot.key)?,
                value: decode(value, slot.value)?,
            }
        } else {
            IteratorResult::Next {
                present: false,
                key: decode(key, 0)?,
                value: decode(value, 0)?,
            }
        };
        a.view.position = stop;
        a.calls += 1;
        if events.len() > 10 || self.snapshot(g)? != before {
            return Err(INV);
        }
        Ok(Outcome::Result { dest, result })
    }
    fn end(&mut self, g: &MapIteratorGraph, cursor: usize) -> R<Outcome> {
        self.snapshot(g)?;
        let a = self.active.as_ref().ok_or(INV)?;
        if a.view.cursor != cursor {
            return Err(INV);
        }
        let loan = a.view.loan;
        if !self.ended.insert(loan) {
            return Err(INV);
        }
        self.active = None;
        self.snapshot(g)?;
        Ok(Outcome::Ended { cursor, loan })
    }
    fn map_step(
        &mut self,
        g: &MapIteratorGraph,
        op: M,
        responses: &[ReserveResponse],
        used: &mut usize,
        events: &mut Vec<Event>,
    ) -> R<Outcome> {
        self.snapshot(g)?;
        let place = match op {
            M::Empty { .. } => None,
            M::Move { source, .. } => Some(source),
            M::Drop { owner }
            | M::Reserve { owner, .. }
            | M::Put { owner, .. }
            | M::Get { owner, .. }
            | M::Remove { owner, .. } => Some(owner),
        };
        if let Some(owner) = place {
            self.direct(owner)?
        }
        let old = place
            .map(|o| self.map.raw.owner(o).cloned().map_err(|_| INV))
            .transpose()?;
        let new_witness = if let M::Empty { owner } = op {
            Some((
                self.map.raw.next_owner,
                *g.owner_types().get(owner).ok_or(INV)?,
            ))
        } else {
            None
        };
        let pair = self
            .map
            .raw
            .operation(op, responses, used)
            .map_err(|_| INV)?;
        if let Some((id, kind)) = new_witness
            && self.map.witnesses.insert(id, kind).is_some()
        {
            return Err(INV);
        }
        self.snapshot(g)?;
        map_events(
            op,
            old.as_ref(),
            place.and_then(|owner| self.map.raw.owner(owner).ok()),
            pair.map(|(_, p)| p),
            events,
        )?;
        match op {
            M::Empty { owner } if pair.is_none() => Ok(Outcome::Created {
                identity: self.map.raw.owner(owner).map_err(|_| INV)?.identity,
            }),
            M::Move { .. } if pair.is_none() => Ok(Outcome::Moved),
            M::Drop { .. } if pair.is_none() => Ok(Outcome::Dropped),
            M::Reserve { dest, .. }
            | M::Put { dest, .. }
            | M::Get { dest, .. }
            | M::Remove { dest, .. } => {
                let (returned, pair) = pair.ok_or(INV)?;
                let Some(K::Map(kind)) = g.result_types().get(dest).copied() else {
                    return Err(INV);
                };
                if returned != dest {
                    return Err(INV);
                }
                let p = typed_pair(kind, pair).map_err(|_| INV)?;
                Ok(Outcome::Result {
                    dest,
                    result: IteratorResult::Map(TypedResult {
                        role: role(p.kind),
                        status: p.status,
                        value: p.value,
                    }),
                })
            }
            _ => Err(INV),
        }
    }
}

fn lane(events: &mut Vec<Event>, backing: u64, index: usize, field: u64, value: u64, write: bool) {
    events.push(Event::Lane {
        backing,
        offset: index as u64 * 24 + field * 8,
        value,
        write,
    });
}
fn scan(events: &mut Vec<Event>, old: &OwnerSnapshot, key: u64) -> R<Option<usize>> {
    let hit = find(&old.slots, key);
    if let Some(backing) = old.backing {
        for (i, s) in old.slots.iter().enumerate() {
            lane(events, backing, i, 0, s.tag, false);
            if s.tag == 1 {
                lane(events, backing, i, 1, s.key, false)
            }
        }
        if let Some(i) = hit {
            lane(events, backing, i, 2, old.slots[i].value, false)
        }
    } else if !old.slots.is_empty() {
        return Err(INV);
    }
    Ok(hit)
}
/// Independent minimum cyclic-distance free-slot choice from elementary
/// State; spell the exact probe prefix implied by the chosen index.
fn probe(events: &mut Vec<Event>, backing: u64, slots: &[Slot], key: u64) -> Option<usize> {
    if slots.is_empty() {
        return None;
    }
    let hit = vacancy(slots, key);
    let home = (key % slots.len() as u64) as usize;
    let count = hit.map_or(slots.len(), |i| (slots.len() + i - home) % slots.len() + 1);
    for delta in 0..count {
        let i = (home + delta) % slots.len();
        lane(events, backing, i, 0, slots[i].tag, false);
    }
    hit
}
fn install(events: &mut Vec<Event>, backing: u64, index: usize, key: u64, value: u64) {
    lane(events, backing, index, 1, key, true);
    lane(events, backing, index, 2, value, true);
    lane(events, backing, index, 0, 1, true);
}
fn map_events(
    op: M,
    old: Option<&OwnerSnapshot>,
    new: Option<&OwnerSnapshot>,
    pair: Option<OperationResult>,
    events: &mut Vec<Event>,
) -> R<()> {
    match op {
        M::Empty { .. } | M::Move { .. } => {}
        M::Drop { .. } => {
            let old = old.ok_or(INV)?;
            if let Some(backing) = old.backing {
                events.push(Event::Release {
                    backing,
                    bytes: old.slots.len() as u64 * 24,
                });
            }
        }
        M::Reserve { target, .. } => {
            let old = old.ok_or(INV)?;
            let new = new.ok_or(INV)?;
            match pair.ok_or(INV)?.status {
                0 => {}
                2 => events.push(Event::Allocate {
                    bytes: target * 24,
                    backing: None,
                }),
                1 => {
                    let backing = new.backing.ok_or(INV)?;
                    events.push(Event::Allocate {
                        bytes: target * 24,
                        backing: Some(backing),
                    });
                    let mut slots = vec![Slot::default(); target as usize];
                    for i in 0..slots.len() {
                        for field in 0..3 {
                            lane(events, backing, i, field, 0, true)
                        }
                    }
                    if let Some(old_backing) = old.backing {
                        for (i, s) in old.slots.iter().enumerate() {
                            lane(events, old_backing, i, 0, s.tag, false);
                            if s.tag == 1 {
                                lane(events, old_backing, i, 1, s.key, false);
                                lane(events, old_backing, i, 2, s.value, false);
                                let dest = probe(events, backing, &slots, s.key).ok_or(INV)?;
                                install(events, backing, dest, s.key, s.value);
                                slots[dest] = *s;
                            }
                        }
                        events.push(Event::Release {
                            backing: old_backing,
                            bytes: old.slots.len() as u64 * 24,
                        });
                    }
                    if slots != new.slots {
                        return Err(INV);
                    }
                }
                _ => return Err(INV),
            }
        }
        M::Put { key, value, .. } => {
            let old = old.ok_or(INV)?;
            let hit = scan(events, old, key)?;
            if let Some(i) = hit {
                lane(events, old.backing.ok_or(INV)?, i, 2, value, true);
            } else if let Some(backing) = old.backing
                && let Some(i) = probe(events, backing, &old.slots, key)
            {
                install(events, backing, i, key, value)
            }
        }
        M::Get { key, .. } | M::Remove { key, .. } => {
            let old = old.ok_or(INV)?;
            let hit = scan(events, old, key)?;
            if matches!(op, M::Remove { .. })
                && let Some(i) = hit
            {
                lane(events, old.backing.ok_or(INV)?, i, 0, 0, true);
            }
        }
    }
    Ok(())
}

fn returned(g: &MapIteratorGraph, results: &[Option<IteratorResult>]) -> R<Scalar> {
    match g.return_value() {
        MapIteratorReturnValue::Literal(s) => Ok(s),
        MapIteratorReturnValue::Field { result, field } => {
            let result = results.get(result).copied().flatten().ok_or(INV)?;
            match (result, field) {
                (IteratorResult::Map(r), F::Status) => Ok(Scalar::U64(r.status)),
                (IteratorResult::Map(r), F::Value) => r.value.ok_or(INV),
                (IteratorResult::Next { present, .. }, F::Present) => Ok(Scalar::Bool(present)),
                (IteratorResult::Next { key, .. }, F::Key) => Ok(key),
                (IteratorResult::Next { value, .. }, F::Value) => Ok(value),
                _ => Err(INV),
            }
        }
    }
}
fn history(g: &MapIteratorGraph, responses: Vec<ReserveResponse>) -> R<MapIteratorProofHistory> {
    let mut state = IteratorState::default();
    let mut used = 0;
    let mut steps = Vec::new();
    let mut results = vec![None; g.result_types().len()];
    for (site, s) in g.sites().iter().enumerate() {
        let before = state.snapshot(g)?;
        let cursor_before = state.view();
        if let I::Map(M::Reserve { owner, target, .. }) = s.operation {
            state.direct(owner)?;
            if state
                .map
                .raw
                .reserve_wants_growth(owner, target)
                .map_err(|_| INV)?
                && used == responses.len()
            {
                return Ok(MapIteratorProofHistory {
                    responses,
                    consumed: used,
                    unused: 0,
                    steps,
                    completion: Completion::MissingResponse {
                        site,
                        owner,
                        target,
                    },
                    final_state: before,
                    final_cursor: cursor_before,
                });
            }
        }
        let mut events = Vec::new();
        let outcome = match s.operation {
            I::Map(op) => state.map_step(g, op, &responses, &mut used, &mut events)?,
            I::Begin { owner, cursor } => state.begin(g, owner, cursor)?,
            I::Next { cursor, dest } => state.next(g, cursor, dest, &mut events)?,
            I::End { cursor } => state.end(g, cursor)?,
        };
        if let Outcome::Result { dest, result } = outcome
            && results.get_mut(dest).ok_or(INV)?.replace(result).is_some()
        {
            return Err(INV);
        }
        steps.push(MapIteratorProofStep {
            site,
            operation: s.operation,
            before,
            after: state.snapshot(g)?,
            cursor_before,
            cursor_after: state.view(),
            outcome,
            events,
        });
    }
    let final_state = state.snapshot(g)?;
    if !final_state.owners.is_empty()
        || state.active.is_some()
        || results.iter().any(Option::is_none)
    {
        return Err(INV);
    }
    let result = returned(g, &results)?;
    let bits = g.return_kind().encode(result).map_err(|_| INV)?;
    if !g.allowed_returns().contains(&bits) {
        return Err(MapIteratorProofError::Refuted {
            responses,
            returned: result,
        });
    }
    let unused = responses.len().checked_sub(used).ok_or(INV)?;
    Ok(MapIteratorProofHistory {
        responses,
        consumed: used,
        unused,
        steps,
        completion: Completion::Returned(result),
        final_state,
        final_cursor: None,
    })
}

fn compare(h: &MapIteratorProofHistory, r: &reference::Evaluation, index: usize) -> R<()> {
    let mismatch = |site| MapIteratorProofError::Disagreement {
        history: index,
        site,
    };
    if h.consumed != r.allocations_consumed
        || h.unused != r.unused_allocations
        || h.steps.len() != r.steps.len()
        || h.completion != r.completion
        || h.final_state != r.final_state
        || h.final_cursor != r.final_cursor
    {
        return Err(mismatch(None));
    }
    for (site, (p, s)) in h.steps.iter().zip(&r.steps).enumerate() {
        if p.site != site
            || p.operation != s.operation
            || p.before != s.before
            || p.after != s.after
            || p.cursor_before != s.cursor_before
            || p.cursor_after != s.cursor_after
            || p.outcome != s.outcome
            || p.events != s.events
        {
            return Err(mismatch(Some(site)));
        }
    }
    Ok(())
}

pub fn verify_map_iterator(source: &str) -> R<VerifiedMapIterator> {
    let graph =
        graph::lower_map_iterator_source(source).map_err(MapIteratorProofError::Projection)?;
    check_catalog(&graph)?;
    let k = graph.positive_reserve_sites();
    let mut histories = Vec::new();
    for len in 0..=k {
        for mask in 0..(1 << len) {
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
    if histories.len() != (1usize << (k + 1)) - 1
        || histories
            .iter()
            .filter(|h| h.responses.len() == k)
            .any(|h| !matches!(h.completion, Completion::Returned(_)))
    {
        return Err(INV);
    }
    let mut references = Vec::new();
    for (index, h) in histories.iter().enumerate() {
        let r =
            reference::evaluate(&graph, &h.responses).map_err(MapIteratorProofError::Reference)?;
        compare(h, &r, index)?;
        references.push(r);
    }
    Ok(VerifiedMapIterator {
        graph,
        histories,
        references,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ReserveResponse::{Available, Denied};
    const SOURCE: &str = r#"
#[verified] fn main()->i16 effects [Alloc] ensures {result==cast::<i16>(0) || result==cast::<i16>(-32768)} {
    let mut m:HashMap<u8,i16> = map_empty();
    let mut peer:HashMap<bool,u64> = map_empty();
    let reserve:MapReserveResult = map_try_reserve(&mut m,4);
    let a:MapPutResult<i16> = map_put(&mut m,cast::<u8>(3),cast::<i16>(-1));
    let b:MapPutResult<i16> = map_put(&mut m,cast::<u8>(7),cast::<i16>(-32768));
    let d:MapPutResult<i16> = map_put(&mut m,cast::<u8>(1),cast::<i16>(17));
    let stale:MapLookupResult<i16> = map_remove(&mut m,cast::<u8>(3));
    let mut c:MapCursor<u8,i16> = map_iter_begin(&m);
    let first:MapIterResult<u8,i16> = map_iter_next(&mut c);
    let second:MapIterResult<u8,i16> = map_iter_next(&mut c);
    let eof:MapIterResult<u8,i16> = map_iter_next(&mut c);
    let repeated:MapIterResult<u8,i16> = map_iter_next(&mut c);
    let peer_reserve:MapReserveResult = map_try_reserve(&mut peer,2);
    let p:MapPutResult<u64> = map_put(&mut peer,true,cast::<u64>(9));
    map_iter_end(c);
    let replace:MapPutResult<i16> = map_put(&mut m,cast::<u8>(7),cast::<i16>(-32768));
    let mut next:MapCursor<u8,i16> = map_iter_begin(&m);
    let again:MapIterResult<u8,i16> = map_iter_next(&mut next);
    map_iter_end(next);
    map_drop(m);
    map_drop(peer);
    return first.value;
}
"#;

    #[test]
    fn exact_full_short_proof_and_independent_footprints() {
        let v = verify_map_iterator(SOURCE).unwrap();
        assert_eq!(v.graph().source(), SOURCE);
        assert_eq!(v.histories().len(), 7);
        let full = v
            .histories()
            .iter()
            .find(|h| h.responses == [Available, Available])
            .unwrap();
        assert_eq!(full.completion, Completion::Returned(Scalar::I16(i16::MIN)));
        let steps = &full.steps;
        let next = |i: usize| {
            let Outcome::Result { result, .. } = steps[i].outcome else {
                panic!("expected result")
            };
            result
        };
        assert_eq!(
            next(8),
            IteratorResult::Next {
                present: true,
                key: Scalar::U8(7),
                value: Scalar::I16(i16::MIN)
            }
        );
        assert_eq!(
            next(9),
            IteratorResult::Next {
                present: true,
                key: Scalar::U8(1),
                value: Scalar::I16(17)
            }
        );
        assert_eq!(
            next(10),
            IteratorResult::Next {
                present: false,
                key: Scalar::U8(0),
                value: Scalar::I16(0)
            }
        );
        assert_eq!(next(11), next(10));
        assert_eq!([8, 9, 10, 11].map(|i| steps[i].events.len()), [3, 3, 2, 0]);
        assert_eq!(
            [8, 9, 10, 11].map(|i| steps[i].cursor_after.unwrap().position),
            [1, 2, 4, 4]
        );
        let old = steps[7].cursor_after.unwrap();
        let new = steps[16].cursor_after.unwrap();
        assert_eq!(old.identity, new.identity);
        assert_eq!(old.backing, new.backing);
        assert_ne!(old.loan, new.loan);
        assert_eq!(new.revision, old.revision + 1); // same-value MapPut still mutates
        assert_eq!(next(17), next(8));
        assert!(full.final_state.owners.is_empty());
        assert_eq!(full.final_state.ended_loans, [0, 1]);
        assert_eq!(full.final_cursor, None);
        for h in v.histories() {
            if h.responses.len() == 2 {
                let expected = if h.responses[0] == Available {
                    i16::MIN
                } else {
                    0
                };
                assert_eq!(h.completion, Completion::Returned(Scalar::I16(expected)));
            } else if h.responses.len() == 1 {
                assert_eq!(
                    h.completion,
                    Completion::MissingResponse {
                        site: 12,
                        owner: 1,
                        target: 2
                    }
                );
                assert!(h.final_cursor.is_some());
                assert_eq!(h.final_state.loans.len(), 1);
                assert_eq!(
                    h.final_cursor.unwrap().position,
                    h.final_cursor.unwrap().capacity
                );
            } else {
                assert_eq!(
                    h.completion,
                    Completion::MissingResponse {
                        site: 2,
                        owner: 0,
                        target: 4
                    }
                );
                assert_eq!(h.final_cursor, None);
            }
        }
        let false_source = SOURCE.replace(
            "result==cast::<i16>(0) || result==cast::<i16>(-32768)",
            "result==cast::<i16>(0)",
        );
        assert!(matches!(
            verify_map_iterator(&false_source),
            Err(MapIteratorProofError::Refuted {
                returned: Scalar::I16(i16::MIN),
                ..
            })
        ));
    }

    #[test]
    fn forged_cursor_or_peer_or_eof_footprint_cannot_match_reference() {
        let v = verify_map_iterator(SOURCE).unwrap();
        let index = v
            .histories()
            .iter()
            .position(|h| h.responses == [Available, Denied])
            .unwrap();
        let h = &v.histories()[index];
        let r = &v.references()[index];
        let mut wrong = h.clone();
        wrong.steps[8].cursor_after.as_mut().unwrap().position = 2;
        assert_eq!(
            compare(&wrong, r, index),
            Err(MapIteratorProofError::Disagreement {
                history: index,
                site: Some(8)
            })
        );
        let mut wrong = h.clone();
        wrong.steps[13].after.owners[1].revision += 1;
        assert_eq!(
            compare(&wrong, r, index),
            Err(MapIteratorProofError::Disagreement {
                history: index,
                site: Some(13)
            })
        );
        let mut wrong = h.clone();
        let Outcome::Result { result, .. } = &mut wrong.steps[11].outcome else {
            panic!("expected EOF")
        };
        *result = IteratorResult::Next {
            present: false,
            key: Scalar::U8(1),
            value: Scalar::I16(0),
        };
        assert_eq!(
            compare(&wrong, r, index),
            Err(MapIteratorProofError::Disagreement {
                history: index,
                site: Some(11)
            })
        );
        let mut wrong = h.clone();
        wrong.steps[11].events.push(h.steps[8].events[0]);
        assert_eq!(
            compare(&wrong, r, index),
            Err(MapIteratorProofError::Disagreement {
                history: index,
                site: Some(11)
            })
        );
        let index = v
            .histories()
            .iter()
            .position(|h| h.responses == [Available])
            .unwrap();
        let mut wrong = v.histories()[index].clone();
        wrong.final_cursor = None;
        assert!(compare(&wrong, &v.references()[index], index).is_err());
    }

    #[test]
    fn proof_state_rejects_stale_token_and_frozen_owner_mutation_independently() {
        let g = graph::lower_map_iterator_source(SOURCE).unwrap();
        let mut s = IteratorState::default();
        let mut used = 0;
        for site in &g.sites()[..7] {
            let I::Map(op) = site.operation else {
                panic!("expected map op")
            };
            s.map_step(&g, op, &[Available, Available], &mut used, &mut Vec::new())
                .unwrap();
        }
        s.begin(&g, 0, 0).unwrap();
        assert!(s.direct(0).is_err());
        assert!(s.direct(1).is_ok());
        assert!(s.next(&g, 1, 6, &mut Vec::new()).is_err());
        assert!(s.end(&g, 1).is_err());
        let frozen = s.map.raw.owner(0).unwrap().clone();
        s.map.raw.owners.get_mut(&0).unwrap().revision += 1;
        assert!(s.snapshot(&g).is_err());
        s.map.raw.owners.insert(0, frozen);
        s.end(&g, 0).unwrap();
        assert!(s.next(&g, 0, 6, &mut Vec::new()).is_err());
        s.begin(&g, 0, 1).unwrap();
        assert!(s.next(&g, 0, 6, &mut Vec::new()).is_err());
        assert!(s.end(&g, 0).is_err());
        s.end(&g, 1).unwrap();
    }
}
