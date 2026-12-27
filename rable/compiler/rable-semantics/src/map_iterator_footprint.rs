//! Independent borrow-scoped typed Map iterator reference and aligned raw
//! footprint. Uses the existing typed Store, owner/backing/loan and cursor
//! authority; no native memory, source admission or target execution.
use crate::{
    dynamic_map_reference as dynamic, heap_map_reference as raw,
    resource_reference::ReserveResponse,
    typed_heap_map_bridge::{ResultRole, TypedResult},
    typed_map_reference as typed,
};
use rable_mir::{
    heap_map_graph::{
        self as graph, MapIteratorField, MapIteratorGraph, MapIteratorOperation as Op,
        MapIteratorResultKind, MapIteratorReturnValue, Operation as M, TypedResultKind,
    },
    owned_sequence::LoanMode,
};
use std::collections::BTreeSet;
pub use typed::{CollectionType, Scalar, ScalarKind};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CursorState {
    pub cursor: usize,
    pub holder: usize,
    pub owner: usize,
    pub loan: u64,
    pub identity: u64,
    pub backing: Option<u64>,
    pub revision: u64,
    pub capacity: usize,
    /// Next physical index, monotonically advances to capacity. No stale
    /// key can become a logical member merely because its lane is initialized.
    pub position: usize,
    pub collection: CollectionType,
}
struct Active {
    view: CursorState,
    cursor: typed::Cursor,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IteratorResult {
    Map(TypedResult),
    Next {
        present: bool,
        key: Scalar,
        value: Scalar,
    },
}
impl IteratorResult {
    pub fn field(self, field: MapIteratorField) -> Result<Scalar, Error> {
        match (self, field) {
            (Self::Map(r), MapIteratorField::Status) => Ok(Scalar::U64(r.status)),
            (Self::Map(r), MapIteratorField::Value) => r.value.ok_or(Error::ResultRole),
            (Self::Next { present, .. }, MapIteratorField::Present) => Ok(Scalar::Bool(present)),
            (Self::Next { key, .. }, MapIteratorField::Key) => Ok(key),
            (Self::Next { value, .. }, MapIteratorField::Value) => Ok(value),
            _ => Err(Error::ResultRole),
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Outcome {
    Created { identity: u64 },
    Result { dest: usize, result: IteratorResult },
    Moved,
    Dropped,
    Began { cursor: usize, loan: u64 },
    Ended { cursor: usize, loan: u64 },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Step {
    pub operation: Op,
    pub before: typed::Snapshot,
    pub after: typed::Snapshot,
    pub cursor_before: Option<CursorState>,
    pub cursor_after: Option<CursorState>,
    pub outcome: Outcome,
    pub events: Vec<raw::Event>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Completion {
    Returned(Scalar),
    MissingResponse {
        site: usize,
        owner: usize,
        target: u64,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Evaluation {
    pub steps: Vec<Step>,
    pub completion: Completion,
    pub final_state: typed::Snapshot,
    pub final_cursor: Option<CursorState>,
    pub allocations_consumed: usize,
    pub unused_allocations: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    Catalog,
    SourceShape,
    ResultRole,
    Cursor,
    Permission,
    OutsideProfile,
    Typed(typed::Error),
    Raw(dynamic::Error),
    Invariant,
}
impl From<typed::Error> for Error {
    fn from(e: typed::Error) -> Self {
        Self::Typed(e)
    }
}
impl From<dynamic::Error> for Error {
    fn from(e: dynamic::Error) -> Self {
        Self::Raw(e)
    }
}

fn map(catalog: &[CollectionType], owner: usize) -> Result<(ScalarKind, ScalarKind), Error> {
    match catalog.get(owner) {
        Some(CollectionType::Map { key, value }) => Ok((*key, *value)),
        _ => Err(Error::Catalog),
    }
}
fn decode(kind: ScalarKind, bits: u64) -> Result<Scalar, Error> {
    kind.decode(bits).map_err(|e| Error::Typed(e.into()))
}
fn word(kind: ScalarKind, value: Scalar) -> Result<u64, Error> {
    kind.encode(value).map_err(|e| Error::Typed(e.into()))
}
fn holder(graph: &MapIteratorGraph, cursor: usize) -> Result<usize, Error> {
    graph
        .owner_types()
        .len()
        .checked_add(cursor)
        .ok_or(Error::OutsideProfile)
}
fn direct(
    live: &BTreeSet<usize>,
    active: Option<(usize, usize, usize)>,
    owner: usize,
) -> Result<(), Error> {
    if !live.contains(&owner) {
        return Err(Error::Catalog);
    }
    if active.is_some_and(|(_, lender, _)| lender == owner) {
        return Err(Error::Permission);
    }
    Ok(())
}
fn introduce(
    catalog: &[CollectionType],
    owner: usize,
    declared: &mut usize,
    live: &mut BTreeSet<usize>,
) -> Result<(), Error> {
    map(catalog, owner)?;
    if owner != *declared || !live.insert(owner) || live.len() > 2 {
        return Err(Error::Catalog);
    }
    *declared += 1;
    Ok(())
}
fn result_role(
    graph: &MapIteratorGraph,
    dest: usize,
    kind: MapIteratorResultKind,
    next: &mut usize,
) -> Result<(), Error> {
    if dest != *next || graph.result_types().get(dest) != Some(&kind) {
        return Err(Error::ResultRole);
    }
    *next += 1;
    Ok(())
}

/// Recheck the sealed complete operation graph before any incomplete
/// allocation history is interpreted. All lender operations are forbidden
/// while a cursor is active, including reads and zero/no-op reserve.
fn check_graph(graph: &MapIteratorGraph, responses: &[ReserveResponse]) -> Result<(), Error> {
    let catalog = graph.owner_types();
    if graph.tier() != graph::HeapMapTier::Slots8
        || catalog.is_empty()
        || catalog.len() > raw::MAX_OWNER_LOCALS
        || graph.sites().len() > raw::MAX_OPERATIONS
        || graph.cursors().len() > 2
        || graph.result_types().len() > raw::MAX_OPERATIONS
        || graph.positive_reserve_sites() > raw::MAX_GROWTH_SITES
        || responses.len() > graph.positive_reserve_sites()
    {
        return Err(Error::OutsideProfile);
    }
    let mut live = BTreeSet::new();
    let mut declared = 0;
    let mut next_result = 0;
    let mut next_cursor = 0;
    let mut reserves = 0;
    let mut active: Option<(usize, usize, usize)> = None; // cursor, lender, next call count
    for site in graph.sites() {
        if site.span.start >= site.span.end
            || site.span.end > graph.source().len()
            || !graph.source().is_char_boundary(site.span.start)
            || !graph.source().is_char_boundary(site.span.end)
        {
            return Err(Error::SourceShape);
        }
        match site.operation {
            Op::Map(op) => match op {
                M::Empty { owner } => introduce(catalog, owner, &mut declared, &mut live)?,
                M::Move { source, dest } => {
                    direct(&live, active, source)?;
                    if map(catalog, source)? != map(catalog, dest)? {
                        return Err(Error::Catalog);
                    }
                    live.remove(&source);
                    introduce(catalog, dest, &mut declared, &mut live)?;
                }
                M::Drop { owner } => {
                    direct(&live, active, owner)?;
                    live.remove(&owner);
                }
                M::Reserve {
                    owner,
                    target,
                    dest,
                } => {
                    direct(&live, active, owner)?;
                    if !matches!(target, 0 | 2 | 4 | 8) {
                        return Err(Error::OutsideProfile);
                    }
                    reserves += usize::from(target > 0);
                    result_role(
                        graph,
                        dest,
                        MapIteratorResultKind::Map(TypedResultKind::Reserve),
                        &mut next_result,
                    )?;
                }
                M::Put {
                    owner,
                    key,
                    value,
                    dest,
                } => {
                    direct(&live, active, owner)?;
                    let (k, v) = map(catalog, owner)?;
                    decode(k, key)?;
                    decode(v, value)?;
                    result_role(
                        graph,
                        dest,
                        MapIteratorResultKind::Map(TypedResultKind::Put(v)),
                        &mut next_result,
                    )?;
                }
                M::Get { owner, key, dest } | M::Remove { owner, key, dest } => {
                    direct(&live, active, owner)?;
                    let (k, v) = map(catalog, owner)?;
                    decode(k, key)?;
                    result_role(
                        graph,
                        dest,
                        MapIteratorResultKind::Map(TypedResultKind::Lookup(v)),
                        &mut next_result,
                    )?;
                }
            },
            Op::Begin { owner, cursor } => {
                direct(&live, active, owner)?;
                if active.is_some() || cursor != next_cursor {
                    return Err(Error::Cursor);
                }
                let witness = graph.cursors().get(cursor).ok_or(Error::Cursor)?;
                let (k, v) = map(catalog, owner)?;
                if witness.owner != owner || witness.key != k || witness.value != v {
                    return Err(Error::Catalog);
                }
                holder(graph, cursor)?;
                next_cursor += 1;
                active = Some((cursor, owner, 0));
            }
            Op::Next { cursor, dest } => {
                let (id, owner, calls) = active.ok_or(Error::Cursor)?;
                if id != cursor || calls >= 10 {
                    return Err(Error::Cursor);
                }
                let (k, v) = map(catalog, owner)?;
                result_role(
                    graph,
                    dest,
                    MapIteratorResultKind::Next { key: k, value: v },
                    &mut next_result,
                )?;
                active = Some((id, owner, calls + 1));
            }
            Op::End { cursor } => {
                if active.is_none_or(|(id, _, _)| id != cursor) {
                    return Err(Error::Cursor);
                }
                active = None;
            }
        }
    }
    if !live.is_empty()
        || active.is_some()
        || declared != catalog.len()
        || next_result != graph.result_types().len()
        || next_cursor != graph.cursors().len()
        || reserves != graph.positive_reserve_sites()
    {
        return Err(Error::Catalog);
    }
    if graph.allowed_returns().is_empty() {
        return Err(Error::ResultRole);
    }
    for &bits in graph.allowed_returns() {
        decode(graph.return_kind(), bits)?;
    }
    match graph.return_value() {
        MapIteratorReturnValue::Literal(s) if s.kind() == graph.return_kind() => {}
        MapIteratorReturnValue::Field { result, field } => {
            let kind = match (graph.result_types().get(result).copied(), field) {
                (Some(MapIteratorResultKind::Map(_)), MapIteratorField::Status) => {
                    Some(ScalarKind::U64)
                }
                (
                    Some(MapIteratorResultKind::Map(
                        TypedResultKind::Put(v) | TypedResultKind::Lookup(v),
                    )),
                    MapIteratorField::Value,
                ) => Some(v),
                (Some(MapIteratorResultKind::Next { .. }), MapIteratorField::Present) => {
                    Some(ScalarKind::Bool)
                }
                (Some(MapIteratorResultKind::Next { key, .. }), MapIteratorField::Key) => Some(key),
                (Some(MapIteratorResultKind::Next { value, .. }), MapIteratorField::Value) => {
                    Some(value)
                }
                _ => None,
            };
            if kind != Some(graph.return_kind()) {
                return Err(Error::ResultRole);
            }
        }
        _ => return Err(Error::ResultRole),
    }
    Ok(())
}
fn owner(s: &typed::Snapshot, place: usize) -> Result<&typed::OwnerSnapshot, Error> {
    s.owners
        .iter()
        .find(|o| o.place == place)
        .ok_or(Error::Catalog)
}
fn raw_owner(o: &typed::OwnerSnapshot) -> Result<dynamic::OwnerSnapshot, Error> {
    let CollectionType::Map { key, value } = o.collection else {
        return Err(Error::Catalog);
    };
    let initialized = o
        .slots
        .iter()
        .map(|s| {
            Ok(dynamic::Entry {
                occupied: s.occupied,
                key: word(key, s.key)?,
                value: word(value, s.value.ok_or(Error::Invariant)?)?,
            })
        })
        .collect::<Result<Vec<_>, Error>>()?;
    Ok(dynamic::OwnerSnapshot {
        place: o.place,
        identity: o.identity,
        backing: o.backing,
        revision: o.revision,
        initialized,
        len: o.len,
    })
}
/// Exact aligned map backing observations, including stale initialized words.
pub fn mappings(s: &typed::Snapshot) -> Result<Vec<raw::Mapping>, Error> {
    let snapshot = dynamic::Snapshot {
        owners: s
            .owners
            .iter()
            .map(raw_owner)
            .collect::<Result<Vec<_>, _>>()?,
        loans: s.loans.clone(),
        retired_owners: s.retired_owners.clone(),
        retired_backings: s.retired_backings.clone(),
        ended_loans: s.ended_loans.clone(),
        next_owner: s.next_owner,
        next_backing: s.next_backing,
        next_loan: s.next_loan,
    };
    Ok(raw::mappings(&snapshot)?)
}
fn validate_view(s: &typed::Snapshot, view: CursorState) -> Result<(), Error> {
    let o = owner(s, view.owner)?;
    if o.identity != view.identity
        || o.backing != view.backing
        || o.revision != view.revision
        || o.collection != view.collection
        || o.slots.len() != view.capacity
        || view.position > view.capacity
        || !s.witnesses.contains(&(o.identity, o.collection))
        || s.loans.as_slice()
            != [dynamic::LoanSnapshot {
                id: view.loan,
                holder: view.holder,
                lender: view.owner,
                identity: view.identity,
                mode: LoanMode::Shared,
            }]
    {
        return Err(Error::Cursor);
    }
    Ok(())
}
fn map_result(dest: usize, role: ResultRole, status: u64, value: Option<Scalar>) -> Outcome {
    Outcome::Result {
        dest,
        result: IteratorResult::Map(TypedResult {
            role,
            status,
            value,
        }),
    }
}
fn next_result(
    view: &mut CursorState,
    before: &typed::Snapshot,
    events: &mut Vec<raw::Event>,
) -> Result<(IteratorResult, Option<typed::Item>), Error> {
    validate_view(before, *view)?;
    let o = owner(before, view.owner)?;
    let CollectionType::Map { key, value } = view.collection else {
        return Err(Error::Catalog);
    };
    for index in view.position..view.capacity {
        let backing = view.backing.ok_or(Error::Invariant)?;
        let s = &o.slots[index];
        raw::lane(events, backing, index, 0, u64::from(s.occupied), false);
        if s.occupied {
            let v = s.value.ok_or(Error::Invariant)?;
            raw::lane(events, backing, index, 1, word(key, s.key)?, false);
            raw::lane(events, backing, index, 2, word(value, v)?, false);
            view.position = index + 1;
            return Ok((
                IteratorResult::Next {
                    present: true,
                    key: s.key,
                    value: v,
                },
                Some(typed::Item::Map {
                    key: s.key,
                    value: v,
                }),
            ));
        }
    }
    view.position = view.capacity;
    Ok((
        IteratorResult::Next {
            present: false,
            key: decode(key, 0)?,
            value: decode(value, 0)?,
        },
        None,
    ))
}

fn returned(graph: &MapIteratorGraph, steps: &[Step]) -> Result<Scalar, Error> {
    let scalar = match graph.return_value() {
        MapIteratorReturnValue::Literal(s) => s,
        MapIteratorReturnValue::Field { result, field } => steps
            .iter()
            .find_map(|s| match s.outcome {
                Outcome::Result { dest, result: r } if dest == result => Some(r),
                _ => None,
            })
            .ok_or(Error::ResultRole)?
            .field(field)?,
    };
    if scalar.kind() != graph.return_kind() {
        return Err(Error::ResultRole);
    }
    // The source proof, not this independent interpreter, accepts/refutes
    // allowed_returns. Preserve actual independently computed scalar.
    Ok(scalar)
}

/// One exact response history, including an unanswered peer reserve with a
/// still-live cursor. Every Next is checked against opaque Store authority
/// and an independent physical-slot scan; repeated EOF reads no memory.
pub fn evaluate(
    graph: &MapIteratorGraph,
    responses: &[ReserveResponse],
) -> Result<Evaluation, Error> {
    check_graph(graph, responses)?;
    let catalog = graph.owner_types();
    let mut store = typed::Store::new(typed::Limits {
        table_slots: 8,
        live_and_temporary_slots: 24,
        owners: 2,
        loans: 1,
        generations: raw::MAX_OPERATIONS as u64,
    })?;
    let mut active: Option<Active> = None;
    let mut steps = Vec::new();
    let mut used = 0;
    for (site, s) in graph.sites().iter().enumerate() {
        let operation = s.operation;
        let before = store.snapshot()?;
        let cursor_before = active.as_ref().map(|a| a.view);
        if let Some(view) = cursor_before {
            validate_view(&before, view)?;
        } else if !before.loans.is_empty() {
            return Err(Error::Cursor);
        }
        let mut events = Vec::new();
        let outcome = match operation {
            Op::Begin {
                owner: place,
                cursor,
            } => {
                if active.is_some() {
                    return Err(Error::Cursor);
                }
                let o = owner(&before, place)?;
                let holder = holder(graph, cursor)?;
                let loan = store.borrow(place, holder, LoanMode::Shared)?;
                let handle = store.cursor(holder)?;
                let view = CursorState {
                    cursor,
                    holder,
                    owner: place,
                    loan,
                    identity: o.identity,
                    backing: o.backing,
                    revision: o.revision,
                    capacity: o.slots.len(),
                    position: 0,
                    collection: o.collection,
                };
                active = Some(Active {
                    view,
                    cursor: handle,
                });
                Outcome::Began { cursor, loan }
            }
            Op::Next { cursor, dest } => {
                let a = active.as_mut().ok_or(Error::Cursor)?;
                if a.view.cursor != cursor {
                    return Err(Error::Cursor);
                }
                let (result, wanted) = next_result(&mut a.view, &before, &mut events)?;
                if store.next(&mut a.cursor)? != wanted
                    || events.len() > 10
                    || store.snapshot()? != before
                {
                    return Err(Error::Invariant);
                }
                Outcome::Result { dest, result }
            }
            Op::End { cursor } => {
                let a = active.take().ok_or(Error::Cursor)?;
                if a.view.cursor != cursor {
                    return Err(Error::Cursor);
                }
                store.end_loan(a.view.holder)?;
                Outcome::Ended {
                    cursor,
                    loan: a.view.loan,
                }
            }
            Op::Map(op) => match op {
                M::Empty { owner } => Outcome::Created {
                    identity: store.create(owner, catalog[owner])?,
                },
                M::Move { source, dest } => {
                    store.move_owner(source, dest)?;
                    Outcome::Moved
                }
                M::Drop { owner: place } => {
                    let old = raw_owner(owner(&before, place)?)?;
                    if let Some(backing) = old.backing {
                        events.push(raw::Event::Release {
                            backing,
                            bytes: old.initialized.len() as u64 * raw::SLOT_BYTES,
                        });
                    }
                    store.drop_owner(place)?;
                    Outcome::Dropped
                }
                M::Reserve {
                    owner: place,
                    target,
                    dest,
                } => {
                    let old = raw_owner(owner(&before, place)?)?;
                    let response =
                        match store.try_reserve(place, target, responses.get(used).copied()) {
                            Err(typed::Error::Store(dynamic::Error::MissingResponse)) => {
                                if store.snapshot()? != before {
                                    return Err(Error::Invariant);
                                }
                                return Ok(Evaluation {
                                    steps,
                                    completion: Completion::MissingResponse {
                                        site,
                                        owner: place,
                                        target,
                                    },
                                    final_state: before,
                                    final_cursor: cursor_before,
                                    allocations_consumed: used,
                                    unused_allocations: responses.len() - used,
                                });
                            }
                            other => other?,
                        };
                    if response.consumed != (target > old.initialized.len() as u64) {
                        return Err(Error::Invariant);
                    }
                    used += usize::from(response.consumed);
                    let status = match response.outcome {
                        typed::Growth::AlreadySufficient => 0,
                        typed::Growth::Grown => {
                            raw::growth_events(
                                &mut events,
                                &old,
                                &raw_owner(owner(&store.snapshot()?, place)?)?,
                            )?;
                            1
                        }
                        typed::Growth::AllocationDenied => {
                            events.push(raw::Event::Allocate {
                                bytes: target * raw::SLOT_BYTES,
                                backing: None,
                            });
                            2
                        }
                        typed::Growth::CapacityOverflow => return Err(Error::OutsideProfile),
                    };
                    map_result(dest, ResultRole::Reserve, status, None)
                }
                M::Put {
                    owner: place,
                    key,
                    value,
                    dest,
                } => {
                    let (k, v) = map(catalog, place)?;
                    let typed_key = decode(k, key)?;
                    let typed_value = decode(v, value)?;
                    let old = raw_owner(owner(&before, place)?)?;
                    let found = raw::lookup(&mut events, &old, key)?;
                    let (status, previous) = match store.put(place, typed_key, typed_value)? {
                        typed::Put::Replaced { slot, previous } if found == Some(slot) => {
                            raw::lane(
                                &mut events,
                                old.backing.ok_or(Error::Invariant)?,
                                slot,
                                2,
                                value,
                                true,
                            );
                            (1, previous)
                        }
                        typed::Put::Inserted { slot } if found.is_none() => {
                            let backing = old.backing.ok_or(Error::Invariant)?;
                            if raw::vacancy(&mut events, backing, &old.initialized, key)
                                != Some(slot)
                            {
                                return Err(Error::Invariant);
                            }
                            raw::insert(&mut events, backing, slot, key, value);
                            (0, decode(v, 0)?)
                        }
                        typed::Put::Full { key: k, value: x }
                            if (k, x) == (typed_key, typed_value) && found.is_none() =>
                        {
                            if let Some(backing) = old.backing
                                && raw::vacancy(&mut events, backing, &old.initialized, key)
                                    .is_some()
                            {
                                return Err(Error::Invariant);
                            }
                            (2, decode(v, 0)?)
                        }
                        _ => return Err(Error::Invariant),
                    };
                    map_result(dest, ResultRole::Put(v), status, Some(previous))
                }
                M::Get {
                    owner: place,
                    key,
                    dest,
                }
                | M::Remove {
                    owner: place,
                    key,
                    dest,
                } => {
                    let (k, v) = map(catalog, place)?;
                    let old = raw_owner(owner(&before, place)?)?;
                    let found = raw::lookup(&mut events, &old, key)?;
                    let key = decode(k, key)?;
                    let deleting = matches!(op, M::Remove { .. });
                    let result = if deleting {
                        store.remove(place, key)?
                    } else {
                        store.get(place, key)?
                    };
                    if found
                        .map(|i| decode(v, old.initialized[i].value))
                        .transpose()?
                        != result
                    {
                        return Err(Error::Invariant);
                    }
                    if deleting && let Some(i) = found {
                        raw::lane(
                            &mut events,
                            old.backing.ok_or(Error::Invariant)?,
                            i,
                            0,
                            0,
                            true,
                        );
                    }
                    map_result(
                        dest,
                        ResultRole::Lookup(v),
                        u64::from(result.is_some()),
                        Some(result.unwrap_or(decode(v, 0)?)),
                    )
                }
            },
        };
        let after = store.snapshot()?;
        let cursor_after = active.as_ref().map(|a| a.view);
        if let Some(view) = cursor_after {
            validate_view(&after, view)?;
        } else if !after.loans.is_empty() {
            return Err(Error::Cursor);
        }
        if let Some(view) = cursor_before
            && owner(&before, view.owner)? != owner(&after, view.owner)?
        {
            return Err(Error::Permission);
        }
        mappings(&after)?;
        steps.push(Step {
            operation,
            before,
            after,
            cursor_before,
            cursor_after,
            outcome,
            events,
        });
    }
    let final_state = store.snapshot()?;
    if active.is_some() || !final_state.owners.is_empty() || !final_state.loans.is_empty() {
        return Err(Error::Invariant);
    }
    let result = returned(graph, &steps)?;
    Ok(Evaluation {
        steps,
        completion: Completion::Returned(result),
        final_state,
        final_cursor: None,
        allocations_consumed: used,
        unused_allocations: responses.len() - used,
    })
}
