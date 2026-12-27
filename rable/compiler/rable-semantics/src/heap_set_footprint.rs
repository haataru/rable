//! Independent expected footprint of the first narrow typed set facade.
//! Uses the existing typed Store/allocator reference and aligned map lane
//! helpers; no source admission, native runtime, or new allocation domain.
//! Duplicate set insertion is read-only and does not bump owner revision.
use crate::{
    dynamic_map_reference as dynamic, heap_map_reference as map,
    resource_reference::ReserveResponse, typed_map_reference as typed,
};
use std::collections::BTreeSet;
pub use typed::{CollectionType, Scalar, ScalarKind};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Operation {
    Empty { owner: usize },
    Reserve { owner: usize, target: u64 },
    Insert { owner: usize, key: Scalar },
    Contains { owner: usize, key: Scalar },
    Remove { owner: usize, key: Scalar },
    Move { source: usize, dest: usize },
    Drop { owner: usize },
}

/// Separate source result roles; no set value/previous payload is exposed.
/// The common runtime wire pair uses an inaccessible neutral second word.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResultRole {
    ReserveStatus(u64),
    InsertStatus(u64),
    ContainsPresent(bool),
    RemovePresent(bool),
}
impl ResultRole {
    pub fn wire(self) -> [u64; 2] {
        [
            match self {
                Self::ReserveStatus(s) | Self::InsertStatus(s) => s,
                Self::ContainsPresent(p) | Self::RemovePresent(p) => u64::from(p),
            },
            0,
        ]
    }
    pub fn scalar(self) -> Scalar {
        match self {
            Self::ReserveStatus(s) | Self::InsertStatus(s) => Scalar::U64(s),
            Self::ContainsPresent(p) | Self::RemovePresent(p) => Scalar::Bool(p),
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Outcome {
    Created { identity: u64 },
    Result(ResultRole),
    Moved,
    Dropped,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Step {
    pub operation: Operation,
    pub before: typed::Snapshot,
    pub after: typed::Snapshot,
    pub outcome: Outcome,
    pub events: Vec<map::Event>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Evaluation {
    pub steps: Vec<Step>,
    pub completion: map::Completion,
    pub missing: Option<map::MissingBoundary>,
    pub allocations_consumed: usize,
    pub unused_allocations: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    OwnerCatalog,
    WrongCollection,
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

fn key_kind(catalog: &[CollectionType], owner: usize) -> Result<ScalarKind, Error> {
    match catalog.get(owner).ok_or(Error::OwnerCatalog)? {
        CollectionType::Set { key } => Ok(*key),
        CollectionType::Map { .. } => Err(Error::WrongCollection),
    }
}
fn word(kind: ScalarKind, key: Scalar) -> Result<u64, Error> {
    kind.encode(key).map_err(|e| Error::Typed(e.into()))
}
fn introduce(
    catalog: &[CollectionType],
    owner: usize,
    seen: &mut BTreeSet<usize>,
    live: &mut BTreeSet<usize>,
) -> Result<(), Error> {
    key_kind(catalog, owner)?;
    if !seen.insert(owner) || !live.insert(owner) || live.len() > 2 {
        return Err(Error::OwnerCatalog);
    }
    Ok(())
}
fn require_live(live: &BTreeSet<usize>, owner: usize) -> Result<(), Error> {
    if live.contains(&owner) {
        Ok(())
    } else {
        Err(Error::OwnerCatalog)
    }
}
fn check_graph(
    catalog: &[CollectionType],
    ops: &[Operation],
    responses: &[ReserveResponse],
) -> Result<(), Error> {
    if catalog.is_empty()
        || catalog.len() > map::MAX_OWNER_LOCALS
        || ops.len() > map::MAX_OPERATIONS
        || responses.len() > map::MAX_GROWTH_SITES
        || ops
            .iter()
            .filter(|o| matches!(o,Operation::Reserve{target,..} if *target>0))
            .count()
            > map::MAX_GROWTH_SITES
        || ops
            .iter()
            .any(|o| matches!(o,Operation::Reserve{target,..} if !matches!(*target,0|2|4|8)))
    {
        return Err(dynamic::Error::OutsideProfile.into());
    }
    let mut seen = BTreeSet::new();
    let mut live = BTreeSet::new();
    for &op in ops {
        match op {
            Operation::Empty { owner } => introduce(catalog, owner, &mut seen, &mut live)?,
            Operation::Reserve { owner, .. } => require_live(&live, owner)?,
            Operation::Insert { owner, key }
            | Operation::Contains { owner, key }
            | Operation::Remove { owner, key } => {
                require_live(&live, owner)?;
                word(key_kind(catalog, owner)?, key)?;
            }
            Operation::Move { source, dest } => {
                require_live(&live, source)?;
                if key_kind(catalog, source)? != key_kind(catalog, dest)? {
                    return Err(Error::WrongCollection);
                }
                live.remove(&source);
                introduce(catalog, dest, &mut seen, &mut live)?;
            }
            Operation::Drop { owner } => {
                require_live(&live, owner)?;
                live.remove(&owner);
            }
        }
    }
    if !live.is_empty() || !seen.iter().copied().eq(0..catalog.len()) {
        return Err(Error::OwnerCatalog);
    }
    Ok(())
}

fn raw_owner(owner: &typed::OwnerSnapshot) -> Result<dynamic::OwnerSnapshot, Error> {
    let CollectionType::Set { key } = owner.collection else {
        return Err(Error::WrongCollection);
    };
    let mut initialized = Vec::new();
    for slot in &owner.slots {
        // Neutral word holds even in a stale, unoccupied slot. A typed
        // value (even U64(0)) is not the inaccessible neutral lane.
        if slot.value.is_some() {
            return Err(Error::Invariant);
        }
        initialized.push(dynamic::Entry {
            occupied: slot.occupied,
            key: word(key, slot.key)?,
            value: 0,
        });
    }
    Ok(dynamic::OwnerSnapshot {
        place: owner.place,
        identity: owner.identity,
        backing: owner.backing,
        revision: owner.revision,
        initialized,
        len: owner.len,
    })
}
fn owner(s: &typed::Snapshot, place: usize) -> Result<dynamic::OwnerSnapshot, Error> {
    let t = s
        .owners
        .iter()
        .find(|o| o.place == place)
        .ok_or(Error::OwnerCatalog)?;
    if !s.witnesses.contains(&(t.identity, t.collection)) {
        return Err(Error::Invariant);
    }
    raw_owner(t)
}

/// Exact 24-byte backing projection, shared with the existing raw map.
/// Every stale and occupied neutral value lane remains eight zero bytes.
pub(crate) fn raw_snapshot(s: &typed::Snapshot) -> Result<dynamic::Snapshot, Error> {
    Ok(dynamic::Snapshot {
        owners: s
            .owners
            .iter()
            .map(|o| owner(s, o.place))
            .collect::<Result<Vec<_>, _>>()?,
        loans: s.loans.clone(),
        retired_owners: s.retired_owners.clone(),
        retired_backings: s.retired_backings.clone(),
        ended_loans: s.ended_loans.clone(),
        next_owner: s.next_owner,
        next_backing: s.next_backing,
        next_loan: s.next_loan,
    })
}

pub fn mappings(s: &typed::Snapshot) -> Result<Vec<map::Mapping>, Error> {
    Ok(map::mappings(&raw_snapshot(s)?)?)
}

/// Model a closed straight-line set graph using the same Store and observed
/// allocation vocabulary. The proposed native insert has one full scan:
/// on duplicate, just the matching neutral value read and no mutation;
/// on absence, reuse the map's cyclic vacancy and payload-before-tag writes.
pub fn evaluate(
    catalog: &[CollectionType],
    ops: &[Operation],
    responses: &[ReserveResponse],
) -> Result<Evaluation, Error> {
    check_graph(catalog, ops, responses)?;
    let mut store = typed::Store::new(typed::Limits {
        table_slots: 8,
        live_and_temporary_slots: 24,
        owners: 2,
        loans: 0,
        generations: map::MAX_OPERATIONS as u64,
    })?;
    let mut steps = Vec::new();
    let mut used = 0;
    for (site, &operation) in ops.iter().enumerate() {
        let before = store.snapshot()?;
        let mut events = Vec::new();
        let outcome = match operation {
            Operation::Empty { owner } => Outcome::Created {
                identity: store.create(owner, catalog[owner])?,
            },
            Operation::Reserve {
                owner: place,
                target,
            } => {
                let old = owner(&before, place)?;
                let wants_growth = target > old.initialized.len() as u64;
                let got = match store.try_reserve(place, target, responses.get(used).copied()) {
                    Err(typed::Error::Store(dynamic::Error::MissingResponse)) => {
                        return Ok(Evaluation {
                            steps,
                            completion: map::Completion::MissingResponse { site },
                            missing: Some(map::MissingBoundary {
                                owner: place,
                                target,
                            }),
                            allocations_consumed: used,
                            unused_allocations: responses.len() - used,
                        });
                    }
                    other => other?,
                };
                if got.consumed != wants_growth {
                    return Err(Error::Invariant);
                }
                used += usize::from(got.consumed);
                let status = match got.outcome {
                    typed::Growth::AlreadySufficient => 0,
                    typed::Growth::Grown => {
                        map::growth_events(&mut events, &old, &owner(&store.snapshot()?, place)?)?;
                        1
                    }
                    typed::Growth::AllocationDenied => {
                        events.push(map::Event::Allocate {
                            bytes: target * map::SLOT_BYTES,
                            backing: None,
                        });
                        2
                    }
                    typed::Growth::CapacityOverflow => return Err(Error::Invariant),
                };
                Outcome::Result(ResultRole::ReserveStatus(status))
            }
            Operation::Insert { owner: place, key } => {
                let old = owner(&before, place)?;
                let bits = word(key_kind(catalog, place)?, key)?;
                let found = map::lookup(&mut events, &old, bits)?;
                let status = match store.set_insert(place, key)? {
                    typed::SetPut::AlreadyPresent if found.is_some() => {
                        if store.snapshot()? != before {
                            return Err(Error::Invariant);
                        }
                        1
                    }
                    typed::SetPut::Inserted { slot } if found.is_none() => {
                        let backing = old.backing.ok_or(Error::Invariant)?;
                        if map::vacancy(&mut events, backing, &old.initialized, bits) != Some(slot)
                        {
                            return Err(Error::Invariant);
                        }
                        map::insert(&mut events, backing, slot, bits, 0);
                        0
                    }
                    typed::SetPut::Full { key: returned } if returned == key && found.is_none() => {
                        if let Some(backing) = old.backing
                            && map::vacancy(&mut events, backing, &old.initialized, bits).is_some()
                        {
                            return Err(Error::Invariant);
                        }
                        if store.snapshot()? != before {
                            return Err(Error::Invariant);
                        }
                        2
                    }
                    _ => return Err(Error::Invariant),
                };
                Outcome::Result(ResultRole::InsertStatus(status))
            }
            Operation::Contains { owner: place, key } | Operation::Remove { owner: place, key } => {
                let old = owner(&before, place)?;
                let bits = word(key_kind(catalog, place)?, key)?;
                let found = map::lookup(&mut events, &old, bits)?;
                let deleting = matches!(operation, Operation::Remove { .. });
                let present = if deleting {
                    store.set_remove(place, key)?
                } else {
                    store.set_contains(place, key)?
                };
                if present != found.is_some() {
                    return Err(Error::Invariant);
                }
                if deleting && let Some(slot) = found {
                    map::lane(
                        &mut events,
                        old.backing.ok_or(Error::Invariant)?,
                        slot,
                        0,
                        0,
                        true,
                    );
                } else if store.snapshot()? != before {
                    return Err(Error::Invariant);
                }
                Outcome::Result(if deleting {
                    ResultRole::RemovePresent(present)
                } else {
                    ResultRole::ContainsPresent(present)
                })
            }
            Operation::Move { source, dest } => {
                store.move_owner(source, dest)?;
                Outcome::Moved
            }
            Operation::Drop { owner: place } => {
                let old = owner(&before, place)?;
                if let Some(backing) = old.backing {
                    events.push(map::Event::Release {
                        backing,
                        bytes: old.initialized.len() as u64 * map::SLOT_BYTES,
                    });
                }
                store.drop_owner(place)?;
                Outcome::Dropped
            }
        };
        let after = store.snapshot()?;
        mappings(&after)?;
        steps.push(Step {
            operation,
            before,
            after,
            outcome,
            events,
        });
    }
    if !store.snapshot()?.owners.is_empty() {
        return Err(Error::Invariant);
    }
    Ok(Evaluation {
        steps,
        completion: map::Completion::Finished,
        missing: None,
        allocations_consumed: used,
        unused_allocations: responses.len() - used,
    })
}
