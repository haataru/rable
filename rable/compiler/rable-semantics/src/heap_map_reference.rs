//! Independent expected semantics and aligned heap footprint for the private
//! first native map profile. The dynamic reference's 17-byte arithmetic is
//! intentionally not its target layout. No allocator, native code or host I/O.
use crate::{
    dynamic_map_reference::{Entry, Error, Growth, Limits, OwnerSnapshot, Put, Snapshot, Store},
    resource_reference::ReserveResponse,
};

pub const SLOT_BYTES: u64 = 24;
pub const MAX_SLOTS: u64 = 8;
pub const MAX_LIVE_AND_TEMPORARY_BYTES: u64 = 3 * MAX_SLOTS * SLOT_BYTES;
pub const MAX_OPERATIONS: usize = 64;
pub const MAX_OWNER_LOCALS: usize = 8;
pub const MAX_GROWTH_SITES: usize = 3;

use std::collections::BTreeSet;

pub use rable_x86_model::HeapMapTier;

pub type Place = usize;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Operation {
    Empty { owner: Place },
    Reserve { owner: Place, target: u64 },
    Put { owner: Place, key: u64, value: u64 },
    Get { owner: Place, key: u64 },
    Remove { owner: Place, key: u64 },
    Move { source: Place, dest: Place },
    Drop { owner: Place },
}

/// The two scalar result lanes. For creation, the logical owner identity is
/// distinct from the runtime's opaque token; its binding must be observed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Outcome {
    Created { identity: u64 },
    Pair { status: u64, value: u64 },
    Moved,
    Dropped,
}

/// Logical backing generations, never addresses. The machine comparison must
/// bind each available allocation's exact live address to a fresh generation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Mapping {
    pub backing: u64,
    pub bytes: Vec<u8>,
}

/// Every aligned eight-byte access is expanded to little-endian bytes by the
/// comparison adapter. Same-value writes still appear in the trace.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Event {
    Allocate {
        bytes: u64,
        backing: Option<u64>,
    },
    Release {
        backing: u64,
        bytes: u64,
    },
    Lane {
        backing: u64,
        offset: u64,
        value: u64,
        write: bool,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Step {
    pub operation: Operation,
    pub outcome: Outcome,
    pub before: Snapshot,
    pub after: Snapshot,
    pub events: Vec<Event>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Completion {
    Finished,
    MissingResponse { site: usize },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MissingBoundary {
    pub owner: Place,
    pub target: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Evaluation {
    tier: HeapMapTier,
    pub steps: Vec<Step>,
    pub completion: Completion,
    pub missing: Option<MissingBoundary>,
    pub allocations_consumed: usize,
    pub unused_allocations: usize,
}

impl Evaluation {
    /// A wide evaluation cannot be re-labelled as the legacy narrow profile.
    pub fn tier(&self) -> HeapMapTier {
        self.tier
    }
}

/// The tier selector is shared vocabulary only; reference bounds and
/// eligibility are defined independently of decoder/runtime geometry.
fn max_slots(tier: HeapMapTier) -> u64 {
    match tier {
        HeapMapTier::Slots8 => 8,
        HeapMapTier::Slots16 => 16,
        HeapMapTier::Slots64 => 64,
        HeapMapTier::Slots256 => 256,
        HeapMapTier::Slots4096 => 4096,
    }
}

fn max_operations(tier: HeapMapTier) -> usize {
    if tier == HeapMapTier::Slots4096 {
        16
    } else {
        MAX_OPERATIONS
    }
}
fn max_growth_sites(tier: HeapMapTier) -> usize {
    if tier == HeapMapTier::Slots4096 {
        2
    } else {
        MAX_GROWTH_SITES
    }
}
fn peak_bytes(tier: HeapMapTier) -> u64 {
    // Strictly at most two grants can be consumed in this private sparse
    // tier, including a temporary rehash table. Existing profiles keep
    // their previous three-map horizon.
    let maps = if tier == HeapMapTier::Slots4096 { 2 } else { 3 };
    maps * max_slots(tier) * SLOT_BYTES
}

fn event_limit(tier: HeapMapTier, reserve: bool) -> Option<usize> {
    match (tier, reserve) {
        // Preserve the old narrow reference and decoder work bounds.
        (HeapMapTier::Slots8, _) => None,
        (HeapMapTier::Slots16, true) => Some(1_058),
        (HeapMapTier::Slots16, false) => Some(424),
        (HeapMapTier::Slots64, true) => Some(7_298),
        (HeapMapTier::Slots64, false) => Some(1_576),
        // At most 60 earlier successful inserts: create, drop, prior
        // nonzero reserve, current reserve/put consume four of 64 sites.
        // Strict growth old <= 128. 768 fresh zero lanes + 128 old tags
        // + 120 payload reads + sum(1..=60) vacancy reads + 180 writes
        // = 3026 lanes; 24,210 byte events incl exact map/unmap. The
        // explicit shared decoder work budget has conservative headroom.
        (HeapMapTier::Slots256, true) => Some(32_768),
        // 256 tag scan + 60 occupied keys + <=61 vacancy tags + 3 writes.
        (HeapMapTier::Slots256, false) => Some(3_040),
        // 16 sites / 2 positive reserves => <=12 earlier successful puts
        // at a strict growth (create/drop/old reserve/current reserve).
        // 12,288 fresh zeros + 2,048 old tags + 24 key/value reads + 78
        // cyclic probes + 36 writes = 14,474 lanes => 115,794 byte events
        // incl map/unmap. Shared private work cap leaves measured headroom.
        (HeapMapTier::Slots4096, true) => Some(131_072),
        // 4,096 tags + 12 occupied keys + <=13 probe tags +3 writes.
        (HeapMapTier::Slots4096, false) => Some(32_992),
    }
}

fn total_event_limit(tier: HeapMapTier) -> Option<usize> {
    match tier {
        HeapMapTier::Slots8 => None,
        HeapMapTier::Slots16 => Some(32_768),
        HeapMapTier::Slots64 => Some(131_072),
        // r <= 3 positive reserve sites. (64-r)*3040+r*24210 <= 258070.
        // Zero reserves consume no allocation or heap accesses.
        HeapMapTier::Slots256 => Some(327_680),
        // (16-r)*32992+r*115794 <= 693476 with r<=2.
        HeapMapTier::Slots4096 => Some(1_048_576),
    }
}

fn event_count(events: &[Event]) -> Result<usize, Error> {
    events.iter().try_fold(0usize, |n, event| {
        n.checked_add(if matches!(event, Event::Lane { .. }) {
            8
        } else {
            1
        })
        .ok_or(Error::OutsideProfile)
    })
}

fn owner(snapshot: &Snapshot, place: Place) -> Result<&OwnerSnapshot, Error> {
    snapshot
        .owners
        .iter()
        .find(|o| o.place == place)
        .ok_or(Error::UnknownPlace)
}

fn valid_cap(tier: HeapMapTier, cap: u64) -> bool {
    cap == 0 || (2..=max_slots(tier)).contains(&cap) && cap.is_power_of_two()
}

fn lane_bytes(e: Entry) -> [u8; SLOT_BYTES as usize] {
    let mut bytes = [0; SLOT_BYTES as usize];
    bytes[..8].copy_from_slice(&u64::from(e.occupied).to_le_bytes());
    bytes[8..16].copy_from_slice(&e.key.to_le_bytes());
    bytes[16..].copy_from_slice(&e.value.to_le_bytes());
    bytes
}

/// Project all allocated bytes, including stale lanes of every vacant slot.
/// Empty owners have no mapping; equal sizes or contents don't imply identity.
pub fn mappings(snapshot: &Snapshot) -> Result<Vec<Mapping>, Error> {
    mappings_tier(HeapMapTier::Slots8, snapshot)
}

pub fn mappings_tier(tier: HeapMapTier, snapshot: &Snapshot) -> Result<Vec<Mapping>, Error> {
    let mut result = Vec::new();
    for o in &snapshot.owners {
        let cap = o.initialized.len() as u64;
        if !valid_cap(tier, cap) || (cap == 0) != o.backing.is_none() {
            return Err(Error::OutsideProfile);
        }
        if let Some(backing) = o.backing {
            result.push(Mapping {
                backing,
                bytes: o.initialized.iter().flat_map(|&e| lane_bytes(e)).collect(),
            });
        }
    }
    result.sort_by_key(|m| m.backing);
    if result.windows(2).any(|p| p[0].backing == p[1].backing) {
        return Err(Error::Invariant);
    }
    if result.len() > 2
        || result.iter().map(|m| m.bytes.len() as u64).sum::<u64>() > peak_bytes(tier)
    {
        return Err(Error::OutsideProfile);
    }
    Ok(result)
}

pub(crate) fn lane(
    events: &mut Vec<Event>,
    backing: u64,
    slot: usize,
    field: u64,
    value: u64,
    write: bool,
) {
    events.push(Event::Lane {
        backing,
        offset: slot as u64 * SLOT_BYTES + field * 8,
        value,
        write,
    });
}

/// Scan every actual slot, not just the prefix before a previous deletion.
/// Read only occupied keys and the matching value once after the scan.
pub(crate) fn lookup(
    events: &mut Vec<Event>,
    o: &OwnerSnapshot,
    key: u64,
) -> Result<Option<usize>, Error> {
    let Some(backing) = o.backing else {
        return Ok(None);
    };
    let mut matched = None;
    for (i, e) in o.initialized.iter().enumerate() {
        lane(events, backing, i, 0, u64::from(e.occupied), false);
        if e.occupied {
            lane(events, backing, i, 1, e.key, false);
            if e.key == key && matched.replace(i).is_some() {
                return Err(Error::Invariant);
            }
        }
    }
    if let Some(i) = matched {
        lane(events, backing, i, 2, o.initialized[i].value, false);
    }
    Ok(matched)
}

pub(crate) fn vacancy(
    events: &mut Vec<Event>,
    backing: u64,
    slots: &[Entry],
    key: u64,
) -> Option<usize> {
    let n = slots.len();
    if n == 0 {
        return None;
    }
    let start = (key % n as u64) as usize;
    for delta in 0..n {
        let i = (start + delta) % n;
        lane(events, backing, i, 0, u64::from(slots[i].occupied), false);
        if !slots[i].occupied {
            return Some(i);
        }
    }
    None
}

pub(crate) fn insert(events: &mut Vec<Event>, backing: u64, slot: usize, key: u64, value: u64) {
    lane(events, backing, slot, 1, key, true);
    lane(events, backing, slot, 2, value, true);
    lane(events, backing, slot, 0, 1, true);
}

pub(crate) fn growth_events(
    events: &mut Vec<Event>,
    old: &OwnerSnapshot,
    next: &OwnerSnapshot,
) -> Result<(), Error> {
    let backing = next.backing.ok_or(Error::Invariant)?;
    if Some(backing) == old.backing || old.identity != next.identity {
        return Err(Error::Invariant);
    }
    let cap = next.initialized.len();
    events.push(Event::Allocate {
        bytes: cap as u64 * SLOT_BYTES,
        backing: Some(backing),
    });
    let mut initialized = vec![Entry::default(); cap];
    for i in 0..cap {
        for field in 0..3 {
            lane(events, backing, i, field, 0, true);
        }
    }
    if let Some(old_backing) = old.backing {
        for (i, e) in old.initialized.iter().enumerate() {
            lane(events, old_backing, i, 0, u64::from(e.occupied), false);
            if e.occupied {
                lane(events, old_backing, i, 1, e.key, false);
                lane(events, old_backing, i, 2, e.value, false);
                let slot = vacancy(events, backing, &initialized, e.key).ok_or(Error::Invariant)?;
                insert(events, backing, slot, e.key, e.value);
                initialized[slot] = *e;
            }
        }
        // The retiring extent is the old exact slot allocation, not page slack.
        events.push(Event::Release {
            backing: old_backing,
            bytes: old.initialized.len() as u64 * SLOT_BYTES,
        });
    }
    if initialized != next.initialized {
        return Err(Error::Invariant);
    }
    Ok(())
}

fn pair(status: u64, value: u64) -> Outcome {
    Outcome::Pair { status, value }
}

/// Evaluate a closed sequence of literal operations. Non-profile structure is
/// an error, never OOM. Missing allocation responses are explicitly
/// inconclusive and expose only the completed prefix, not a fictional denial.
/// A full run must drop every owner. No native return or source-proof claim.
pub fn evaluate(ops: &[Operation], responses: &[ReserveResponse]) -> Result<Evaluation, Error> {
    evaluate_tier(HeapMapTier::Slots8, ops, responses)
}

pub fn evaluate_tier(
    tier: HeapMapTier,
    ops: &[Operation],
    responses: &[ReserveResponse],
) -> Result<Evaluation, Error> {
    if ops.len() > max_operations(tier)
        || responses.len() > max_growth_sites(tier)
        || ops
            .iter()
            .filter(|o| matches!(o, Operation::Reserve { target, .. } if *target > 0))
            .count()
            > max_growth_sites(tier)
        || ops
            .iter()
            .any(|o| matches!(o, Operation::Reserve { target, .. } if !valid_cap(tier,*target)))
    {
        return Err(Error::OutsideProfile);
    }
    // Straight-line ownership is independent of reserve success. Validate
    // the whole operation graph before admitting any short response prefix.
    let mut declared = BTreeSet::new();
    let mut live = BTreeSet::new();
    for &op in ops {
        let introduce =
            |place: Place, declared: &mut BTreeSet<Place>, live: &mut BTreeSet<Place>| {
                if place >= MAX_OWNER_LOCALS {
                    return Err(Error::OutsideProfile);
                }
                if !declared.insert(place) || !live.insert(place) {
                    return Err(Error::OccupiedPlace);
                }
                if live.len() > 2 {
                    return Err(Error::OutsideProfile);
                }
                Ok(())
            };
        match op {
            Operation::Empty { owner } => introduce(owner, &mut declared, &mut live)?,
            Operation::Move { source, dest } => {
                if !live.remove(&source) {
                    return Err(Error::UnknownPlace);
                }
                introduce(dest, &mut declared, &mut live)?;
            }
            Operation::Drop { owner } => {
                if !live.remove(&owner) {
                    return Err(Error::UnknownPlace);
                }
            }
            Operation::Reserve { owner, .. }
            | Operation::Put { owner, .. }
            | Operation::Get { owner, .. }
            | Operation::Remove { owner, .. } => {
                if !live.contains(&owner) {
                    return Err(Error::UnknownPlace);
                }
            }
        }
    }
    if !live.is_empty() {
        return Err(Error::Invariant);
    }
    let mut store = Store::new(Limits {
        table_slots: max_slots(tier),
        live_and_temporary_slots: peak_bytes(tier) / SLOT_BYTES,
        owners: 2,
        loans: 0,
        generations: max_operations(tier) as u64,
    })?;
    let mut steps = Vec::new();
    let mut used = 0;
    let mut event_total = 0usize;
    for (site, &operation) in ops.iter().enumerate() {
        let before = store.snapshot();
        let mut events = Vec::new();
        let outcome = match operation {
            Operation::Empty { owner } => Outcome::Created {
                identity: store.create(owner)?,
            },
            Operation::Reserve {
                owner: place,
                target,
            } => {
                let old = owner(&before, place)?;
                let wants_growth = target > old.initialized.len() as u64;
                if wants_growth {
                    let live_maps = mappings_tier(tier, &before)?;
                    if tier == HeapMapTier::Slots4096 && live_maps.len() >= 2 {
                        return Err(Error::OutsideProfile);
                    }
                    let live: u64 = live_maps.iter().map(|m| m.bytes.len() as u64).sum();
                    if live
                        .checked_add(
                            target
                                .checked_mul(SLOT_BYTES)
                                .ok_or(Error::OutsideProfile)?,
                        )
                        .is_none_or(|n| n > peak_bytes(tier))
                    {
                        return Err(Error::OutsideProfile);
                    }
                }
                let response = responses.get(used).copied();
                let growth = match store.try_reserve(place, target, response) {
                    Err(Error::MissingResponse) => {
                        return Ok(Evaluation {
                            tier,
                            steps,
                            completion: Completion::MissingResponse { site },
                            missing: Some(MissingBoundary {
                                owner: place,
                                target,
                            }),
                            allocations_consumed: used,
                            unused_allocations: responses.len() - used,
                        });
                    }
                    other => other?,
                };
                if growth.consumed != wants_growth {
                    return Err(Error::Invariant);
                }
                used += usize::from(growth.consumed);
                match growth.outcome {
                    Growth::AlreadySufficient => pair(0, 0),
                    Growth::Grown => {
                        growth_events(&mut events, old, owner(&store.snapshot(), place)?)?;
                        pair(1, 0)
                    }
                    Growth::AllocationDenied => {
                        events.push(Event::Allocate {
                            bytes: target * SLOT_BYTES,
                            backing: None,
                        });
                        pair(2, 0)
                    }
                    Growth::CapacityOverflow => return Err(Error::OutsideProfile),
                }
            }
            Operation::Put {
                owner: place,
                key,
                value,
            } => {
                let old = owner(&before, place)?;
                let found = lookup(&mut events, old, key)?;
                let outcome = store.put(place, key, value)?;
                match outcome {
                    Put::Replaced { slot, previous } if found == Some(slot) => {
                        lane(
                            &mut events,
                            old.backing.ok_or(Error::Invariant)?,
                            slot,
                            2,
                            value,
                            true,
                        );
                        pair(1, previous)
                    }
                    Put::Inserted { slot } if found.is_none() => {
                        let backing = old.backing.ok_or(Error::Invariant)?;
                        if vacancy(&mut events, backing, &old.initialized, key) != Some(slot) {
                            return Err(Error::Invariant);
                        }
                        insert(&mut events, backing, slot, key, value);
                        pair(0, 0)
                    }
                    Put::Full { .. } if found.is_none() => {
                        if let Some(backing) = old.backing
                            && vacancy(&mut events, backing, &old.initialized, key).is_some()
                        {
                            return Err(Error::Invariant);
                        }
                        pair(2, 0)
                    }
                    _ => return Err(Error::Invariant),
                }
            }
            Operation::Get { owner: place, key } | Operation::Remove { owner: place, key } => {
                let old = owner(&before, place)?;
                let found = lookup(&mut events, old, key)?;
                let deleting = matches!(operation, Operation::Remove { .. });
                let result = if deleting {
                    store.remove(place, key)?
                } else {
                    store.get(place, key)?
                };
                if found.map(|slot| old.initialized[slot].value) != result {
                    return Err(Error::Invariant);
                }
                if deleting && let Some(slot) = found {
                    lane(
                        &mut events,
                        old.backing.ok_or(Error::Invariant)?,
                        slot,
                        0,
                        0,
                        true,
                    );
                }
                result.map_or(pair(0, 0), |value| pair(1, value))
            }
            Operation::Move { source, dest } => {
                store.move_owner(source, dest)?;
                Outcome::Moved
            }
            Operation::Drop { owner: place } => {
                let old = owner(&before, place)?;
                if let Some(backing) = old.backing {
                    events.push(Event::Release {
                        backing,
                        bytes: old.initialized.len() as u64 * SLOT_BYTES,
                    });
                }
                store.drop_owner(place)?;
                Outcome::Dropped
            }
        };
        let after = store.snapshot();
        mappings_tier(tier, &after)?;
        let count = event_count(&events)?;
        event_total = event_total
            .checked_add(count)
            .ok_or(Error::OutsideProfile)?;
        if event_limit(tier, matches!(operation, Operation::Reserve { .. }))
            .is_some_and(|max| count > max)
            || total_event_limit(tier).is_some_and(|max| event_total > max)
        {
            return Err(Error::OutsideProfile);
        }
        steps.push(Step {
            operation,
            outcome,
            before,
            after,
            events,
        });
    }
    if !store.snapshot().owners.is_empty() {
        return Err(Error::Invariant);
    }
    Ok(Evaluation {
        tier,
        steps,
        completion: Completion::Finished,
        missing: None,
        allocations_consumed: used,
        unused_allocations: responses.len() - used,
    })
}
