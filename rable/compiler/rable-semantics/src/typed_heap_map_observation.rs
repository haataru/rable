//! Independent canonical wire checks for the closed typed Copy map dialect.
//!
//! The caller MUST bind the owner types and return kind to the exact sealed
//! source/proof and plan, and separately compare the raw byte/event history
//! and typed reference. This checker returns no proof or publication token;
//! caller-provided type labels alone never confer typed admission.
//! No native execution, allocation or source lowering occurs here.
use crate::{
    HeapMapMapping, HeapMapModelRun, HeapMapOperation as Op, HeapMapOperationObservation,
    HeapMapPlan, HeapMapTableState, HeapMapTier,
    typed_map_reference::{CollectionType, ScalarKind},
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    Catalog,
    Site,
    Token,
    Role,
    Snapshot,
    Extent,
    Occupancy,
    Noncanonical { kind: ScalarKind, word: u64 },
    Status,
    Completion,
}

type Result<T> = std::result::Result<T, Error>;
type Roles = BTreeMap<u16, u64>;

/// Deliberately independent of the typed Store's encoder/decoder.
fn canonical(kind: ScalarKind, word: u64) -> Result<()> {
    let accepted = match kind {
        ScalarKind::Bool => word == 0 || word == 1,
        ScalarKind::U8 => word >> 8 == 0,
        ScalarKind::I16 => word >> 16 == 0, // low 16-bit two's complement, not sign extension
        ScalarKind::U64 => true,
    };
    if accepted {
        Ok(())
    } else {
        Err(Error::Noncanonical { kind, word })
    }
}

fn kinds(types: &[CollectionType], role: u16) -> Result<(ScalarKind, ScalarKind)> {
    match types.get(usize::from(role)) {
        Some(CollectionType::Map { key, value }) => Ok((*key, *value)),
        // A Set uses different duplicate/revision semantics. Do not silently
        // lower it as a map on this route, even with a neutral value lane.
        _ => Err(Error::Catalog),
    }
}

fn roles(actual: &[(u16, u64)], expected: &Roles) -> Result<()> {
    if actual.len() == expected.len()
        && actual
            .iter()
            .copied()
            .eq(expected.iter().map(|(&r, &t)| (r, t)))
    {
        Ok(())
    } else {
        Err(Error::Role)
    }
}

fn word(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes.try_into().expect("exact lane slice"))
}

fn slots(bytes: &[u8], key: ScalarKind, value: ScalarKind) -> Result<()> {
    let (rows, remainder) = bytes.as_chunks::<24>();
    if !remainder.is_empty() {
        return Err(Error::Extent);
    }
    let mut keys = BTreeSet::new();
    for row in rows {
        let occupancy = word(&row[..8]);
        let k = word(&row[8..16]);
        let v = word(&row[16..24]);
        // Vacancy is not a sentinel, and stale initialized fields are typed
        // even when not logical members.
        if occupancy > 1 || (occupancy == 1 && !keys.insert(k)) {
            return Err(Error::Occupancy);
        }
        canonical(key, k)?;
        canonical(value, v)?;
    }
    Ok(())
}

fn snapshot(
    types: &[CollectionType],
    tier: HeapMapTier,
    expected: &Roles,
    actual_owners: &[(u16, u64)],
    tables: &[HeapMapTableState],
    mappings: &[HeapMapMapping],
) -> Result<()> {
    roles(actual_owners, expected)?;
    if expected.len() > 2 || tables.len() != expected.len() || mappings.len() > 2 {
        return Err(Error::Snapshot);
    }
    let mut used_tokens = BTreeSet::new();
    let mut used_bases = BTreeSet::new();
    for (&role, &token) in expected {
        let (key, value) = kinds(types, role)?;
        if token == 0 || !used_tokens.insert(token) {
            return Err(Error::Token);
        }
        let table = tables
            .iter()
            .find(|t| t.token == token)
            .ok_or(Error::Snapshot)?;
        let bytes = table.capacity_bytes;
        if bytes != table.initialized_bytes
            || bytes % 24 != 0
            || !tier.allows_slots(bytes / 24)
            || (table.base == 0) != (bytes == 0)
        {
            return Err(Error::Extent);
        }
        if table.base == 0 {
            continue;
        }
        if !used_bases.insert(table.base) {
            return Err(Error::Snapshot);
        }
        let mapping = mappings
            .iter()
            .find(|m| m.base == table.base)
            .ok_or(Error::Snapshot)?;
        if mapping.bytes.len() as u64 != bytes {
            return Err(Error::Extent);
        }
        slots(&mapping.bytes, key, value)?;
    }
    if used_bases.len() != mappings.len() {
        return Err(Error::Snapshot);
    }
    Ok(())
}

fn payload(status: u64, bits: u64, maximum: u64, kind: ScalarKind) -> Result<()> {
    if status > maximum || (status != 1 && bits != 0) {
        return Err(Error::Status);
    }
    if status == 1 {
        canonical(kind, bits)?;
    }
    Ok(())
}

fn operation(
    types: &[CollectionType],
    tier: HeapMapTier,
    plan: &HeapMapPlan,
    index: usize,
    op: &HeapMapOperationObservation,
    live: &mut Roles,
    seen: &mut BTreeSet<u64>,
) -> Result<()> {
    let site = plan.sites.get(index).ok_or(Error::Site)?;
    if op.site as usize != index || op.offset != site.offset || op.kind != site.operation {
        return Err(Error::Site);
    }
    snapshot(
        types,
        tier,
        live,
        &op.owners_before,
        &op.table_before,
        &op.before,
    )?;
    let owner = site.owner;
    let (key, value) = kinds(types, owner)?;
    let [token, a, b, reserved] = op.args;
    let [status, bits] = op.result;
    if reserved != 0 || (site.operation != Op::Put && b != 0) {
        return Err(Error::Site);
    }

    if site.operation == Op::Create {
        if op.args != [0; 4]
            || status == 0
            || bits != 0
            || live.contains_key(&owner)
            || !seen.insert(status)
        {
            return Err(Error::Token);
        }
        live.insert(owner, status);
    } else {
        if live.get(&owner).copied() != Some(token) {
            return Err(Error::Token);
        }
        match site.operation {
            Op::Create => unreachable!(),
            Op::SetInsert => return Err(Error::Catalog),
            Op::Reserve => {
                if !tier.allows_slots(a) || status > 2 || bits != 0 {
                    return Err(Error::Status);
                }
            }
            Op::Put => {
                canonical(key, a)?;
                canonical(value, b)?;
                payload(status, bits, 2, value)?;
            }
            Op::Get | Op::Remove => {
                canonical(key, a)?;
                payload(status, bits, 1, value)?;
            }
            Op::Drop => {
                if a != 0 || status != 0 || bits != 0 {
                    return Err(Error::Status);
                }
                live.remove(&owner);
            }
            Op::Move => {
                let dest = site.dest.ok_or(Error::Catalog)?;
                if a != 0
                    || status != token
                    || bits != 0
                    || live.contains_key(&dest)
                    || kinds(types, dest)? != (key, value)
                {
                    return Err(Error::Role);
                }
                live.remove(&owner);
                live.insert(dest, token);
            }
        }
    }

    snapshot(
        types,
        tier,
        live,
        &op.owners_after,
        &op.table_after,
        &op.after,
    )?;
    if site.operation == Op::Create
        && op
            .table_after
            .iter()
            .find(|t| t.token == status)
            .is_none_or(|t| t.capacity_bytes != 0)
    {
        return Err(Error::Snapshot);
    }
    Ok(())
}

/// Independently check the canonical typed boundary representation of an
/// actual raw machine observation. The gate must supply source-derived
/// immutable owner types, exact same retained plan/image and typed proof;
/// this helper does not establish those premises or compare the raw heap
/// event footprint. Successful raw comparison is separately mandatory.
pub fn check_canonical_observation(
    owner_types: &[CollectionType],
    return_kind: ScalarKind,
    plan: &HeapMapPlan,
    actual: &HeapMapModelRun,
) -> Result<()> {
    if owner_types.is_empty()
        || owner_types.len() > 64
        || plan.sites.len() > 64
        || !plan
            .owner_slots
            .iter()
            .copied()
            .eq(0..owner_types.len() as u16)
    {
        return Err(Error::Catalog);
    }
    for role in &plan.owner_slots {
        kinds(owner_types, *role)?;
    }
    let (ops, tier, mode) = match actual {
        HeapMapModelRun::Complete(o) => (&o.operations, o.tier, o.mode),
        HeapMapModelRun::MissingResponse(o) => (&o.operations, o.tier, o.mode),
    };
    if matches!(tier, HeapMapTier::Slots256 | HeapMapTier::Slots4096) {
        return Err(Error::Catalog);
    }
    if mode != crate::HeapMapMode::Map || ops.len() > plan.sites.len() {
        return Err(Error::Completion);
    }
    let mut live = BTreeMap::new();
    let mut seen = BTreeSet::new();
    let mut prior: Option<&HeapMapOperationObservation> = None;
    for (index, op) in ops.iter().enumerate() {
        if let Some(previous) = prior
            && (op.before != previous.after
                || op.table_before != previous.table_after
                || op.owners_before != previous.owners_after)
        {
            return Err(Error::Snapshot);
        }
        operation(owner_types, tier, plan, index, op, &mut live, &mut seen)?;
        prior = Some(op);
    }
    match actual {
        HeapMapModelRun::Complete(o) => {
            if ops.len() != plan.sites.len()
                || !live.is_empty()
                || o.elf.exit_arg != u64::from(o.elf.exit)
            {
                return Err(Error::Completion);
            }
            canonical(return_kind, o.elf.exit_arg)?;
        }
        HeapMapModelRun::MissingResponse(o) => {
            let p = prior.ok_or(Error::Completion)?;
            let index = ops.len();
            let site = plan.sites.get(index).ok_or(Error::Site)?;
            let token = live.get(&site.owner).copied().ok_or(Error::Token)?;
            let target = o.args[1];
            let old = o
                .tables
                .iter()
                .find(|t| t.token == token)
                .ok_or(Error::Snapshot)?;
            if site.operation != Op::Reserve
                || o.site as usize != index
                || o.offset != site.offset
                || o.args != [token, target, 0, 0]
                || !tier.allows_slots(target)
                || o.requested_bytes != target * 24
                || old.capacity_bytes >= o.requested_bytes
                || o.tables != p.table_after
                || o.owners != p.owners_after
                || o.mappings != p.after
            {
                return Err(Error::Completion);
            }
            snapshot(owner_types, tier, &live, &o.owners, &o.tables, &o.mappings)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ElfObservation, HeapMapMarker, HeapMapMissingResponse, HeapMapObservation, HeapMapSite,
    };
    use ScalarKind::*;
    fn map(key: ScalarKind, value: ScalarKind) -> CollectionType {
        CollectionType::Map { key, value }
    }
    #[test]
    fn exact_scalar_word_domains_including_signed_minimum_and_stale_vacancy() {
        for (kind, good, bad) in [
            (Bool, vec![0, 1], vec![2, u64::MAX]),
            (U8, vec![0, 255], vec![256, u64::MAX]),
            (I16, vec![0, 32_768, 65_535], vec![65_536, u64::MAX]),
            (U64, vec![0, u64::MAX], vec![]),
        ] {
            for word in good {
                assert_eq!(canonical(kind, word), Ok(()));
            }
            for word in bad {
                assert_eq!(
                    canonical(kind, word),
                    Err(Error::Noncanonical { kind, word })
                );
            }
        }
        let row = |tag: u64, key: u64, value: u64| {
            [tag, key, value]
                .into_iter()
                .flat_map(u64::to_le_bytes)
                .collect::<Vec<_>>()
        };
        assert_eq!(slots(&row(0, 1, 65_535), Bool, I16), Ok(()));
        assert_eq!(slots(&row(1, 1, 32_768), Bool, I16), Ok(()));
        assert_eq!(
            slots(&row(0, 2, 0), Bool, I16),
            Err(Error::Noncanonical {
                kind: Bool,
                word: 2
            })
        );
        assert_eq!(
            slots(&row(0, 0, u64::MAX), Bool, I16),
            Err(Error::Noncanonical {
                kind: I16,
                word: u64::MAX
            })
        );
        assert_eq!(slots(&row(2, 0, 0), Bool, I16), Err(Error::Occupancy));
    }

    fn fixture() -> (HeapMapPlan, HeapMapObservation) {
        let ops = [
            Op::Create,
            Op::Reserve,
            Op::Put,
            Op::Remove,
            Op::Move,
            Op::Drop,
        ];
        let sites = ops
            .into_iter()
            .enumerate()
            .map(|(i, operation)| HeapMapSite {
                offset: i as u32 * 16,
                operation,
                owner: u16::from(operation == Op::Drop),
                dest: (operation == Op::Move).then_some(1),
                status: None,
                value: None,
                marker: HeapMapMarker {
                    start: i as u32 * 16 + 5,
                    end: i as u32 * 16 + 10,
                    value: i as u16 + 1,
                },
            })
            .collect::<Vec<_>>();
        let plan = HeapMapPlan {
            frame_size: 128,
            slot_offset: 0,
            slot_words: 3,
            owner_slots: vec![0, 1],
            marker_slot: 2,
            sites,
        };
        let empty = HeapMapTableState {
            token: 1,
            base: 0,
            capacity_bytes: 0,
            initialized_bytes: 0,
        };
        let allocated = HeapMapTableState {
            token: 1,
            base: 4096,
            capacity_bytes: 48,
            initialized_bytes: 48,
        };
        let image = |tag, key, value| HeapMapMapping {
            base: 4096,
            bytes: [0u64, 0, 0, tag, key, value]
                .into_iter()
                .flat_map(u64::to_le_bytes)
                .collect(),
        };
        let mut operations = Vec::new();
        let mut previous: (Vec<(u16, u64)>, Vec<HeapMapTableState>, Vec<HeapMapMapping>) =
            (vec![], vec![], vec![]);
        for (i, (args, result, owners, tables, mappings)) in [
            ([0, 0, 0, 0], [1, 0], vec![(0, 1)], vec![empty], vec![]),
            (
                [1, 2, 0, 0],
                [1, 0],
                vec![(0, 1)],
                vec![allocated],
                vec![image(0, 0, 0)],
            ),
            (
                [1, 1, 65_535, 0],
                [0, 0],
                vec![(0, 1)],
                vec![allocated],
                vec![image(1, 1, 65_535)],
            ),
            (
                [1, 1, 0, 0],
                [1, 65_535],
                vec![(0, 1)],
                vec![allocated],
                vec![image(0, 1, 65_535)],
            ),
            (
                [1, 0, 0, 0],
                [1, 0],
                vec![(1, 1)],
                vec![allocated],
                vec![image(0, 1, 65_535)],
            ),
            ([1, 0, 0, 0], [0, 0], vec![], vec![], vec![]),
        ]
        .into_iter()
        .enumerate()
        {
            operations.push(HeapMapOperationObservation {
                site: i as u32,
                offset: plan.sites[i].offset,
                kind: plan.sites[i].operation,
                args,
                result,
                owners_before: previous.0,
                table_before: previous.1,
                before: previous.2,
                owners_after: owners.clone(),
                table_after: tables.clone(),
                after: mappings.clone(),
                events: vec![],
                descriptor_writes: vec![],
            });
            previous = (owners, tables, mappings);
        }
        let observation = HeapMapObservation {
            mode: crate::HeapMapMode::Map,
            tier: HeapMapTier::Slots8,
            elf: ElfObservation {
                exit: 1,
                exit_arg: 1,
                instructions: 5,
            },
            operations,
            allocations_consumed: 1,
            unused_allocations: 0,
        };
        (plan, observation)
    }

    #[test]
    fn raw_boundaries_validate_types_without_trusting_raw_membership_or_result_bits() {
        let (plan, o) = fixture();
        let types = [map(Bool, I16); 2];
        let check = |obs: HeapMapObservation| {
            check_canonical_observation(&types, Bool, &plan, &HeapMapModelRun::Complete(obs))
        };
        // These are synthetic wire observations, NOT accepted proof/byte histories.
        assert_eq!(check(o.clone()), Ok(()));
        let mut wrong_mode = o.clone();
        wrong_mode.mode = crate::HeapMapMode::Set;
        assert_eq!(check(wrong_mode), Err(Error::Completion));
        for tier in [HeapMapTier::Slots256, HeapMapTier::Slots4096] {
            let mut wider = o.clone();
            wider.tier = tier;
            assert_eq!(check(wider), Err(Error::Catalog));
        }
        let mut stale = o.clone();
        stale.operations[3].after[0].bytes[32] = 2;
        assert!(matches!(
            check(stale),
            Err(Error::Noncanonical {
                kind: Bool,
                word: 2
            })
        ));
        let mut sign_extended = o.clone();
        sign_extended.operations[3].result[1] = u64::MAX;
        assert!(matches!(
            check(sign_extended),
            Err(Error::Noncanonical {
                kind: I16,
                word: u64::MAX
            })
        ));
        let mut wrong_arg = o.clone();
        wrong_arg.operations[2].args[1] = 2;
        assert!(matches!(
            check(wrong_arg),
            Err(Error::Noncanonical {
                kind: Bool,
                word: 2
            })
        ));
        let mut absent_payload = o.clone();
        absent_payload.operations[2].result[1] = 1;
        assert_eq!(check(absent_payload), Err(Error::Status));
        let mut wrong_token = o.clone();
        wrong_token.operations[4].result[0] = 2;
        assert_eq!(check(wrong_token), Err(Error::Role));
        let mut wrong_exit = o.clone();
        wrong_exit.elf.exit = 2;
        wrong_exit.elf.exit_arg = 2;
        assert!(matches!(
            check(wrong_exit),
            Err(Error::Noncanonical {
                kind: Bool,
                word: 2
            })
        ));
        let wrong_types = [map(Bool, I16), map(U8, I16)];
        assert_eq!(
            check_canonical_observation(&wrong_types, Bool, &plan, &HeapMapModelRun::Complete(o)),
            Err(Error::Role)
        );
    }

    #[test]
    fn typed_missing_response_is_exact_prefix_and_cannot_relabel_stale_owner() {
        let (plan, o) = fixture();
        let p = &o.operations[0];
        let mut missing = HeapMapMissingResponse {
            mode: crate::HeapMapMode::Map,
            tier: HeapMapTier::Slots8,
            site: 1,
            offset: plan.sites[1].offset,
            args: [1, 2, 0, 0],
            operations: vec![p.clone()],
            allocations_consumed: 0,
            requested_bytes: 48,
            owners: p.owners_after.clone(),
            tables: p.table_after.clone(),
            mappings: p.after.clone(),
        };
        let types = [map(Bool, I16); 2];
        let check = |m| {
            check_canonical_observation(&types, Bool, &plan, &HeapMapModelRun::MissingResponse(m))
        };
        assert_eq!(check(missing.clone()), Ok(()));
        missing.args[0] = 2;
        assert_eq!(check(missing), Err(Error::Completion));
    }
}
