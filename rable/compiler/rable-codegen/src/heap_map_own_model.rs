//! Test-only own O0 linked caller adapter, retaining the existing exact
//! Map proof/reference and machine comparator. No publication or process.
use super::*;
use rable_semantics::{
    HeapMapEvent, HeapMapMode, HeapMapModelRun, HeapMapObservation, HeapMapPlan,
    HeapMapTier as ModelTier, model_closed_heap_map_elf_tier_checked,
};

fn owner_slots(
    step: &rable_semantics::HeapMapOperationObservation,
    role: u16,
) -> Result<Vec<[u64; 3]>, String> {
    let token = step
        .owners_after
        .iter()
        .find(|(r, _)| *r == role)
        .ok_or("own Map owner absent")?
        .1;
    let table = step
        .table_after
        .iter()
        .find(|t| t.token == token)
        .ok_or("own Map exact table absent")?;
    let raw = step
        .after
        .iter()
        .find(|m| m.base == table.base)
        .ok_or("own Map exact mapping absent")?;
    if raw.bytes.len() as u64 != table.capacity_bytes || !raw.bytes.len().is_multiple_of(24) {
        return Err("own Map table extent differs".into());
    }
    Ok(raw
        .bytes
        .as_chunks::<24>()
        .0
        .iter()
        .map(|s| {
            std::array::from_fn(|i| u64::from_le_bytes(s[8 * i..8 * (i + 1)].try_into().unwrap()))
        })
        .collect())
}
/// Actual memory bytes, not a second run of the reference algorithm. The
/// source fixture's full table wraps, rehashes and retains stale vacant lanes.
fn full_probe_literal(m: &HeapMapObservation) -> Result<(), String> {
    let s = &m.operations;
    if s.len() != 24
        || s[10].result != [1, 41]
        || owner_slots(&s[11], 0)? != [[1, 7, 17], [1, 15, 31], [1, 23, 73], [1, 0, 5]]
        || owner_slots(&s[12], 0)?
            != [
                [1, 15, 31],
                [1, 23, 73],
                [1, 0, 5],
                [0, 0, 0],
                [0, 0, 0],
                [0, 0, 0],
                [0, 0, 0],
                [1, 7, 17],
            ]
        || owner_slots(&s[16], 0)?
            != [
                [1, 15, 31],
                [1, 23, 73],
                [1, 0, 5],
                [1, 31, 51],
                [1, 39, 61],
                [1, 47, 71],
                [1, 55, 81],
                [1, 7, 17],
            ]
        || s[17].result != [2, 0]
        || s[17].before != s[17].after
        || s[17].events.len() != 24 * 8
        || !s[17]
            .events
            .iter()
            .all(|e| matches!(e, HeapMapEvent::Access { write: false, .. }))
        || s[18].result != [1, 51]
        || s[19].result != [1, 81]
        || s[20].result != [1, 13]
        || s[22].result != [1, 5]
        || m.elf.exit_arg != 81
    {
        return Err("own Map literal complete probe/old values/rehash differs".into());
    }
    let after = owner_slots(&s[19], 0)?;
    if after[3] != [0, 31, 51]
        || after[6] != [1, 55, 99]
        || owner_slots(&s[19], 1)? != owner_slots(&s[8], 1)?
        || !s[23].after.is_empty()
    {
        return Err("own Map literal stale vacancy or suspended peer differs".into());
    }
    // Real model allocation and release of distinct buffers on successful
    // growth, not just changed logical backing numbers.
    let allocated = s[12].events.iter().find_map(|e| match e {
        HeapMapEvent::Allocate {
            bytes: 192,
            base: Some(base),
        } => Some(*base),
        _ => None,
    });
    let released = s[12].events.iter().find_map(|e| match e {
        HeapMapEvent::Release { bytes: 96, base } => Some(*base),
        _ => None,
    });
    if allocated.is_none() || released.is_none() || allocated == released {
        return Err("own Map literal rehash backing transaction differs".into());
    }
    Ok(())
}

/// The supplied source proof, actual retained image and descriptor have
/// already been bound to the compiler-produced own caller. Re-run the
/// original independent fixed pure gate and same-image model directly.
pub(crate) fn check_own_fixed_map(
    original: &VerifiedHeapMap,
    image: &[u8],
    plan: &HeapMapPlan,
    mut retained: impl FnMut() -> Result<(), String>,
) -> Result<(usize, u8), String> {
    let f = FIXTURES
        .into_iter()
        .find(|f| f.source == original.graph().source())
        .ok_or("own Map source outside fixed catalog")?;
    let prepared = prepare_pure(f)?;
    let graph = original.graph();
    if prepared.verified.graph() != graph
        || prepared.verified.histories() != original.histories()
        || graph.tier() != graph::HeapMapTier::Slots8
    {
        return Err("own Map original proof differs from existing pure gate".into());
    }
    compare_catalog(graph, plan)?;
    retained()?;
    if model_closed_heap_map_elf_tier_checked(image, FUEL, plan, &[], ModelTier::Slots16).is_ok() {
        return Err("own Map wrong runtime tier accepted".into());
    }
    let mut normal = None;
    let mut total = 0;
    for h in &prepared.histories {
        retained()?;
        let actual = observe(graph, image, plan, &h.responses)?;
        retained()?;
        compare_machine_history(graph, plan, h, &actual)?;
        check_altered_machine_history(graph, plan, h, actual.clone())?;
        if h.responses == vec![Available; f.k] {
            let HeapMapModelRun::Complete(m) = actual else {
                return Err("own Map normal history incomplete".into());
            };
            if m.mode != HeapMapMode::Map
                || m.tier != ModelTier::Slots8
                || m.elf.exit_arg != f.complete_returns[(1 << f.k) - 1]
            {
                return Err("own Map normal literal exit/mode differs".into());
            }
            if f.name == "full_probe_hole" {
                full_probe_literal(&m)?;
            }
            if normal.replace(m.elf.exit).is_some() {
                return Err("own Map duplicate normal history".into());
            }
        }
        total += 1;
    }
    if total != (1 << (f.k + 1)) - 1
        || observe(graph, image, plan, &vec![Available; f.k + 1]).is_ok()
    {
        return Err("own Map history extent differs".into());
    }
    retained()?;
    Ok((total, normal.ok_or("own Map normal history missing")?))
}
