//! Test-only independent original typed Map model gate on own caller bytes.
//! Exact nominal owner types and raw machine table bytes remain in the
//! original typed comparator. No legacy graph conversion or host launch.
use super::*;
use rable_semantics::{HeapMapMode, HeapMapObservation, HeapMapOperationObservation};

pub(crate) fn own_typed_map_catalog() -> [(&'static str, &'static str, usize, u8); 2] {
    [
        ("typed_i16_bool_peer", STATUS, 15, 1),
        ("typed_u8_i16_peer", PAYLOAD, 15, 73),
    ]
}
fn owner_bytes(step: &HeapMapOperationObservation, role: u16) -> Result<&[u8], String> {
    let token = step
        .owners_after
        .iter()
        .find(|&(r, _)| *r == role)
        .ok_or("own typed peer owner absent")?
        .1;
    let table = step
        .table_after
        .iter()
        .find(|t| t.token == token)
        .ok_or("own typed peer table absent")?;
    let raw = step
        .after
        .iter()
        .find(|m| m.base == table.base)
        .ok_or("own typed peer mapping absent")?;
    if raw.bytes.len() as u64 != table.capacity_bytes {
        return Err("own typed peer extent differs".into());
    }
    Ok(&raw.bytes)
}
fn literal_normal(source: &str, o: &HeapMapObservation) -> Result<(), String> {
    let s = &o.operations;
    let (old_removed, old_replaced, new_payload, peer) = if source == STATUS {
        (1, 0, 1, 41)
    } else {
        (32768, 65535, 32769, 73)
    };
    if s.len() != 15
        || o.mode != HeapMapMode::Map
        || s[7].result != [1, old_removed]
        || s[8].result != [1, old_replaced]
        || s[11].result != [1, new_payload]
        || s[12].result != [1, peer]
        || owner_bytes(&s[6], 1)? != owner_bytes(&s[12], 1)?
        || !s[14].owners_after.is_empty()
        || !s[14].after.is_empty()
    {
        return Err("own typed exact old/new payload or unchanged peer differs".into());
    }
    Ok(())
}
fn literal_return(source: &str, r: &[ReserveResponse]) -> u64 {
    if source == STATUS {
        u64::from(r[0] == Available)
    } else if r[1] == Available {
        73
    } else {
        0
    }
}
pub(crate) fn check_own_fixed_typed_map(
    original: &VerifiedTypedHeapMap,
    image: &[u8],
    plan: &HeapMapPlan,
    mut retained: impl FnMut() -> Result<(), String>,
) -> Result<(usize, u8), String> {
    let graph = original.graph();
    let source = graph.source();
    if !matches!(source, STATUS | PAYLOAD)
        || graph.tier() != graph::HeapMapTier::Slots8
        || original.histories().len() != 15
        || original.references().len() != 15
    {
        return Err("own typed source outside exact fixed catalog".into());
    }
    let prepared = verify_typed(source).map_err(|why| format!("own typed proof: {why:?}"))?;
    if prepared.graph() != graph
        || prepared.histories() != original.histories()
        || prepared.references() != original.references()
    {
        return Err("own typed original proof/reference differs".into());
    }
    compare_plan(graph, plan)?;
    let mut wrong = plan.clone();
    wrong.sites.swap(0, 1);
    if compare_plan(graph, &wrong).is_ok() {
        return Err("own typed altered descriptor accepted".into());
    }
    retained()?;
    for wrong in [
        HeapMapTier::Slots16,
        HeapMapTier::Slots64,
        HeapMapTier::Slots256,
        HeapMapTier::Slots4096,
    ] {
        if !matches!(model_closed_heap_map_elf_tier_checked(image,FUEL,plan,&[],wrong),Err(e) if e.contains("tier marker"))
        {
            return Err("own typed runtime tier mismatch accepted".into());
        }
    }
    let mut complete = 0;
    let mut missing = 0;
    let mut normal = None;
    for len in 0..=3 {
        for mask in 0..(1usize << len) {
            // Locate exactly one original proof and independent typed row for
            // each full and short allocation history, rather than trusting
            // proof iteration order or the own caller metadata.
            let responses = (0..len)
                .map(|i| {
                    if mask & (1 << i) == 0 {
                        Available
                    } else {
                        Denied
                    }
                })
                .collect::<Vec<_>>();
            let mut candidates = original
                .histories()
                .iter()
                .zip(original.references())
                .filter(|(h, _)| h.responses == responses);
            let (h, reference) = candidates.next().ok_or("own typed history absent")?;
            if candidates.next().is_some() {
                return Err("own typed history duplicate".into());
            }
            retained()?;
            let schedule = responses
                .iter()
                .map(|r| match r {
                    Available => A::Available,
                    Denied => A::Denied,
                })
                .collect::<Vec<_>>();
            let actual = model_closed_heap_map_elf_tier_checked(
                image,
                FUEL,
                plan,
                &schedule,
                HeapMapTier::Slots8,
            )?;
            compare_decoded(graph, plan, h, reference, &actual)?;
            let reject = |run: &HeapMapModelRun| -> Result<(), String> {
                if compare_decoded(graph, plan, h, reference, run).is_ok() {
                    Err("own typed altered machine history accepted".into())
                } else {
                    Ok(())
                }
            };
            match actual {
                HeapMapModelRun::Complete(o) => {
                    complete += 1;
                    if len != 3
                        || o.elf.exit_arg != literal_return(source, &responses)
                        || o.elf.instructions > FUEL
                    {
                        return Err("own typed literal complete result differs".into());
                    }
                    if mask == 0 {
                        literal_normal(source, &o)?;
                        if normal.replace(o.elf.exit).is_some() {
                            return Err("duplicate own typed normal".into());
                        }
                        let mut wrong = o.clone();
                        // Actual removed row retains the old key and value in
                        // a vacant cell. Corrupt the neutral-looking stale
                        // typed value without changing the table tag.
                        let key = if source == STATUS { 65535u64 } else { 255u64 };
                        let row = wrong.operations[7]
                            .after
                            .iter_mut()
                            .flat_map(|m| m.bytes.as_chunks_mut::<24>().0)
                            .find(|r| r[..8] == 0u64.to_le_bytes() && r[8..16] == key.to_le_bytes())
                            .ok_or("own typed literal stale row absent")?;
                        let invalid = if source == STATUS { 2u64 } else { u64::MAX };
                        row[16..24].copy_from_slice(&invalid.to_le_bytes());
                        reject(&HeapMapModelRun::Complete(wrong))?;
                        let mut wrong = o.clone();
                        wrong.operations[8].result[1] ^= 1;
                        reject(&HeapMapModelRun::Complete(wrong))?;
                    }
                    let mut wrong = o;
                    wrong.elf.exit_arg ^= 256;
                    reject(&HeapMapModelRun::Complete(wrong))?;
                }
                HeapMapModelRun::MissingResponse(mut o) => {
                    missing += 1;
                    if len >= 3 || o.site != [2, 3, 9][len] || o.allocations_consumed != len {
                        return Err("own typed literal missing boundary differs".into());
                    }
                    o.requested_bytes += graph::SLOT_BYTES;
                    reject(&HeapMapModelRun::MissingResponse(o))?;
                }
            }
            retained()?;
        }
    }
    if (complete, missing) != (8, 7)
        || model_closed_heap_map_elf_tier_checked(
            image,
            FUEL,
            plan,
            &[A::Available; 4],
            HeapMapTier::Slots8,
        )
        .is_ok()
    {
        return Err("own typed fixed history extent differs".into());
    }
    retained()?;
    Ok((complete + missing, normal.ok_or("own typed normal absent")?))
}
