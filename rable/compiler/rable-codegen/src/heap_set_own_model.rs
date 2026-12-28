//! Test-only own O0 Set same-original comparison. Reuses exact source/typed
//! projection and unchanged x86 Set observer, no Map reclassification.
use super::*;
use rable_semantics::HeapSetPlan;

pub(crate) fn check_own_fixed_set(
    original: &VerifiedHeapSet,
    image: &[u8],
    plan: &HeapSetPlan,
    mut retained: impl FnMut() -> Result<(), String>,
) -> Result<(usize, u8), String> {
    let kind = if original.graph().source() == COLLISION {
        SetFixture::Collision
    } else if original.graph().source() == REFILL {
        SetFixture::Refill
    } else {
        return Err("own Set source outside fixed catalog".into());
    };
    let prepared = prepare_fixed(kind)?;
    if prepared.graph() != original.graph()
        || prepared.histories() != original.histories()
        || prepared.references() != original.references()
    {
        return Err("own Set original proof/reference differs".into());
    }
    let graph = original.graph();
    compare_set_catalog(graph, plan).map_err(|e| format!("own Set original catalog: {e:?}"))?;
    retained()?;
    for tier in [
        ModelTier::Slots8,
        ModelTier::Slots16,
        ModelTier::Slots64,
        ModelTier::Slots256,
        ModelTier::Slots4096,
    ] {
        if model_closed_heap_map_elf_tier_checked(image, FUEL, &plan.plan, &[], tier).is_ok() {
            return Err("own Set image acquired Map authority".into());
        }
    }
    let schedules = (0..=3).flat_map(|len| {
        (0..(1usize << len)).map(move |mask| {
            (0..len)
                .map(|bit| {
                    if mask & (1 << bit) == 0 {
                        Available
                    } else {
                        Denied
                    }
                })
                .collect::<Vec<_>>()
        })
    });
    let (mut full, mut short, mut normal) = (0, 0, 0);
    for ((history, expected), schedule) in original
        .histories()
        .iter()
        .zip(original.references())
        .zip(schedules)
    {
        if history.responses != schedule {
            return Err("own Set source response horizon differs".into());
        }
        let choices = schedule
            .iter()
            .map(|r| match r {
                Available => A::Available,
                Denied => A::Denied,
            })
            .collect::<Vec<_>>();
        retained()?;
        let actual = model_closed_heap_set_elf_checked(image, FUEL, plan, &choices)?;
        retained()?;
        let check = |run: &HeapMapModelRun| {
            compare_set_machine(graph, &schedule, expected, proof_return(history), plan, run)
                .map_err(|e| format!("own Set exact machine/reference: {e:?}"))
        };
        check(&actual)?;
        match &actual {
            HeapMapModelRun::Complete(m) => {
                let expected_exit = graph
                    .return_kind()
                    .encode(kind.expected_return(&schedule))
                    .map_err(|e| format!("own Set literal return: {e:?}"))?;
                if schedule.len() != 3
                    || m.mode != HeapMapMode::Set
                    || m.tier != ModelTier::Slots8
                    || m.elf.exit_arg != expected_exit
                    || u64::from(m.elf.exit) != expected_exit
                    || m.allocations_consumed != 3
                    || m.unused_allocations != 0
                {
                    return Err("own Set complete exact typed return differs".into());
                }
                full += 1;
                let mut wrong = m.clone();
                wrong.elf.exit_arg ^= 256;
                if check(&HeapMapModelRun::Complete(wrong)).is_ok() {
                    return Err("own Set altered full exit accepted".into());
                }
                let mut wrong = m.clone();
                wrong.mode = HeapMapMode::Map;
                if check(&HeapMapModelRun::Complete(wrong)).is_ok() {
                    return Err("own Set altered mode accepted".into());
                }
                if schedule == [Available; 3] {
                    let duplicate = m.operations.get(6).ok_or("own Set duplicate site absent")?;
                    if m.elf.exit != kind.normal()
                        || duplicate.events.is_empty()
                        || duplicate.result[0] != 1
                        || duplicate.before != duplicate.after
                        || duplicate.table_before != duplicate.table_after
                        || duplicate.owners_before != duplicate.owners_after
                        || !duplicate
                            .events
                            .iter()
                            .all(|e| matches!(e, HeapMapEvent::Access { write: false, .. }))
                    {
                        return Err(
                            "own Set duplicate performed storage write or returned wrong status"
                                .into(),
                        );
                    }
                    let mut wrong = m.clone();
                    let Some(HeapMapEvent::Access { write, .. }) =
                        wrong.operations[6].events.first_mut()
                    else {
                        return Err("own Set duplicate actual byte access absent".into());
                    };
                    *write = true;
                    if check(&HeapMapModelRun::Complete(wrong)).is_ok() {
                        return Err(
                            "own Set duplicate write with unchanged final result accepted".into(),
                        );
                    }
                    let mut wrong = m.clone();
                    let mut changed = false;
                    for state in &mut wrong.operations[6].after {
                        if let Some(first) = state.bytes.first_mut() {
                            *first ^= 1;
                            changed = true;
                            break;
                        }
                    }
                    if !changed || check(&HeapMapModelRun::Complete(wrong)).is_ok() {
                        return Err("own Set corrupted retained old slot accepted".into());
                    }
                    normal += 1;
                }
            }
            HeapMapModelRun::MissingResponse(m) => {
                if schedule.len() >= 3
                    || m.mode != HeapMapMode::Set
                    || m.tier != ModelTier::Slots8
                    || m.site as usize != kind.missing_sites()[schedule.len()]
                    || m.allocations_consumed != schedule.len()
                {
                    return Err("own Set incomplete exact source site differs".into());
                }
                short += 1;
                let mut wrong = m.clone();
                wrong.requested_bytes ^= 1;
                if check(&HeapMapModelRun::MissingResponse(wrong)).is_ok() {
                    return Err("own Set altered missing request extent accepted".into());
                }
            }
        }
        retained()?;
    }
    if (full, short, normal) != (8, 7, 1)
        || model_closed_heap_set_elf_checked(image, FUEL, plan, &[A::Available; 4]).is_ok()
    {
        return Err("own Set exact full/short coverage differs".into());
    }
    let mut wrong = plan.clone();
    wrong.owner_keys[0] = if wrong.owner_keys[0] == HeapSetKeyKind::U64 {
        HeapSetKeyKind::U8
    } else {
        HeapSetKeyKind::U64
    };
    if compare_set_catalog(graph, &wrong).is_ok() {
        return Err("own Set wrong nominal key type accepted".into());
    }
    retained()?;
    Ok((full + short, kind.normal()))
}
