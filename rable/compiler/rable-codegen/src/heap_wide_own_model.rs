//! Test-only independent original fixed tiered Map gate for own O0 bytes.
//! No publication token, linker or process. Existing source/reference and
//! machine comparator remain authoritative, including sparse peak budgets.
use super::*;
use rable_semantics::{
    HeapMapMode, HeapMapModelRun as Run, HeapMapPlan, model_closed_heap_map_elf_tier_checked,
};

#[derive(Clone, Copy)]
enum Fixed {
    Narrow(Fixture),
    Wide(WideFixture),
    Sparse(WideFixture),
}
impl Fixed {
    fn fixture(self) -> Fixture {
        match self {
            Self::Narrow(f) => f,
            Self::Wide(w) | Self::Sparse(w) => w.fixture,
        }
    }
    fn tier(self) -> graph::HeapMapTier {
        match self {
            Self::Narrow(_) => Slots8,
            Self::Wide(w) | Self::Sparse(w) => w.tier,
        }
    }
}
fn fixed() -> impl Iterator<Item = Fixed> {
    FIXTURES
        .into_iter()
        .map(Fixed::Narrow)
        .chain(
            WIDE_FIXTURES
                .into_iter()
                .chain(SLOTS256_FIXTURES)
                .chain([DENSE256])
                .map(Fixed::Wide),
        )
        .chain(SPARSE4096_FIXTURES.into_iter().map(Fixed::Sparse))
}
/// Exact source catalog and literal normal exit codes, not a caller-supplied
/// graph or runtime policy. Full/short counts retain original schedule depth.
pub(crate) fn own_wide_map_catalog()
-> Vec<(&'static str, &'static str, graph::HeapMapTier, usize, u8)> {
    fixed()
        .map(|w| {
            let f = w.fixture();
            (
                f.name,
                f.source,
                w.tier(),
                (1usize << (f.k + 1)) - 1,
                *f.complete_returns.last().unwrap() as u8,
            )
        })
        .collect()
}
fn audit_catalog(graph: &Graph, image: &[u8], plan: &HeapMapPlan) -> Result<(), String> {
    compare_catalog(graph, plan)?;
    let mut wrong = plan.clone();
    wrong.sites.swap(0, 1);
    if compare_catalog(graph, &wrong).is_ok() {
        return Err("own wide changed catalog accepted".into());
    }
    for other in [
        Slots8,
        Slots16,
        Slots64,
        Slots256,
        graph::HeapMapTier::Slots4096,
    ] {
        if other == graph.tier() {
            continue;
        }
        let wrong_tier = decoded_tier(other);
        let mismatch = model_closed_heap_map_elf_tier_checked(image, FUEL, plan, &[], wrong_tier);
        // The sparse tier's stricter 16-site envelope is checked before
        // image metadata. For an in-envelope catalog the actual tier marker
        // must be the reason, not an arbitrary decoding failure.
        let expected = if plan.sites.len() > wrong_tier.max_sites() {
            "heap map decoded work bound exceeded"
        } else {
            "tier marker"
        };
        if !matches!(&mismatch,Err(e) if e.contains(expected)) {
            return Err(format!(
                "own wide wrong tier {other:?} not rejected at expected {expected}: {mismatch:?}"
            ));
        }
    }
    Ok(())
}
fn audit_row(
    graph: &Graph,
    image: &[u8],
    plan: &HeapMapPlan,
    f: Fixture,
    row: GateHistory,
    sparse_peak: Option<u64>,
    normal: &mut Option<u8>,
) -> Result<(), String> {
    let actual = observe(graph, image, plan, &row.responses)?;
    compare_machine_history(graph, plan, &row, &actual)?;
    let (ops, actual_tier) = match &actual {
        Run::Complete(o) => (&o.operations, o.tier),
        Run::MissingResponse(o) => (&o.operations, o.tier),
    };
    let tier = decoded_tier(graph.tier());
    if actual_tier != tier
        || tier
            .max_total_events()
            .is_some_and(|max| ops.iter().map(|o| o.events.len()).sum::<usize>() > max)
    {
        return Err("own wide exact observed tier/event bound differs".into());
    }
    for op in ops {
        if op.events.len() > tier.max_operation_events()
            || [&op.before, &op.after].into_iter().any(|maps| {
                maps.len() > tier.max_live_maps()
                    || maps
                        .iter()
                        .any(|m| m.bytes.len() as u64 > tier.max_mapping_bytes())
            })
        {
            return Err("own wide actual table/event extent differs".into());
        }
    }
    let peak = if let Some(expected) = sparse_peak {
        let (peak, _) = sparse4096_machine_extent(ops)?;
        if peak != expected {
            return Err("own sparse actual transient peak differs".into());
        }
        Some(peak)
    } else {
        None
    };
    if row.responses.len() == f.k && row.responses.iter().all(|&r| r == Available) {
        let Run::Complete(o) = &actual else {
            return Err("own wide normal history incomplete".into());
        };
        let expected = *f
            .complete_returns
            .last()
            .ok_or("own wide literal exit absent")?;
        if o.mode != HeapMapMode::Map
            || o.elf.exit_arg != expected
            || u64::from(o.elf.exit) != expected
            || o.elf.instructions > FUEL
            || normal.replace(o.elf.exit).is_some()
        {
            return Err("own wide literal normal result differs".into());
        }
        if let Some((site, events)) = match f.name {
            "wide_collision256" => Some((13, 7506)),
            "wide_peer256" => Some((12, 6762)),
            "wide_dense256" => Some((62, 24210)),
            "wide_rehash4096" => Some((14, 115794)),
            "wide_ordinary4096" => Some((14, 32992)),
            _ => None,
        } && ops.get(site).is_none_or(|op| op.events.len() != events)
        {
            return Err("own wide literal actual byte-event count differs".into());
        }
        if f.name == "wide_peer4096" && peak != Some(196608) {
            return Err("own sparse peer peak differs".into());
        }
    }
    // Consumes the actual row, so sparse cases do not clone large snapshots.
    check_altered_machine_history(graph, plan, &row, actual)
}
pub(crate) fn check_own_fixed_wide_map(
    original: &VerifiedHeapMap,
    image: &[u8],
    plan: &HeapMapPlan,
    mut retained: impl FnMut() -> Result<(), String>,
) -> Result<(usize, u8), String> {
    let graph = original.graph();
    let chosen = fixed()
        .find(|w| w.fixture().source == graph.source() && w.tier() == graph.tier())
        .ok_or("own Map outside original fixed tier catalog")?;
    let f = chosen.fixture();
    if original.histories().len() != (1usize << (f.k + 1)) - 1
        || graph.positive_reserve_sites() != f.k
    {
        return Err("own wide original proof/schedule extent differs".into());
    }
    // The existing independent pure gates reverify exact source and literal
    // returns for narrow/ordinary tiers. Sparse rows are independently built
    // one at a time under the original reference and peak oracle.
    let prepared = match chosen {
        Fixed::Narrow(f) => Some(prepare_pure(f)?),
        Fixed::Wide(w) => Some(prepare_wide(w)?),
        Fixed::Sparse(_) => None,
    };
    if prepared.as_ref().is_some_and(|p| {
        p.verified.graph() != graph || p.verified.histories() != original.histories()
    }) {
        return Err("own wide exact original proof differs from pure gate".into());
    }
    if let Fixed::Sparse(w) = chosen
        && graph.sites().len() != w.operations
    {
        return Err("own sparse original operation count differs".into());
    }
    retained()?;
    audit_catalog(graph, image, plan)?;
    let ops = graph
        .sites()
        .iter()
        .map(|s| reference_operation(s.operation))
        .collect::<Vec<_>>();
    let mut total = 0;
    let mut normal = None;
    for (mask, responses) in schedules(f.k) {
        let mut proved = original
            .histories()
            .iter()
            .filter(|h| h.responses == responses);
        let h = proved.next().ok_or("own wide source history absent")?;
        if proved.next().is_some() {
            return Err("own wide source history duplicate".into());
        }
        let expected = reference::evaluate_tier(decoded_tier(graph.tier()), &ops, &responses)
            .map_err(|why| format!("own wide reference: {why:?}"))?;
        let returned = compare_pure(graph, h, &expected)?;
        let row = GateHistory {
            responses,
            expected,
            returned,
        };
        let peak = if let Fixed::Sparse(w) = chosen {
            let (literal, missing, peak) = sparse4096_literal(w, mask, &row.responses);
            if row.returned != literal
                || row.expected.completion
                    != missing.map_or(reference::Completion::Finished, |site| {
                        reference::Completion::MissingResponse { site }
                    })
                || row.expected.allocations_consumed != row.responses.len()
                || row.expected.unused_allocations != 0
            {
                return Err("own sparse independent literal row differs".into());
            }
            Some(peak)
        } else {
            let p = prepared
                .as_ref()
                .ok_or("own wide pure gate absent")?
                .histories
                .get(total)
                .ok_or("own wide pure history absent")?;
            if p.responses != row.responses
                || p.returned != row.returned
                || p.expected != row.expected
            {
                return Err("own wide original independent pure row differs".into());
            }
            None
        };
        retained()?;
        audit_row(graph, image, plan, f, row, peak, &mut normal)
            .map_err(|why| format!("{} schedule {total}: {why}", f.name))?;
        retained()?;
        total += 1;
    }
    if total != original.histories().len()
        || observe(graph, image, plan, &vec![Available; f.k + 1]).is_ok()
    {
        return Err("own wide history extent differs".into());
    }
    retained()?;
    Ok((total, normal.ok_or("own wide normal history absent")?))
}
