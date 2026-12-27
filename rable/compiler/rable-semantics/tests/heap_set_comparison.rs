//! Synthetic captured Set records test the exact comparison boundary. These
//! literal records are not authenticated machine evidence and never launch
//! an ELF. The actual decoder gate must supply real observations separately.
use rable_mir::heap_map_graph::{SetGraph, lower_set_source};
use rable_semantics::{
    heap_map_comparison::{Mismatch, compare_machine},
    heap_map_reference as map,
    heap_set_comparison::{compare_set_catalog, compare_set_machine},
    heap_set_footprint::{self as set, Operation as O, Scalar as S},
    resource_reference::ReserveResponse as R,
};
use rable_x86_model::{
    ElfObservation, HeapMapEvent as E, HeapMapMapping, HeapMapMarker, HeapMapMissingResponse,
    HeapMapMode, HeapMapModelRun as Run, HeapMapObservation, HeapMapOperation as M,
    HeapMapOperationObservation as Obs, HeapMapPlan, HeapMapSite, HeapMapTableState,
    HeapMapTier as T, HeapSetKeyKind, HeapSetPlan,
};

const SOURCE: &str = r#"
#[verified] fn main()->bool effects [Alloc] ensures {result==true || result==false} {
    let mut s:HashSet<i16> = set_empty();
    let grow:SetReserveResult = set_try_reserve(&mut s,2);
    let first:SetInsertResult = set_insert(&mut s,cast::<i16>(-32768));
    let again:SetInsertResult = set_insert(&mut s,cast::<i16>(-32768));
    let present:SetContains = set_contains(&s,cast::<i16>(-32768));
    let mut moved:HashSet<i16> = s;
    let removed:SetRemove = set_remove(&mut moved,cast::<i16>(-32768));
    set_drop(moved);
    return removed.removed;
}
"#;
const OPS: [O; 8] = [
    O::Empty { owner: 0 },
    O::Reserve {
        owner: 0,
        target: 2,
    },
    O::Insert {
        owner: 0,
        key: S::I16(i16::MIN),
    },
    O::Insert {
        owner: 0,
        key: S::I16(i16::MIN),
    },
    O::Contains {
        owner: 0,
        key: S::I16(i16::MIN),
    },
    O::Move { source: 0, dest: 1 },
    O::Remove {
        owner: 1,
        key: S::I16(i16::MIN),
    },
    O::Drop { owner: 1 },
];
const BASE: u64 = 0x1000;
const TOKEN: u64 = 1;
const KEY: u64 = 32768;
fn plan() -> HeapSetPlan {
    let sites = [
        (M::Create, 0, None, None),
        (M::Reserve, 0, None, Some(2)),
        (M::SetInsert, 0, None, Some(4)),
        (M::SetInsert, 0, None, Some(6)),
        (M::Get, 0, None, Some(8)),
        (M::Move, 0, Some(1), None),
        (M::Remove, 1, None, Some(10)),
        (M::Drop, 1, None, None),
    ]
    .into_iter()
    .enumerate()
    .map(|(i, (operation, owner, dest, status))| HeapMapSite {
        offset: 16 + i as u32 * 32,
        operation,
        owner,
        dest,
        status,
        value: None,
        marker: HeapMapMarker {
            start: 24 + i as u32 * 32,
            end: 28 + i as u32 * 32,
            value: i as u16 + 1,
        },
    })
    .collect();
    HeapSetPlan {
        plan: HeapMapPlan {
            frame_size: 112,
            slot_offset: 0,
            slot_words: 13,
            owner_slots: vec![0, 1],
            marker_slot: 12,
            sites,
        },
        owner_keys: vec![HeapSetKeyKind::I16; 2],
    }
}
fn map(tag: u64, key: u64) -> HeapMapMapping {
    let mut bytes = vec![0; 48];
    bytes[..8].copy_from_slice(&tag.to_le_bytes());
    bytes[8..16].copy_from_slice(&key.to_le_bytes());
    HeapMapMapping { base: BASE, bytes }
}
fn table(cap: u64) -> HeapMapTableState {
    HeapMapTableState {
        token: TOKEN,
        base: if cap == 0 { 0 } else { BASE },
        capacity_bytes: cap,
        initialized_bytes: cap,
    }
}
fn words(lanes: &[(u64, u64, bool)]) -> Vec<E> {
    lanes
        .iter()
        .flat_map(|&(offset, value, write)| {
            value
                .to_le_bytes()
                .into_iter()
                .enumerate()
                .map(move |(i, byte)| E::Access {
                    address: BASE + offset + i as u64,
                    byte,
                    write,
                })
        })
        .collect()
}
fn lookup() -> Vec<E> {
    words(&[
        (0, 1, false),
        (8, KEY, false),
        (24, 0, false),
        (16, 0, false),
    ])
}
fn step(
    site: u32,
    kind: M,
    args: [u64; 4],
    result: [u64; 2],
    states: (
        Option<u16>,
        Option<u16>,
        Option<HeapMapMapping>,
        Option<HeapMapMapping>,
    ),
    events: Vec<E>,
    descriptor_writes: Vec<u16>,
) -> Obs {
    let (before_owner, after_owner, before, after) = states;
    Obs {
        site,
        offset: 16 + site * 32,
        kind,
        args,
        result,
        owners_before: before_owner.map(|o| (o, TOKEN)).into_iter().collect(),
        owners_after: after_owner.map(|o| (o, TOKEN)).into_iter().collect(),
        table_before: before_owner
            .map(|_| table(if before.is_some() { 48 } else { 0 }))
            .into_iter()
            .collect(),
        table_after: after_owner
            .map(|_| table(if after.is_some() { 48 } else { 0 }))
            .into_iter()
            .collect(),
        before: before.into_iter().collect(),
        after: after.into_iter().collect(),
        events,
        descriptor_writes,
    }
}
fn create() -> Obs {
    step(
        0,
        M::Create,
        [0; 4],
        [TOKEN, 0],
        (None, Some(0), None, None),
        vec![],
        (0..32).chain(512..520).collect(),
    )
}
fn complete() -> HeapMapObservation {
    let fresh = map(0, 0);
    let present = map(1, KEY);
    let stale = map(0, KEY);
    let mut reserve = vec![E::Allocate {
        bytes: 48,
        base: Some(BASE),
    }];
    reserve.extend(words(&[
        (0, 0, true),
        (8, 0, true),
        (16, 0, true),
        (24, 0, true),
        (32, 0, true),
        (40, 0, true),
    ]));
    let mut remove = lookup();
    remove.extend(words(&[(0, 0, true)]));
    HeapMapObservation {
        mode: HeapMapMode::Set,
        tier: T::Slots8,
        elf: ElfObservation {
            exit: 1,
            exit_arg: 1,
            instructions: 100,
        },
        allocations_consumed: 1,
        unused_allocations: 0,
        operations: vec![
            create(),
            step(
                1,
                M::Reserve,
                [TOKEN, 2, 0, 0],
                [1, 0],
                (Some(0), Some(0), None, Some(fresh.clone())),
                reserve,
                (8..32).collect(),
            ),
            step(
                2,
                M::SetInsert,
                [TOKEN, KEY, 0, 0],
                [0, 0],
                (Some(0), Some(0), Some(fresh), Some(present.clone())),
                words(&[
                    (0, 0, false),
                    (24, 0, false),
                    (0, 0, false),
                    (8, KEY, true),
                    (16, 0, true),
                    (0, 1, true),
                ]),
                vec![],
            ),
            step(
                3,
                M::SetInsert,
                [TOKEN, KEY, 0, 0],
                [1, 0],
                (
                    Some(0),
                    Some(0),
                    Some(present.clone()),
                    Some(present.clone()),
                ),
                lookup(),
                vec![],
            ),
            step(
                4,
                M::Get,
                [TOKEN, KEY, 0, 0],
                [1, 0],
                (
                    Some(0),
                    Some(0),
                    Some(present.clone()),
                    Some(present.clone()),
                ),
                lookup(),
                vec![],
            ),
            step(
                5,
                M::Move,
                [TOKEN, 0, 0, 0],
                [TOKEN, 0],
                (
                    Some(0),
                    Some(1),
                    Some(present.clone()),
                    Some(present.clone()),
                ),
                vec![],
                vec![],
            ),
            step(
                6,
                M::Remove,
                [TOKEN, KEY, 0, 0],
                [1, 0],
                (Some(1), Some(1), Some(present), Some(stale.clone())),
                remove,
                vec![],
            ),
            step(
                7,
                M::Drop,
                [TOKEN, 0, 0, 0],
                [0, 0],
                (Some(1), None, Some(stale), None),
                vec![E::Release {
                    base: BASE,
                    bytes: 48,
                }],
                (0..32).collect(),
            ),
        ],
    }
}
fn expected(graph: &SetGraph, responses: &[R]) -> set::Evaluation {
    set::evaluate(graph.owner_types(), &OPS, responses).unwrap()
}

#[test]
fn exact_set_records_bind_literal_duplicate_and_stale_neutral_bytes() {
    let graph = lower_set_source(SOURCE).unwrap();
    let plan = plan();
    let expected = expected(&graph, &[R::Available]);
    assert_eq!(compare_set_catalog(&graph, &plan), Ok(()));
    let run = Run::Complete(complete());
    assert_eq!(
        compare_set_machine(
            &graph,
            &[R::Available],
            &expected,
            Some(S::Bool(true)),
            &plan,
            &run
        ),
        Ok(())
    );
    let check = |actual: HeapMapObservation| {
        compare_set_machine(
            &graph,
            &[R::Available],
            &expected,
            Some(S::Bool(true)),
            &plan,
            &Run::Complete(actual),
        )
        .unwrap_err()
        .mismatch
    };
    let mut bad = complete();
    bad.mode = HeapMapMode::Map;
    assert_eq!(check(bad), Mismatch::Mode);
    let mut bad = complete();
    bad.tier = T::Slots16;
    assert_eq!(check(bad), Mismatch::Tier);
    let mut bad = complete();
    bad.operations[2].kind = M::Put;
    assert_eq!(check(bad), Mismatch::Kind);
    let mut bad = complete();
    bad.operations[3].offset ^= 1;
    assert_eq!(check(bad), Mismatch::Site);
    let mut bad = complete();
    bad.operations[3].events.push(E::Access {
        address: BASE + 16,
        byte: 0,
        write: true,
    });
    assert_eq!(check(bad), Mismatch::Event);
    let mut bad = complete();
    bad.operations[3].descriptor_writes.push(8);
    assert_eq!(check(bad), Mismatch::Descriptor);
    let mut bad = complete();
    bad.operations[0].descriptor_writes.pop();
    assert_eq!(check(bad), Mismatch::Descriptor);
    let mut bad = complete();
    bad.operations[3].after[0].bytes[16] = 1;
    assert_eq!(check(bad), Mismatch::MappingBytes);
    let mut bad = complete();
    bad.operations[6].after[0].bytes[16] = 1;
    assert_eq!(check(bad), Mismatch::MappingBytes);
    let mut bad = complete();
    bad.operations[6].after[0].bytes[10] = 0xff;
    assert_eq!(check(bad), Mismatch::MappingBytes);
    let mut bad = complete();
    bad.operations[4].result[1] = 1;
    assert_eq!(check(bad), Mismatch::Result);
    let mut bad = complete();
    bad.operations[4].result[0] = 2;
    assert_eq!(check(bad), Mismatch::Result);
    let mut bad = complete();
    bad.operations[5].owners_after[0].1 = 2;
    assert_eq!(check(bad), Mismatch::OwnerBinding);
    let mut bad = complete();
    bad.operations[7].events[0] = E::Release {
        base: BASE,
        bytes: 4096,
    };
    assert_eq!(check(bad), Mismatch::Event);
    let mut bad = complete();
    bad.elf.exit_arg ^= 256;
    assert_eq!(check(bad), Mismatch::Result);
    assert_eq!(
        compare_set_machine(
            &graph,
            &[R::Available],
            &expected,
            Some(S::U64(1)),
            &plan,
            &run
        )
        .unwrap_err()
        .mismatch,
        Mismatch::Result
    );
    let mut bad_expected = expected.clone();
    bad_expected.steps[3].after.owners[0].revision += 1;
    assert_eq!(
        compare_set_machine(
            &graph,
            &[R::Available],
            &bad_expected,
            Some(S::Bool(true)),
            &plan,
            &run
        )
        .unwrap_err()
        .mismatch,
        Mismatch::Source
    );
}

#[test]
fn status_only_catalog_and_exact_missing_boundary_are_not_fabricated() {
    let graph = lower_set_source(SOURCE).unwrap();
    let plan = plan();
    let short = expected(&graph, &[]);
    let missing = HeapMapMissingResponse {
        mode: HeapMapMode::Set,
        tier: T::Slots8,
        site: 1,
        offset: 48,
        args: [TOKEN, 2, 0, 0],
        operations: vec![create()],
        allocations_consumed: 0,
        requested_bytes: 48,
        owners: vec![(0, TOKEN)],
        tables: vec![table(0)],
        mappings: vec![],
    };
    assert_eq!(
        compare_set_machine(
            &graph,
            &[],
            &short,
            None,
            &plan,
            &Run::MissingResponse(missing.clone())
        ),
        Ok(())
    );
    let check = |actual: HeapMapMissingResponse| {
        compare_set_machine(
            &graph,
            &[],
            &short,
            None,
            &plan,
            &Run::MissingResponse(actual),
        )
        .unwrap_err()
        .mismatch
    };
    let mut bad = missing.clone();
    bad.requested_bytes = 96;
    assert_eq!(check(bad), Mismatch::Arguments);
    let mut bad = missing.clone();
    bad.site = 2;
    assert_eq!(check(bad), Mismatch::Completion);
    let mut bad = missing.clone();
    bad.offset = 49;
    assert_eq!(check(bad), Mismatch::Site);
    let mut bad = missing.clone();
    bad.allocations_consumed = 1;
    assert_eq!(check(bad), Mismatch::AllocationConsumption);
    let mut bad = missing.clone();
    bad.tables[0].base = BASE;
    assert_eq!(check(bad), Mismatch::TableBinding);
    let mut wrong = plan.clone();
    wrong.owner_keys[1] = HeapSetKeyKind::U8;
    assert_eq!(
        compare_set_catalog(&graph, &wrong).unwrap_err().mismatch,
        Mismatch::Catalog
    );
    let mut wrong = plan.clone();
    wrong.plan.sites[3].status = Some(7);
    assert_eq!(
        compare_set_catalog(&graph, &wrong).unwrap_err().mismatch,
        Mismatch::Catalog
    );
    let mut wrong = plan.clone();
    wrong.plan.sites[4].value = Some(9);
    assert_eq!(
        compare_set_catalog(&graph, &wrong).unwrap_err().mismatch,
        Mismatch::Catalog
    );
    let mut wrong = plan.clone();
    wrong.plan.sites[3].operation = M::Put;
    assert_eq!(
        compare_set_catalog(&graph, &wrong).unwrap_err().mismatch,
        Mismatch::Catalog
    );
    assert_eq!(
        compare_set_machine(
            &graph,
            &[],
            &short,
            Some(S::Bool(false)),
            &plan,
            &Run::MissingResponse(missing)
        )
        .unwrap_err()
        .mismatch,
        Mismatch::Completion
    );
}

#[test]
fn legacy_raw_map_comparator_still_rejects_set_mode_and_set_insert_kind() {
    let raw = map::evaluate(
        &[
            map::Operation::Empty { owner: 0 },
            map::Operation::Drop { owner: 0 },
        ],
        &[],
    )
    .unwrap();
    let mut actual = complete();
    assert_eq!(
        compare_machine(&raw, &Run::Complete(actual.clone()))
            .unwrap_err()
            .mismatch,
        Mismatch::Tier
    );
    actual.mode = HeapMapMode::Map;
    assert_eq!(
        compare_machine(&raw, &Run::Complete(actual))
            .unwrap_err()
            .mismatch,
        Mismatch::Kind
    );
}
