//! Source-only own-O0 caller plan for the original Slots8 heap Map and
//! distinct Set profiles. Keep the existing fixed storage runtime and
//! independent source/reference/actual x86 observer; no invented graph,
//! runtime emission, pointer arithmetic, linking or executable admission.
use super::asm::{FrameLayout, StackSlot};
use rable_logic::heap_map_proof::{
    self as proof, SetCompletion, SetProofOutcome, SetProofResult, VerifiedHeapMap, VerifiedHeapSet,
};
use rable_mir::{
    heap_map_graph::{
        self as graph, Field, Graph, HeapMapTier, Operation as O, ResultKind, ReturnValue,
        SetGraph, SetOperation as S, SetResultKind, SetReturnValue,
    },
    typed_map_scalar::{CollectionType, Scalar, ScalarKind},
};
use rable_semantics::{
    HeapMapOperation, dynamic_map_reference::Snapshot, heap_map_reference as map,
    heap_set_footprint as set, resource_reference::ReserveResponse as Response,
};
use std::collections::BTreeSet;

type R<T> = Result<T, String>;
fn err(why: &str) -> String {
    format!("private heap associative O0 source plan: {why}")
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Mode {
    MapU64,
    Set,
}
#[derive(Clone, Copy, Debug)]
pub(super) enum SourceProof<'p> {
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "normal Map selects the explicit tiered emitter; original narrow Map retained for independent legacy tests"
        )
    )]
    Map(&'p VerifiedHeapMap),
    Set(&'p VerifiedHeapSet),
}
impl SourceProof<'_> {
    fn mode(self) -> Mode {
        match self {
            Self::Map(_) => Mode::MapU64,
            Self::Set(_) => Mode::Set,
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Primitive {
    Create,
    Reserve,
    Put,
    SetInsert,
    Get,
    Remove,
    Drop,
}
impl Primitive {
    /// This symbol and full-word ABI belong to the unchanged compiler-owned
    /// runtime catalog. No user-supplied import can select an operation.
    pub(super) fn signature(self) -> (&'static str, usize, usize) {
        match self {
            Self::Create => ("rable_map_create", 0, 1),
            Self::Reserve => ("rable_map_try_reserve", 2, 1),
            Self::Put => ("rable_map_put", 3, 2),
            Self::SetInsert => ("rable_set_insert", 2, 2),
            Self::Get => ("rable_map_get", 2, 2),
            Self::Remove => ("rable_map_remove", 2, 2),
            Self::Drop => ("rable_map_drop", 1, 1),
        }
    }
    pub(super) fn observer(self) -> HeapMapOperation {
        match self {
            Self::Create => HeapMapOperation::Create,
            Self::Reserve => HeapMapOperation::Reserve,
            Self::Put => HeapMapOperation::Put,
            Self::SetInsert => HeapMapOperation::SetInsert,
            Self::Get => HeapMapOperation::Get,
            Self::Remove => HeapMapOperation::Remove,
            Self::Drop => HeapMapOperation::Drop,
        }
    }
}
/// Source identity is retained without lowering a Set through Map Graph.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SourceSite<'p> {
    Map(&'p graph::Site),
    Set(&'p graph::SetSite),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Arg {
    /// Load the exact live positive opaque runtime handle, never an address.
    Owner(usize),
    SlotCount(u64),
    Key {
        kind: ScalarKind,
        word: u64,
    },
    ValueU64(u64),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ResultAction {
    /// RAX positive runtime handle, destination required vacant.
    CreatedOwner(usize),
    /// RAX=0 no-op, 1 grown, 2 denied; guard <=2, no RDX publication.
    ReserveStatus { status: usize },
    /// Both full words belong to map result. Put: 0 insert/1 replace/2
    /// full; Get/Remove: 0 absent/1 found. Exact old value is proof-owned.
    MapPair {
        status: usize,
        value: usize,
        max_status: u64,
    },
    /// RAX bounded status/presence; require RDX neutral zero, never expose.
    SetPair {
        status: usize,
        kind: ScalarKind,
        max_status: u64,
    },
    /// RAX=0 then physically clear the exact owning role.
    ReleasedOwner(usize),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Action {
    Runtime {
        primitive: Primitive,
        args: Vec<Arg>,
        result: ResultAction,
    },
    /// Capture original token, check vacant distinct destination, clear
    /// source (observer's actual move offset), store token into destination.
    Move { source: usize, dest: usize },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Packet<'p> {
    pub(super) ordinal: usize,
    pub(super) source: SourceSite<'p>,
    pub(super) owner: usize,
    pub(super) action: Action,
    /// Write exact ordinal+1 to the source marker AFTER all result/owner
    /// effects. A missing allocation response stops before this marker.
    pub(super) marker: u16,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ReturnWord {
    Literal { kind: ScalarKind, word: u64 },
    Role { kind: ScalarKind, slot: usize },
}
#[derive(Debug)]
pub(super) struct MapHistoryReference {
    pub(super) responses: Vec<Response>,
    pub(super) evaluation: map::Evaluation,
}
#[derive(Debug)]
pub(super) enum References<'p> {
    Map(Vec<MapHistoryReference>),
    Set(&'p [set::Evaluation]),
}
#[derive(Debug)]
pub(super) struct AssociativePlan<'p> {
    proof: SourceProof<'p>,
    owner_types: Vec<CollectionType>,
    layout: FrameLayout,
    marker_slot: usize,
    packets: Vec<Packet<'p>>,
    returned: ReturnWord,
    references: References<'p>,
}
impl<'p> AssociativePlan<'p> {
    pub(super) fn proof(&self) -> SourceProof<'p> {
        self.proof
    }
    pub(super) fn mode(&self) -> Mode {
        self.proof.mode()
    }
    pub(super) fn owner_types(&self) -> &[CollectionType] {
        &self.owner_types
    }
    pub(super) fn layout(&self) -> FrameLayout {
        self.layout
    }
    pub(super) fn marker_slot(&self) -> usize {
        self.marker_slot
    }
    pub(super) fn packets(&self) -> &[Packet<'p>] {
        &self.packets
    }
    pub(super) fn returned(&self) -> ReturnWord {
        self.returned
    }
    pub(super) fn references(&self) -> &References<'p> {
        &self.references
    }
    /// Observer role words are contiguous in increasing address order.
    /// Use the exact source-owner and result IDs, reverse physical RBP slots.
    pub(super) fn role(&self, slot: usize) -> R<StackSlot> {
        if slot > self.marker_slot {
            return Err(err("role outside original observer extent"));
        }
        self.layout
            .slot(self.marker_slot - slot)
            .map_err(|why| format!("{why:?}"))
    }
    pub(super) fn role_offset(&self) -> R<u32> {
        self.layout
            .frame_bytes()
            .checked_sub((self.layout.slot_count() * 8) as u32)
            .ok_or_else(|| err("role base underflow"))
    }
}
fn encode(kind: ScalarKind, value: Scalar) -> R<u64> {
    let word = kind.encode(value).map_err(|why| format!("{why:?}"))?;
    if kind.decode(word).ok() != Some(value) {
        return Err(err("noncanonical source key/result"));
    }
    Ok(word)
}
fn result_slot(owners: usize, results: usize, id: usize) -> R<usize> {
    if id >= results {
        return Err(err("result outside exact graph"));
    }
    Ok(owners + 2 * id)
}
fn reserve_target(target: u64) -> R<Arg> {
    if !HeapMapTier::Slots8.allows_capacity(target)
        || target
            .checked_mul(graph::SLOT_BYTES)
            .is_none_or(|b| b > 192)
    {
        return Err(err("request exceeds closed Slots8 byte geometry"));
    }
    Ok(Arg::SlotCount(target))
}
fn task<'p>(ordinal: usize, source: SourceSite<'p>, owner: usize, action: Action) -> R<Packet<'p>> {
    if let Action::Runtime {
        primitive, args, ..
    } = &action
        && (args.len() != primitive.signature().1
            || (!matches!(primitive, Primitive::Create)
                && args.first() != Some(&Arg::Owner(owner))))
    {
        return Err(err(
            "runtime argument geometry differs from original source role",
        ));
    }
    let marker = u16::try_from(ordinal + 1).map_err(|_| err("marker overflow"))?;
    Ok(Packet {
        ordinal,
        source,
        owner,
        action,
        marker,
    })
}
fn map_packets(g: &Graph) -> R<Vec<Packet<'_>>> {
    if g.tier() != HeapMapTier::Slots8 {
        return Err(err("legacy Map first route must be Slots8"));
    }
    let result = |id, kind| {
        if g.result_kinds().get(id) != Some(&kind) {
            return Err(err("actual Map result kind differs"));
        }
        result_slot(g.owner_count(), g.result_count(), id)
    };
    g.sites()
        .iter()
        .enumerate()
        .map(|(i, s)| {
            let key = |key| Arg::Key {
                kind: ScalarKind::U64,
                word: key,
            };
            let call = |primitive, args, result| Action::Runtime {
                primitive,
                args,
                result,
            };
            let (owner, action) = match s.operation {
                O::Empty { owner } => (
                    owner,
                    call(Primitive::Create, vec![], ResultAction::CreatedOwner(owner)),
                ),
                O::Reserve {
                    owner,
                    target,
                    dest,
                } => (
                    owner,
                    call(
                        Primitive::Reserve,
                        vec![Arg::Owner(owner), reserve_target(target)?],
                        ResultAction::ReserveStatus {
                            status: result(dest, ResultKind::Reserve)?,
                        },
                    ),
                ),
                O::Put {
                    owner,
                    key: k,
                    value,
                    dest,
                } => {
                    let status = result(dest, ResultKind::Put)?;
                    (
                        owner,
                        call(
                            Primitive::Put,
                            vec![Arg::Owner(owner), key(k), Arg::ValueU64(value)],
                            ResultAction::MapPair {
                                status,
                                value: status + 1,
                                max_status: 2,
                            },
                        ),
                    )
                }
                O::Get {
                    owner,
                    key: k,
                    dest,
                }
                | O::Remove {
                    owner,
                    key: k,
                    dest,
                } => {
                    let status = result(dest, ResultKind::Lookup)?;
                    let p = if matches!(s.operation, O::Get { .. }) {
                        Primitive::Get
                    } else {
                        Primitive::Remove
                    };
                    (
                        owner,
                        call(
                            p,
                            vec![Arg::Owner(owner), key(k)],
                            ResultAction::MapPair {
                                status,
                                value: status + 1,
                                max_status: 1,
                            },
                        ),
                    )
                }
                O::Move { source, dest } => (source, Action::Move { source, dest }),
                O::Drop { owner } => (
                    owner,
                    call(
                        Primitive::Drop,
                        vec![Arg::Owner(owner)],
                        ResultAction::ReleasedOwner(owner),
                    ),
                ),
            };
            task(i, SourceSite::Map(s), owner, action)
        })
        .collect()
}
fn set_packets(g: &SetGraph) -> R<Vec<Packet<'_>>> {
    let result = |id, kind| {
        if g.result_types().get(id) != Some(&kind) {
            return Err(err("actual Set result kind differs"));
        }
        result_slot(g.owner_types().len(), g.result_types().len(), id)
    };
    g.sites()
        .iter()
        .enumerate()
        .map(|(i, s)| {
            let key = |owner, k: Scalar| {
                let Some(CollectionType::Set { key: kind }) = g.owner_types().get(owner) else {
                    return Err(err("Set owner type witness absent"));
                };
                Ok(Arg::Key {
                    kind: *kind,
                    word: encode(*kind, k)?,
                })
            };
            let call = |primitive, args, result| Action::Runtime {
                primitive,
                args,
                result,
            };
            let (owner, action) = match s.operation {
                S::Empty { owner } => (
                    owner,
                    call(Primitive::Create, vec![], ResultAction::CreatedOwner(owner)),
                ),
                S::Reserve {
                    owner,
                    target,
                    dest,
                } => (
                    owner,
                    call(
                        Primitive::Reserve,
                        vec![Arg::Owner(owner), reserve_target(target)?],
                        ResultAction::ReserveStatus {
                            status: result(dest, SetResultKind::Reserve)?,
                        },
                    ),
                ),
                S::Insert {
                    owner,
                    key: k,
                    dest,
                } => (
                    owner,
                    call(
                        Primitive::SetInsert,
                        vec![Arg::Owner(owner), key(owner, k)?],
                        ResultAction::SetPair {
                            status: result(dest, SetResultKind::Insert)?,
                            kind: ScalarKind::U64,
                            max_status: 2,
                        },
                    ),
                ),
                S::Contains {
                    owner,
                    key: k,
                    dest,
                }
                | S::Remove {
                    owner,
                    key: k,
                    dest,
                } => {
                    let (p, r) = if matches!(s.operation, S::Contains { .. }) {
                        (Primitive::Get, SetResultKind::Contains)
                    } else {
                        (Primitive::Remove, SetResultKind::Remove)
                    };
                    (
                        owner,
                        call(
                            p,
                            vec![Arg::Owner(owner), key(owner, k)?],
                            ResultAction::SetPair {
                                status: result(dest, r)?,
                                kind: ScalarKind::Bool,
                                max_status: 1,
                            },
                        ),
                    )
                }
                S::Move { source, dest } => (source, Action::Move { source, dest }),
                S::Drop { owner } => (
                    owner,
                    call(
                        Primitive::Drop,
                        vec![Arg::Owner(owner)],
                        ResultAction::ReleasedOwner(owner),
                    ),
                ),
            };
            task(i, SourceSite::Set(s), owner, action)
        })
        .collect()
}
fn map_reference(op: O) -> map::Operation {
    match op {
        O::Empty { owner } => map::Operation::Empty { owner },
        O::Reserve { owner, target, .. } => map::Operation::Reserve { owner, target },
        O::Put {
            owner, key, value, ..
        } => map::Operation::Put { owner, key, value },
        O::Get { owner, key, .. } => map::Operation::Get { owner, key },
        O::Remove { owner, key, .. } => map::Operation::Remove { owner, key },
        O::Move { source, dest } => map::Operation::Move { source, dest },
        O::Drop { owner } => map::Operation::Drop { owner },
    }
}
fn set_reference(op: S) -> set::Operation {
    match op {
        S::Empty { owner } => set::Operation::Empty { owner },
        S::Reserve { owner, target, .. } => set::Operation::Reserve { owner, target },
        S::Insert { owner, key, .. } => set::Operation::Insert { owner, key },
        S::Contains { owner, key, .. } => set::Operation::Contains { owner, key },
        S::Remove { owner, key, .. } => set::Operation::Remove { owner, key },
        S::Move { source, dest } => set::Operation::Move { source, dest },
        S::Drop { owner } => set::Operation::Drop { owner },
    }
}
fn compare_snapshot(expected: &proof::Snapshot, actual: &Snapshot) -> R<()> {
    if expected.retired_owners != actual.retired_owners
        || expected.retired_backings != actual.retired_backings
        || expected.next_owner != actual.next_owner
        || expected.next_backing != actual.next_backing
        || !actual.loans.is_empty()
        || !actual.ended_loans.is_empty()
        || actual.next_loan != 0
        || expected.owners.len() != actual.owners.len()
    {
        return Err(err("Map proof/reference identity frontier differs"));
    }
    for (p, r) in expected.owners.iter().zip(&actual.owners) {
        if p.place != r.place
            || p.identity != r.identity
            || p.backing != r.backing
            || p.revision != r.revision
            || p.len != r.len
            || p.slots.len() != r.initialized.len()
            || p.slots.iter().zip(&r.initialized).any(|(a, b)| {
                a.tag != u64::from(b.occupied) || a.key != b.key || a.value != b.value
            })
        {
            return Err(err("Map proof/reference exact table bytes or owner differ"));
        }
    }
    Ok(())
}
fn schedules(k: usize) -> impl Iterator<Item = Vec<Response>> {
    (0..=k).flat_map(move |len| {
        (0..(1usize << len)).map(move |mask| {
            (0..len)
                .map(move |b| {
                    if mask & (1 << b) == 0 {
                        Response::Available
                    } else {
                        Response::Denied
                    }
                })
                .collect()
        })
    })
}
fn no_write(events: &[map::Event]) -> bool {
    events.iter().all(|e| {
        !matches!(
            e,
            map::Event::Lane { write: true, .. }
                | map::Event::Release { .. }
                | map::Event::Allocate {
                    backing: Some(_),
                    ..
                }
        )
    })
}
fn read_only(events: &[map::Event]) -> bool {
    no_write(events)
        && !events
            .iter()
            .any(|e| matches!(e, map::Event::Allocate { .. }))
}
fn reserve_denied(events: &[map::Event], target: u64) -> bool {
    events
        == [map::Event::Allocate {
            bytes: target * graph::SLOT_BYTES,
            backing: None,
        }]
}
fn bind_map(proof: &VerifiedHeapMap) -> R<Vec<MapHistoryReference>> {
    if proof.graph().tier() != HeapMapTier::Slots8 {
        return Err(err("narrow Map source proof must remain Slots8"));
    }
    bind_map_reference(proof)
}
/// Exact source-owned tier only: wider callers may reuse the independent
/// history comparison without changing the existing narrow admission gate.
/// No caller-supplied capacity or tier can relabel a sealed proof.
pub(super) fn bind_map_reference(proof: &VerifiedHeapMap) -> R<Vec<MapHistoryReference>> {
    let g = proof.graph();
    let k = g.positive_reserve_sites();
    if k > g.tier().max_positive_reserve_sites()
        || proof.histories().len() != (1usize << (k + 1)) - 1
    {
        return Err(err("Map finite history extent differs"));
    }
    let ops = g
        .sites()
        .iter()
        .map(|s| map_reference(s.operation))
        .collect::<Vec<_>>();
    let tier = match g.tier() {
        HeapMapTier::Slots8 => map::HeapMapTier::Slots8,
        HeapMapTier::Slots16 => map::HeapMapTier::Slots16,
        HeapMapTier::Slots64 => map::HeapMapTier::Slots64,
        HeapMapTier::Slots256 => map::HeapMapTier::Slots256,
        HeapMapTier::Slots4096 => map::HeapMapTier::Slots4096,
    };
    let mut references = Vec::new();
    for response in schedules(k) {
        let mut hist = proof.histories().iter().filter(|h| h.responses == response);
        let h = hist
            .next()
            .ok_or_else(|| err("Map exact response history absent"))?;
        let r = map::evaluate_tier(tier, &ops, &response).map_err(|why| format!("{why:?}"))?;
        if hist.next().is_some()
            || r.tier() != tier
            || h.steps.len() != r.steps.len()
            || h.consumed != r.allocations_consumed
            || h.responses.len().checked_sub(h.consumed) != Some(r.unused_allocations)
        {
            return Err(err("Map proof/reference response consumption differs"));
        }
        let mut previous = proof::Snapshot::default();
        let mut results = vec![None; g.result_count()];
        for (i, (p, step)) in h.steps.iter().zip(&r.steps).enumerate() {
            let op = g
                .sites()
                .get(i)
                .ok_or_else(|| err("Map source site absent"))?
                .operation;
            if p.site != i || step.operation != map_reference(op) {
                return Err(err("Map exact proof/reference source site differs"));
            }
            compare_snapshot(&previous, &step.before)?;
            compare_snapshot(&p.after, &step.after)?;
            match (op, p.result, step.outcome) {
                (
                    O::Reserve { dest, .. }
                    | O::Put { dest, .. }
                    | O::Get { dest, .. }
                    | O::Remove { dest, .. },
                    Some(pair),
                    map::Outcome::Pair { status, value },
                ) if (pair.status, pair.value) == (status, value) => {
                    if results
                        .get_mut(dest)
                        .ok_or_else(|| err("Map result role absent"))?
                        .replace((status, value))
                        .is_some()
                    {
                        return Err(err("duplicate exact Map result"));
                    }
                    // Reference preserves no-op/denied reserve and read-only
                    // queries, including tombstone bytes and peer mappings.
                    if (matches!(op, O::Reserve { .. }) && status != 1
                        || matches!(op, O::Get { .. })
                        || matches!(op, O::Put { .. }) && status == 2
                        || matches!(op, O::Remove { .. }) && status == 0)
                        && (step.before != step.after || !no_write(&step.events))
                    {
                        return Err(err("non-mutating Map result changed exact table/owner"));
                    }
                    match op {
                        O::Reserve { target, .. }
                            if status == 2 && !reserve_denied(&step.events, target) =>
                        {
                            return Err(err("Map denied reserve exact allocation event differs"));
                        }
                        O::Reserve { .. } if status == 0 && !read_only(&step.events) => {
                            return Err(err("Map no-op reserve consumed an allocation"));
                        }
                        O::Get { .. } | O::Put { .. } | O::Remove { .. }
                            if step.events.iter().any(|e| {
                                matches!(
                                    e,
                                    map::Event::Allocate { .. } | map::Event::Release { .. }
                                )
                            }) =>
                        {
                            return Err(err("Map ordinary lookup/update unexpectedly reallocates"));
                        }
                        _ => {}
                    }
                    if matches!(op,O::Remove{..})&&status==1&&step.events.iter().any(|e|matches!(e,map::Event::Lane{offset,write:true,..} if offset%graph::SLOT_BYTES!=0)){
                        return Err(err("Map deletion overwrote stale key/value lanes"));
                    }
                }
                (O::Empty { .. }, None, map::Outcome::Created { identity })
                    if identity == previous.next_owner => {}
                (O::Move { .. }, None, map::Outcome::Moved)
                | (O::Drop { .. }, None, map::Outcome::Dropped) => {}
                _ => return Err(err("Map source result mismatch")),
            }
            previous = p.after.clone();
        }
        match (h.completion, r.completion) {
            (proof::Completion::Returned(ret), map::Completion::Finished) => {
                let actual = match g.return_value() {
                    ReturnValue::Literal(v) => v,
                    ReturnValue::Field { result, field } => {
                        let (status, value) = results
                            .get(result)
                            .copied()
                            .flatten()
                            .ok_or_else(|| err("Map return uninitialized"))?;
                        if field == Field::Status {
                            status
                        } else {
                            value
                        }
                    }
                };
                if actual != ret
                    || !g.allowed_returns().contains(&actual)
                    || r.missing.is_some()
                    || h.steps.len() != g.sites().len()
                    || results.iter().any(Option::is_none)
                    || !previous.owners.is_empty()
                {
                    return Err(err("Map exact return/cleanup differs"));
                }
            }
            (
                proof::Completion::MissingResponse { site },
                map::Completion::MissingResponse { site: s },
            ) if site == s
                && site == h.steps.len()
                && h.consumed == response.len()
                && response.len() < k =>
            {
                let Some(graph::Site {
                    operation: O::Reserve { owner, target, .. },
                    ..
                }) = g.sites().get(site)
                else {
                    return Err(err("Map missing response not original reserve"));
                };
                let old = previous
                    .owners
                    .iter()
                    .find(|o| o.place == *owner)
                    .ok_or_else(|| err("Map missing response owner absent"))?;
                if r.missing
                    != Some(map::MissingBoundary {
                        owner: *owner,
                        target: *target,
                    })
                    || *target <= old.slots.len() as u64
                {
                    return Err(err("Map missing response at no-op or wrong owner"));
                }
            }
            _ => return Err(err("Map proof/reference exact completion differs")),
        }
        references.push(MapHistoryReference {
            responses: response,
            evaluation: r,
        });
    }
    Ok(references)
}
fn set_result(result: SetProofResult) -> set::ResultRole {
    match result {
        SetProofResult::ReserveStatus(v) => set::ResultRole::ReserveStatus(v),
        SetProofResult::InsertStatus(v) => set::ResultRole::InsertStatus(v),
        SetProofResult::ContainsPresent(v) => set::ResultRole::ContainsPresent(v),
        SetProofResult::RemovePresent(v) => set::ResultRole::RemovePresent(v),
    }
}
fn bind_set(proof: &VerifiedHeapSet) -> R<&[set::Evaluation]> {
    let g = proof.graph();
    let k = g.positive_reserve_sites();
    if k > 3
        || proof.histories().len() != (1usize << (k + 1)) - 1
        || proof.histories().len() != proof.references().len()
    {
        return Err(err("Set proof/reference finite history extent differs"));
    }
    let ops = g
        .sites()
        .iter()
        .map(|s| set_reference(s.operation))
        .collect::<Vec<_>>();
    for response in schedules(k) {
        let mut candidates = proof
            .histories()
            .iter()
            .zip(proof.references())
            .filter(|(h, _)| h.responses == response);
        let (h, r) = candidates
            .next()
            .ok_or_else(|| err("Set exact response history absent"))?;
        let recomputed =
            set::evaluate(g.owner_types(), &ops, &response).map_err(|why| format!("{why:?}"))?;
        if candidates.next().is_some()
            || *r != recomputed
            || h.consumed != r.allocations_consumed
            || h.unused != r.unused_allocations
            || h.steps.len() != r.steps.len()
        {
            return Err(err("Set independent reference/history consumption differs"));
        }
        let mut results = vec![None; g.result_types().len()];
        for (i, (p, step)) in h.steps.iter().zip(&r.steps).enumerate() {
            let op = g
                .sites()
                .get(i)
                .ok_or_else(|| err("Set source site absent"))?
                .operation;
            if p.site != i
                || p.operation != op
                || set_reference(op) != step.operation
                || p.before != step.before
                || p.after != step.after
                || p.events != step.events
                || p.before
                    .owners
                    .iter()
                    .chain(&p.after.owners)
                    .any(|o| o.slots.iter().any(|s| s.value.is_some()))
            {
                return Err(err(
                    "Set exact source, neutral lane, owner or footprint differs",
                ));
            }
            match (op, p.outcome, step.outcome) {
                (
                    S::Reserve { dest, .. }
                    | S::Insert { dest, .. }
                    | S::Contains { dest, .. }
                    | S::Remove { dest, .. },
                    SetProofOutcome::Result { dest: d, result },
                    set::Outcome::Result(actual),
                ) if dest == d && set_result(result) == actual => {
                    if results
                        .get_mut(dest)
                        .ok_or_else(|| err("Set result role absent"))?
                        .replace(actual.scalar())
                        .is_some()
                    {
                        return Err(err("duplicate Set result"));
                    }
                    let unchanged = matches!(
                        actual,
                        set::ResultRole::ReserveStatus(0 | 2)
                            | set::ResultRole::InsertStatus(1 | 2)
                            | set::ResultRole::ContainsPresent(_)
                            | set::ResultRole::RemovePresent(false)
                    );
                    if unchanged && (p.before != p.after || !no_write(&p.events)) {
                        return Err(err(
                            "Set duplicate/read-only/missed operation wrote table or changed revision",
                        ));
                    }
                    if let S::Reserve { target, .. } = op {
                        if (actual == set::ResultRole::ReserveStatus(2)
                            && !reserve_denied(&p.events, target))
                            || (actual == set::ResultRole::ReserveStatus(0)
                                && !read_only(&p.events))
                        {
                            return Err(err("Set exact reserve allocation event differs"));
                        }
                    } else if p.events.iter().any(|e| {
                        matches!(e, map::Event::Allocate { .. } | map::Event::Release { .. })
                    }) {
                        return Err(err("Set ordinary lookup/update unexpectedly reallocates"));
                    }
                }
                (
                    S::Empty { .. },
                    SetProofOutcome::Created { identity },
                    set::Outcome::Created { identity: other },
                ) if identity == other => {}
                (S::Move { .. }, SetProofOutcome::Moved, set::Outcome::Moved)
                | (S::Drop { .. }, SetProofOutcome::Dropped, set::Outcome::Dropped) => {}
                _ => return Err(err("Set distinct result/source role differs")),
            }
        }
        if r.steps.last().is_some_and(|s| s.after != h.final_state) {
            return Err(err("Set final snapshot differs"));
        }
        match (h.completion, r.completion) {
            (SetCompletion::Returned(ret), map::Completion::Finished) => {
                let actual = match g.return_value() {
                    SetReturnValue::Literal(v) => v,
                    SetReturnValue::Field { result, .. } => results
                        .get(result)
                        .copied()
                        .flatten()
                        .ok_or_else(|| err("Set return uninitialized"))?,
                };
                if ret != actual
                    || !g
                        .allowed_returns()
                        .contains(&encode(g.return_kind(), actual)?)
                    || r.missing.is_some()
                    || h.steps.len() != g.sites().len()
                    || results.iter().any(Option::is_none)
                    || !h.final_state.owners.is_empty()
                {
                    return Err(err("Set exact return/cleanup differs"));
                }
            }
            (
                SetCompletion::MissingResponse {
                    site,
                    owner,
                    target,
                },
                map::Completion::MissingResponse { site: s },
            ) if site == s
                && site == h.steps.len()
                && h.consumed == response.len()
                && response.len() < k =>
            {
                if !matches!(g.sites().get(site),Some(graph::SetSite{operation:S::Reserve{owner:o,target:t,..},..}) if *o==owner&&*t==target)
                    || r.missing != Some(map::MissingBoundary { owner, target })
                    || h.final_state
                        .owners
                        .iter()
                        .find(|o| o.place == owner)
                        .is_none_or(|o| target <= o.slots.len() as u64)
                {
                    return Err(err("Set missing response at no-op/wrong owner"));
                }
            }
            _ => return Err(err("Set exact completion differs")),
        }
    }
    Ok(proof.references())
}
fn check_packets(plan: &AssociativePlan<'_>, source: &str, results: usize) -> R<()> {
    if plan.owner_types().is_empty()
        || plan.owner_types().len() > graph::MAX_OWNER_LOCALS
        || plan.packets().is_empty()
        || plan.packets().len() > graph::MAX_OPERATIONS
        || results > graph::MAX_OPERATIONS
    {
        return Err(err(
            "source/role inventory outside selected original bounds",
        ));
    }
    let owners = plan.owner_types().len();
    let mut live = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut writes = BTreeSet::new();
    for (i, p) in plan.packets().iter().enumerate() {
        let span = match (p.source, plan.mode()) {
            (SourceSite::Map(s), Mode::MapU64) => s.span,
            (SourceSite::Set(s), Mode::Set) => s.span,
            _ => return Err(err("Set cannot use a fabricated Map source site")),
        };
        if p.ordinal != i
            || p.marker != u16::try_from(i + 1).map_err(|_| err("marker overflow"))?
            || p.owner >= owners
            || span.start >= span.end
            || span.end > source.len()
            || !source.is_char_boundary(span.start)
            || !source.is_char_boundary(span.end)
        {
            return Err(err("source span/marker/owner ID differs"));
        }
        let result = match &p.action {
            Action::Move { source, dest } => {
                if *source != p.owner
                    || *dest >= owners
                    || !live.remove(source)
                    || *dest != seen.len()
                    || !seen.insert(*dest)
                    || !live.insert(*dest)
                    || plan.owner_types()[*source] != plan.owner_types()[*dest]
                {
                    return Err(err("exact owner move identity or vacancy differs"));
                }
                None
            }
            Action::Runtime {
                primitive,
                args,
                result,
            } => {
                if args.len() != primitive.signature().1
                    || matches!(
                        (plan.mode(), primitive),
                        (Mode::MapU64, Primitive::SetInsert) | (Mode::Set, Primitive::Put)
                    )
                {
                    return Err(err("wrong original storage-runtime mode/arity"));
                }
                if primitive.observer() == HeapMapOperation::Create {
                    if *result != ResultAction::CreatedOwner(p.owner)
                        || p.owner != seen.len()
                        || !seen.insert(p.owner)
                        || !live.insert(p.owner)
                    {
                        return Err(err("Create into non-vacant original owner"));
                    }
                } else if !live.contains(&p.owner) || args.first() != Some(&Arg::Owner(p.owner)) {
                    return Err(err("operation requires original live owner"));
                }
                if let Some(Arg::Key { kind, word }) = args.get(1) {
                    let owner_kind = plan.owner_types()[p.owner].key();
                    if *kind != owner_kind || kind.decode(*word).is_err() {
                        return Err(err("literal key has wrong nominal/canonical wire type"));
                    }
                }
                match *result {
                    ResultAction::CreatedOwner(id)
                        if *primitive == Primitive::Create && id == p.owner =>
                    {
                        None
                    }
                    ResultAction::ReleasedOwner(id)
                        if *primitive == Primitive::Drop && id == p.owner =>
                    {
                        live.remove(&id);
                        None
                    }
                    ResultAction::ReserveStatus { status } if *primitive == Primitive::Reserve => {
                        Some((status, None))
                    }
                    ResultAction::MapPair {
                        status,
                        value,
                        max_status,
                    } if plan.mode() == Mode::MapU64
                        && matches!(
                            primitive,
                            Primitive::Put | Primitive::Get | Primitive::Remove
                        )
                        && max_status == if *primitive == Primitive::Put { 2 } else { 1 } =>
                    {
                        Some((status, Some(value)))
                    }
                    ResultAction::SetPair {
                        status,
                        kind,
                        max_status,
                    } if plan.mode() == Mode::Set
                        && matches!(
                            primitive,
                            Primitive::SetInsert | Primitive::Get | Primitive::Remove
                        )
                        && (kind, max_status)
                            == if *primitive == Primitive::SetInsert {
                                (ScalarKind::U64, 2)
                            } else {
                                (ScalarKind::Bool, 1)
                            } =>
                    {
                        Some((status, None))
                    }
                    _ => {
                        return Err(err(
                            "runtime reply role/word count differs from selected primitive",
                        ));
                    }
                }
            }
        };
        if live.len() > graph::MAX_LIVE_OWNERS {
            return Err(err("live owners exceed original profile"));
        }
        if let Some((status, value)) = result {
            if status < owners
                || status >= plan.marker_slot()
                || !(status - owners).is_multiple_of(2)
                || !writes.insert(status)
            {
                return Err(err("result role duplicate or outside original frame"));
            }
            if let Some(value) = value
                && (value != status + 1 || !writes.insert(value))
            {
                return Err(err("Map payload geometry differs"));
            }
        }
    }
    if !live.is_empty()
        || seen.len() != owners
        || writes
            .iter()
            .filter(|s| (**s - owners).is_multiple_of(2))
            .count()
            != results
    {
        return Err(err("incomplete exact ownership/result schedule"));
    }
    if let ReturnWord::Role { slot, .. } = plan.returned()
        && !writes.contains(&slot)
    {
        return Err(err("return points at uninitialized or hidden result lane"));
    }
    for slot in 0..=plan.marker_slot() {
        if plan.role(slot)?.displacement()
            != -(plan.layout().frame_bytes() as i32)
                + plan.role_offset()? as i32
                + (slot * 8) as i32
        {
            return Err(err("observer role geometry differs from O0 frame"));
        }
    }
    Ok(())
}
pub(super) fn plan_associative(proof: SourceProof<'_>) -> R<AssociativePlan<'_>> {
    let (source, owner_types, results, packets, returned, references) = match proof {
        SourceProof::Map(p) => {
            let g = p.graph();
            let types = vec![
                CollectionType::Map {
                    key: ScalarKind::U64,
                    value: ScalarKind::U64
                };
                g.owner_count()
            ];
            let ret = match g.return_value() {
                ReturnValue::Literal(word) => ReturnWord::Literal {
                    kind: ScalarKind::U64,
                    word,
                },
                ReturnValue::Field { result, field } => {
                    let slot = result_slot(g.owner_count(), g.result_count(), result)?;
                    if field == Field::Value
                        && g.result_kinds().get(result) == Some(&ResultKind::Reserve)
                    {
                        return Err(err("Map reserve has no payload"));
                    }
                    ReturnWord::Role {
                        kind: ScalarKind::U64,
                        slot: slot + usize::from(field == Field::Value),
                    }
                }
            };
            (
                g.source(),
                types,
                g.result_count(),
                map_packets(g)?,
                ret,
                References::Map(bind_map(p)?),
            )
        }
        SourceProof::Set(p) => {
            let g = p.graph();
            let ret = match g.return_value() {
                SetReturnValue::Literal(value) => ReturnWord::Literal {
                    kind: g.return_kind(),
                    word: encode(g.return_kind(), value)?,
                },
                SetReturnValue::Field { result, field } => {
                    if g.result_types()
                        .get(result)
                        .and_then(|r| r.field_kind(field))
                        != Some(g.return_kind())
                    {
                        return Err(err("Set return field kind differs"));
                    }
                    ReturnWord::Role {
                        kind: g.return_kind(),
                        slot: result_slot(g.owner_types().len(), g.result_types().len(), result)?,
                    }
                }
            };
            (
                g.source(),
                g.owner_types().to_vec(),
                g.result_types().len(),
                set_packets(g)?,
                ret,
                References::Set(bind_set(p)?),
            )
        }
    };
    let marker_slot = owner_types.len() + 2 * results;
    let layout = FrameLayout::new(marker_slot + 1).map_err(|why| format!("{why:?}"))?;
    if layout.frame_bytes() > 4096 {
        return Err(err("observer frame outside original bounds"));
    }
    let plan = AssociativePlan {
        proof,
        owner_types,
        layout,
        marker_slot,
        packets,
        returned,
        references,
    };
    check_packets(&plan, source, results)?;
    Ok(plan)
}

#[cfg(test)]
mod tests {
    use super::*;
    const COLLISION: &str = include_str!("../heap_map_gate_fixtures/collision_rehash.rb");
    const PEER: &str = include_str!("../heap_map_gate_fixtures/peer_move.rb");
    const NOOP: &str = include_str!("../heap_map_gate_fixtures/zero_and_noop.rb");
    const FULL: &str = include_str!("../heap_map_gate_fixtures/full_probe_hole.rb");
    const SET_COLLISION: &str = include_str!("../heap_map_gate_fixtures/set_i16_bool_collision.rb");
    const SET_REFILL: &str = include_str!("../heap_map_gate_fixtures/set_u8_u64_refill.rb");

    #[test]
    fn exact_map_profiles_full_history_and_slot_geometry() {
        for source in [COLLISION, PEER, NOOP, FULL] {
            let proof = proof::verify(source).unwrap();
            let p = plan_associative(SourceProof::Map(&proof)).unwrap();
            assert!(
                matches!(p.proof(),SourceProof::Map(original) if std::ptr::eq(original,&proof))
            );
            assert_eq!(p.mode(), Mode::MapU64);
            assert_eq!(p.owner_types().len(), proof.graph().owner_count());
            let References::Map(r) = p.references() else {
                panic!("wrong Map reference");
            };
            assert_eq!(r.len(), proof.histories().len());
            for reference in r {
                let history = proof
                    .histories()
                    .iter()
                    .find(|h| h.responses == reference.responses)
                    .unwrap();
                assert_eq!(history.steps.len(), reference.evaluation.steps.len());
            }
            assert_eq!(p.packets().len(), proof.graph().sites().len());
            for (i, s) in p.packets().iter().enumerate() {
                assert!(
                    matches!(s.source,SourceSite::Map(original) if std::ptr::eq(original,&proof.graph().sites()[i]))
                );
                assert_eq!(s.marker as usize, i + 1);
            }
            assert!(p.layout().frame_bytes().is_multiple_of(16));
            assert_ne!(p.role(0).unwrap(), p.role(p.marker_slot()).unwrap());
        }
    }
    #[test]
    fn exact_set_typed_wire_duplicate_neutral_and_no_map_put() {
        for source in [SET_COLLISION, SET_REFILL] {
            let proof = proof::verify_set(source).unwrap();
            let p = plan_associative(SourceProof::Set(&proof)).unwrap();
            assert!(
                matches!(p.proof(),SourceProof::Set(original) if std::ptr::eq(original,&proof))
            );
            assert_eq!(p.mode(), Mode::Set);
            let References::Set(r) = p.references() else {
                panic!("wrong distinct reference");
            };
            assert_eq!(*r, proof.references());
            assert!(p.packets().iter().any(|s| matches!(
                s.action,
                Action::Runtime {
                    primitive: Primitive::SetInsert,
                    ..
                }
            )));
            assert!(p.packets().iter().all(|s| !matches!(
                s.action,
                Action::Runtime {
                    primitive: Primitive::Put,
                    ..
                }
            )));
            for (i, s) in p.packets().iter().enumerate() {
                assert!(
                    matches!(s.source,SourceSite::Set(original) if std::ptr::eq(original,&proof.graph().sites()[i]))
                );
            }
            let mut observed_duplicate = false;
            for step in r.iter().flat_map(|h| &h.steps) {
                if step.outcome == set::Outcome::Result(set::ResultRole::InsertStatus(1)) {
                    observed_duplicate = true;
                    assert_eq!(step.before, step.after);
                    assert!(no_write(&step.events));
                }
            }
            assert!(observed_duplicate);
        }
    }
    #[test]
    fn wider_map_proof_cannot_upgrade_first_route() {
        let p = proof::verify_with_tier(COLLISION, HeapMapTier::Slots16).unwrap();
        assert!(plan_associative(SourceProof::Map(&p)).is_err());
    }
    #[test]
    fn exact_runtime_mode_and_signature_catalog() {
        assert_eq!(Primitive::Put.signature(), ("rable_map_put", 3, 2));
        assert_eq!(Primitive::SetInsert.signature(), ("rable_set_insert", 2, 2));
        assert_ne!(Primitive::Put.observer(), Primitive::SetInsert.observer());
        assert_eq!(encode(ScalarKind::I16, Scalar::I16(-1)).unwrap(), 65535);
        assert!(ScalarKind::I16.decode(u64::MAX).is_err());
        assert!(reserve_target(1).is_err());
        assert!(reserve_target(16).is_err());
    }
}
