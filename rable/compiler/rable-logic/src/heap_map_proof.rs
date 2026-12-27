//! Exhaustive finite return-contract proof for the private heap-map graph.
//! Independent elementary table model, deliberately separate from the
//! dynamic_map_reference Store. No target execution or public admission.
use rable_mir::heap_map_graph::{self as graph, Field, Graph, HeapMapTier, Operation, ReturnValue};
use rable_semantics::resource_reference::ReserveResponse;
use std::collections::{BTreeMap, BTreeSet};
mod iterator;
mod set;
mod typed;
pub use iterator::{
    MapIteratorProofError, MapIteratorProofHistory, MapIteratorProofStep, VerifiedMapIterator,
    verify_map_iterator,
};
pub use set::{
    SetCompletion, SetHistory, SetProofError, SetProofOutcome, SetProofResult, SetProofStep,
    VerifiedHeapSet, verify_set,
};
pub use typed::{
    TypedCompletion, TypedHistory, TypedProofError, TypedProofResult, TypedProofStep,
    VerifiedTypedHeapMap, verify_typed,
};

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Slot {
    pub tag: u64,
    pub key: u64,
    pub value: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwnerSnapshot {
    pub place: usize,
    pub identity: u64,
    pub backing: Option<u64>,
    pub revision: u64,
    pub slots: Vec<Slot>,
    pub len: usize,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Snapshot {
    pub owners: Vec<OwnerSnapshot>,
    pub retired_owners: Vec<u64>,
    pub retired_backings: Vec<u64>,
    pub next_owner: u64,
    pub next_backing: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OperationResult {
    pub status: u64,
    pub value: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Step {
    pub site: usize,
    pub result: Option<OperationResult>,
    pub after: Snapshot,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Completion {
    Returned(u64),
    MissingResponse { site: usize },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct History {
    pub responses: Vec<ReserveResponse>,
    pub consumed: usize,
    pub steps: Vec<Step>,
    pub completion: Completion,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProofError {
    Projection(graph::ProjectionError),
    Invariant,
    Refuted {
        responses: Vec<ReserveResponse>,
        returned: u64,
    },
}

#[derive(Debug)]
pub struct VerifiedHeapMap {
    graph: Graph,
    histories: Vec<History>,
}

impl VerifiedHeapMap {
    pub fn graph(&self) -> &Graph {
        &self.graph
    }
    pub fn histories(&self) -> &[History] {
        &self.histories
    }
}

type R<T> = Result<T, ProofError>;

#[derive(Default)]
struct State {
    tier: HeapMapTier,
    owners: BTreeMap<usize, OwnerSnapshot>,
    retired_owners: BTreeSet<u64>,
    retired_backings: BTreeSet<u64>,
    next_owner: u64,
    next_backing: u64,
}

fn members(slots: &[Slot]) -> R<BTreeMap<u64, u64>> {
    let mut result = BTreeMap::new();
    for slot in slots {
        match slot.tag {
            0 => (),
            1 if result.insert(slot.key, slot.value).is_none() => (),
            _ => return Err(ProofError::Invariant),
        }
    }
    Ok(result)
}

fn find(slots: &[Slot], key: u64) -> Option<usize> {
    slots
        .iter()
        .position(|slot| slot.tag == 1 && slot.key == key)
}

// Rank each free slot by its cyclic distance to home. This is intentionally
// separate from the reference Store's two consecutive range scan.
fn vacancy(slots: &[Slot], key: u64) -> Option<usize> {
    let n = slots.len();
    if n == 0 {
        return None;
    }
    let home = (key % n as u64) as usize;
    (0..n)
        .filter(|&i| slots[i].tag == 0)
        .min_by_key(|&i| (n + i - home) % n)
}

fn ids_are_partitioned(
    retired: &BTreeSet<u64>,
    mut live: impl Iterator<Item = u64>,
    end: u64,
) -> bool {
    let mut all = retired.clone();
    live.all(|id| id < end && all.insert(id)) && all.into_iter().eq(0..end)
}

fn slot_bytes(n: usize) -> R<u64> {
    u64::try_from(n)
        .ok()
        .and_then(|n| n.checked_mul(graph::SLOT_BYTES))
        .ok_or(ProofError::Invariant)
}

impl State {
    fn live_bytes(&self) -> R<u64> {
        self.owners.values().try_fold(0u64, |total, owner| {
            total
                .checked_add(slot_bytes(owner.slots.len())?)
                .ok_or(ProofError::Invariant)
        })
    }

    fn check(&self) -> R<()> {
        if self.live_bytes()?
            > self
                .tier
                .max_mapping_bytes()
                .checked_mul(graph::MAX_LIVE_OWNERS as u64)
                .ok_or(ProofError::Invariant)?
            || self.owners.len() > graph::MAX_LIVE_OWNERS
            || !ids_are_partitioned(
                &self.retired_owners,
                self.owners.values().map(|o| o.identity),
                self.next_owner,
            )
            || !ids_are_partitioned(
                &self.retired_backings,
                self.owners.values().filter_map(|o| o.backing),
                self.next_backing,
            )
        {
            return Err(ProofError::Invariant);
        }
        for (&place, owner) in &self.owners {
            if place != owner.place
                || !self.tier.allows_capacity(owner.slots.len() as u64)
                || slot_bytes(owner.slots.len())? > self.tier.max_mapping_bytes()
                || owner.backing.is_none() != owner.slots.is_empty()
                || members(&owner.slots)?.len() != owner.len
            {
                return Err(ProofError::Invariant);
            }
        }
        Ok(())
    }

    fn snapshot(&self) -> Snapshot {
        Snapshot {
            owners: self.owners.values().cloned().collect(),
            retired_owners: self.retired_owners.iter().copied().collect(),
            retired_backings: self.retired_backings.iter().copied().collect(),
            next_owner: self.next_owner,
            next_backing: self.next_backing,
        }
    }

    fn owner(&self, id: usize) -> R<&OwnerSnapshot> {
        self.owners.get(&id).ok_or(ProofError::Invariant)
    }

    fn owner_mut(&mut self, id: usize) -> R<&mut OwnerSnapshot> {
        self.owners.get_mut(&id).ok_or(ProofError::Invariant)
    }

    /// Validate the requested mapping and peak footprint before any
    /// allocator answer (including an absent answer) is considered.
    fn reserve_wants_growth(&self, owner: usize, target: u64) -> R<bool> {
        let old = self.owner(owner)?;
        let target_bytes = target
            .checked_mul(graph::SLOT_BYTES)
            .ok_or(ProofError::Invariant)?;
        if !self.tier.allows_capacity(target) || target_bytes > self.tier.max_mapping_bytes() {
            return Err(ProofError::Invariant);
        }
        if target <= old.slots.len() as u64 {
            return Ok(false);
        }
        let live_maps = self.owners.values().filter(|o| o.backing.is_some()).count() as u64;
        let peak_maps = live_maps.checked_add(1).ok_or(ProofError::Invariant)?;
        let peak_bytes = self
            .live_bytes()?
            .checked_add(target_bytes)
            .ok_or(ProofError::Invariant)?;
        if peak_maps > self.tier.peak_mappings() || peak_bytes > self.tier.peak_bytes() {
            return Err(ProofError::Invariant);
        }
        Ok(true)
    }

    fn operation(
        &mut self,
        op: Operation,
        responses: &[ReserveResponse],
        consumed: &mut usize,
    ) -> R<Option<(usize, OperationResult)>> {
        let pair = |dest, status, value| Some((dest, OperationResult { status, value }));
        Ok(match op {
            Operation::Empty { owner } => {
                if self.owners.contains_key(&owner) {
                    return Err(ProofError::Invariant);
                }
                self.owners.insert(
                    owner,
                    OwnerSnapshot {
                        place: owner,
                        identity: self.next_owner,
                        backing: None,
                        revision: 0,
                        slots: vec![],
                        len: 0,
                    },
                );
                self.next_owner += 1;
                None
            }
            Operation::Move { source, dest } => {
                if self.owners.contains_key(&dest) {
                    return Err(ProofError::Invariant);
                }
                let mut owner = self.owners.remove(&source).ok_or(ProofError::Invariant)?;
                owner.place = dest;
                self.owners.insert(dest, owner);
                None
            }
            Operation::Drop { owner } => {
                let owner = self.owners.remove(&owner).ok_or(ProofError::Invariant)?;
                if !self.retired_owners.insert(owner.identity) {
                    return Err(ProofError::Invariant);
                }
                if let Some(backing) = owner.backing
                    && !self.retired_backings.insert(backing)
                {
                    return Err(ProofError::Invariant);
                }
                None
            }
            Operation::Reserve {
                owner,
                target,
                dest,
            } => {
                let old = self.owner(owner)?.clone();
                if !self.reserve_wants_growth(owner, target)? {
                    pair(dest, 0, 0)
                } else {
                    let response = responses.get(*consumed).ok_or(ProofError::Invariant)?;
                    *consumed += 1;
                    match response {
                        ReserveResponse::Denied => pair(dest, 2, 0),
                        ReserveResponse::Available => {
                            let extent =
                                usize::try_from(target).map_err(|_| ProofError::Invariant)?;
                            let mut slots = vec![Slot::default(); extent];
                            for entry in old.slots.iter().filter(|s| s.tag == 1) {
                                let i = vacancy(&slots, entry.key).ok_or(ProofError::Invariant)?;
                                slots[i] = *entry;
                            }
                            if members(&slots)? != members(&old.slots)? {
                                return Err(ProofError::Invariant);
                            }
                            if let Some(backing) = old.backing
                                && !self.retired_backings.insert(backing)
                            {
                                return Err(ProofError::Invariant);
                            }
                            self.owners.insert(
                                owner,
                                OwnerSnapshot {
                                    slots,
                                    backing: Some(self.next_backing),
                                    revision: old.revision + 1,
                                    ..old
                                },
                            );
                            self.next_backing += 1;
                            pair(dest, 1, 0)
                        }
                    }
                }
            }
            Operation::Put {
                owner,
                key,
                value,
                dest,
            } => {
                let owner = self.owner_mut(owner)?;
                let mut expected = members(&owner.slots)?;
                let result = if let Some(i) = find(&owner.slots, key) {
                    let previous = owner.slots[i].value;
                    owner.slots[i].value = value;
                    owner.revision += 1;
                    if expected.insert(key, value) != Some(previous) {
                        return Err(ProofError::Invariant);
                    }
                    pair(dest, 1, previous)
                } else if let Some(i) = vacancy(&owner.slots, key) {
                    owner.slots[i] = Slot { tag: 1, key, value };
                    owner.len += 1;
                    owner.revision += 1;
                    if expected.insert(key, value).is_some() {
                        return Err(ProofError::Invariant);
                    }
                    pair(dest, 0, 0)
                } else {
                    pair(dest, 2, 0)
                };
                if members(&owner.slots)? != expected {
                    return Err(ProofError::Invariant);
                }
                result
            }
            Operation::Get { owner, key, dest } => {
                let owner = self.owner(owner)?;
                match find(&owner.slots, key) {
                    Some(i) => pair(dest, 1, owner.slots[i].value),
                    None => pair(dest, 0, 0),
                }
            }
            Operation::Remove { owner, key, dest } => {
                let owner = self.owner_mut(owner)?;
                let mut expected = members(&owner.slots)?;
                let result = if let Some(i) = find(&owner.slots, key) {
                    let value = owner.slots[i].value;
                    owner.slots[i].tag = 0;
                    owner.len -= 1;
                    owner.revision += 1;
                    if expected.remove(&key) != Some(value) {
                        return Err(ProofError::Invariant);
                    }
                    pair(dest, 1, value)
                } else {
                    pair(dest, 0, 0)
                };
                if members(&owner.slots)? != expected {
                    return Err(ProofError::Invariant);
                }
                result
            }
        })
    }
}

fn history(graph: &Graph, responses: Vec<ReserveResponse>) -> R<History> {
    let mut state = State {
        tier: graph.tier(),
        ..State::default()
    };
    let mut consumed = 0;
    let mut steps = Vec::new();
    let mut results = vec![None; graph.result_count()];
    for (site, op) in graph.sites().iter().enumerate() {
        // Prefix ending before a required allocator answer makes no change.
        if let Operation::Reserve { owner, target, .. } = op.operation
            && state.reserve_wants_growth(owner, target)?
            && consumed == responses.len()
        {
            return Ok(History {
                responses,
                consumed,
                steps,
                completion: Completion::MissingResponse { site },
            });
        }
        let result = state.operation(op.operation, &responses, &mut consumed)?;
        state.check()?;
        if let Some((dest, result)) = result {
            let Some(slot) = results.get_mut(dest) else {
                return Err(ProofError::Invariant);
            };
            if slot.replace(result).is_some() {
                return Err(ProofError::Invariant);
            }
        }
        steps.push(Step {
            site,
            result: result.map(|(_, pair)| pair),
            after: state.snapshot(),
        });
    }
    if !state.owners.is_empty() || results.iter().any(Option::is_none) {
        return Err(ProofError::Invariant);
    }
    let returned = match graph.return_value() {
        ReturnValue::Literal(value) => value,
        ReturnValue::Field { result, field } => {
            let result = results
                .get(result)
                .copied()
                .flatten()
                .ok_or(ProofError::Invariant)?;
            match field {
                Field::Status => result.status,
                Field::Value => result.value,
            }
        }
    };
    if !graph.allowed_returns().contains(&returned) {
        return Err(ProofError::Refuted {
            responses,
            returned,
        });
    }
    Ok(History {
        responses,
        consumed,
        steps,
        completion: Completion::Returned(returned),
    })
}

/// All finite allocation-choice schedules up to the number of positive
/// literal reserve sites. Each shorter completed/incomplete history is
/// retained, as are unused answers on complete schedules. The source-owned
/// graph, exact return contract and all history observations are sealed
/// together. Proof remains limited to this elementary one-frame model.
pub fn verify(source: &str) -> R<VerifiedHeapMap> {
    verify_with_tier(source, HeapMapTier::Slots8)
}

/// Explicit private tier proof: source and tier are sealed together. No
/// wider tier is inferred on rejection and no response history is skipped.
pub fn verify_with_tier(source: &str, tier: HeapMapTier) -> R<VerifiedHeapMap> {
    let graph = graph::lower_source_with_tier(source, tier).map_err(ProofError::Projection)?;
    verify_graph(graph)
}

/// Future explicit heap-map profile selection: determine the tier from
/// structurally accepted source before proving it once. No failed proof,
/// model error or unsupported capacity can trigger a larger-tier retry.
pub fn verify_minimum_tier(source: &str) -> R<VerifiedHeapMap> {
    let graph = graph::lower_source_minimum_tier(source).map_err(ProofError::Projection)?;
    verify_graph(graph)
}

/// Dispatch exactly once from a structurally classified source; a rejected
/// proof is never retried in the other dialect. This is proof, not linking.
#[derive(Debug)]
pub struct ClassifiedMapProof {
    inner: SelectedProof,
}

#[derive(Debug)]
enum SelectedProof {
    Legacy(VerifiedHeapMap),
    Typed(VerifiedTypedHeapMap),
}

impl ClassifiedMapProof {
    pub fn typed(&self) -> Option<&VerifiedTypedHeapMap> {
        match &self.inner {
            SelectedProof::Typed(proof) => Some(proof),
            _ => None,
        }
    }
    pub fn into_legacy(self) -> Option<VerifiedHeapMap> {
        match self.inner {
            SelectedProof::Legacy(proof) => Some(proof),
            _ => None,
        }
    }
}

#[derive(Debug)]
pub enum ClassifiedMapProofError {
    Projection(graph::ProjectionError),
    Legacy(ProofError),
    Typed(TypedProofError),
}

pub fn verify_classified(source: &str) -> Result<ClassifiedMapProof, ClassifiedMapProofError> {
    let classified =
        graph::classify_heap_map_source(source).map_err(ClassifiedMapProofError::Projection)?;
    if let Some(graph) = classified.legacy() {
        return verify_graph(graph.clone())
            .map(|proof| ClassifiedMapProof {
                inner: SelectedProof::Legacy(proof),
            })
            .map_err(ClassifiedMapProofError::Legacy);
    }
    let graph = classified
        .typed()
        .expect("sealed classifier has exactly one graph");
    typed::verify_typed_graph(graph.clone())
        .map(|proof| ClassifiedMapProof {
            inner: SelectedProof::Typed(proof),
        })
        .map_err(ClassifiedMapProofError::Typed)
}

fn verify_graph(graph: Graph) -> R<VerifiedHeapMap> {
    if graph.sites().len() > graph.tier().max_operations()
        || graph.positive_reserve_sites() > graph.tier().max_positive_reserve_sites()
    {
        return Err(ProofError::Invariant);
    }
    let mut histories = Vec::new();
    for len in 0..=graph.positive_reserve_sites() {
        for mask in 0..(1 << len) {
            let responses = (0..len)
                .map(|bit| {
                    if mask & (1 << bit) == 0 {
                        ReserveResponse::Available
                    } else {
                        ReserveResponse::Denied
                    }
                })
                .collect();
            histories.push(history(&graph, responses)?);
        }
    }
    if !histories
        .iter()
        .any(|h| matches!(h.completion, Completion::Returned(_)))
        || histories
            .iter()
            .filter(|h| h.responses.len() == graph.positive_reserve_sites())
            .any(|h| !matches!(h.completion, Completion::Returned(_)))
    {
        return Err(ProofError::Invariant);
    }
    Ok(VerifiedHeapMap { graph, histories })
}

#[test]
fn sparse_minimum_draft_selected_graph_matches_exact_proof() {
    const SOURCE: &str = r#"
#[verified] fn main()->u64 effects [Alloc] ensures{result==0 || result==93}{
 let mut m:HashMap<u64,u64> = map_empty();
 let first:MapReserveResult=map_try_reserve(&mut m,512);
 let placed:MapPutResult=map_put(&mut m,4095,93);
 let growth:MapReserveResult=map_try_reserve(&mut m,4096);
 let found:MapLookupResult=map_get(&m,4095);
 map_drop(m);
 return found.value;
}
"#;
    let proof = verify_minimum_tier(SOURCE).unwrap();
    let explicit = verify_with_tier(SOURCE, HeapMapTier::Slots4096).unwrap();
    assert_eq!(proof.graph(), explicit.graph());
    assert_eq!(proof.histories(), explicit.histories());
    assert_eq!(proof.histories().len(), 7);

    let refuted = SOURCE.replace("result==0 || result==93", "result==93");
    let selected = graph::lower_source_minimum_tier(&refuted).unwrap();
    assert_eq!(selected.tier(), HeapMapTier::Slots4096);
    assert!(matches!(
        verify_graph(selected),
        Err(ProofError::Refuted { .. })
    ));
}
