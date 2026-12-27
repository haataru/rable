//! Independent finite proof of the sealed typed associative source graph.
//! The existing elementary proof transitions operate on canonical lanes;
//! an exact type/identity witness is checked before and after each operation.
//! The independent typed Store/footprint bridge is checked only after proof.
use super::{OperationResult, State};
use rable_mir::{
    heap_map_graph::{
        self as graph, Field, HeapMapTier, Operation, ReturnValue, TypedGraph, TypedResultKind,
    },
    typed_map_scalar::{CollectionType, Scalar, ScalarKind},
};
use rable_semantics::{
    heap_map_reference as footprint, resource_reference::ReserveResponse,
    typed_heap_map_bridge as bridge, typed_map_reference as observation,
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TypedProofResult {
    pub kind: TypedResultKind,
    pub status: u64,
    pub value: Option<Scalar>,
}
impl TypedProofResult {
    fn field(self, field: Field) -> R<Scalar> {
        match field {
            Field::Status => Ok(Scalar::U64(self.status)),
            Field::Value => self.value.ok_or(TypedProofError::Invariant),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedProofStep {
    pub site: usize,
    pub result: Option<(usize, TypedProofResult)>,
    pub before: observation::Snapshot,
    pub after: observation::Snapshot,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TypedCompletion {
    Returned(Scalar),
    MissingResponse {
        site: usize,
        owner: usize,
        target: u64,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedHistory {
    pub responses: Vec<ReserveResponse>,
    pub consumed: usize,
    pub unused: usize,
    pub steps: Vec<TypedProofStep>,
    pub completion: TypedCompletion,
    /// Exact state at completed return or immediately before an unanswered
    /// allocation. This is not a fabricated complete execution.
    pub final_state: observation::Snapshot,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TypedProofError {
    Projection(graph::ProjectionError),
    Invariant,
    Refuted {
        responses: Vec<ReserveResponse>,
        returned: Scalar,
    },
    Reference(bridge::BridgeError),
    Disagreement {
        history: usize,
        site: Option<usize>,
    },
}

type R<T> = Result<T, TypedProofError>;

/// Only this constructor can seal typed proof and independent agreement.
/// No method exposes the legacy Graph/proof or admits native execution.
#[derive(Debug)]
pub struct VerifiedTypedHeapMap {
    graph: TypedGraph,
    histories: Vec<TypedHistory>,
    references: Vec<bridge::TypedEvaluation>,
}
impl VerifiedTypedHeapMap {
    pub fn graph(&self) -> &TypedGraph {
        &self.graph
    }
    pub fn histories(&self) -> &[TypedHistory] {
        &self.histories
    }
    pub fn references(&self) -> &[bridge::TypedEvaluation] {
        &self.references
    }
}

fn decode(kind: ScalarKind, word: u64) -> R<Scalar> {
    kind.decode(word).map_err(|_| TypedProofError::Invariant)
}
fn shape(catalog: &[CollectionType], owner: usize) -> R<(ScalarKind, ScalarKind)> {
    match catalog.get(owner) {
        Some(CollectionType::Map { key, value }) => Ok((*key, *value)),
        _ => Err(TypedProofError::Invariant),
    }
}

/// Independently check the entire stored graph before any response prefix.
fn check_catalog(graph: &TypedGraph) -> R<()> {
    let owner_types = graph.owner_types();
    let result_types = graph.result_types();
    if graph.tier() != HeapMapTier::Slots8
        || owner_types.is_empty()
        || owner_types.len() > graph::MAX_OWNER_LOCALS
        || graph.sites().len() > graph::MAX_OPERATIONS
        || graph.positive_reserve_sites() > graph::MAX_POSITIVE_RESERVE_SITES
    {
        return Err(TypedProofError::Invariant);
    }
    for &word in graph.allowed_returns() {
        decode(graph.return_kind(), word)?;
    }
    if graph.allowed_returns().is_empty() {
        return Err(TypedProofError::Invariant);
    }
    let mut live = BTreeSet::new();
    let mut next_owner = 0;
    let mut next_result = 0;
    let mut reserves = 0;
    let mut result = |dest, kind| -> R<()> {
        if dest != next_result || result_types.get(dest) != Some(&kind) {
            return Err(TypedProofError::Invariant);
        }
        next_result += 1;
        Ok(())
    };
    for site in graph.sites() {
        let span = site.span;
        if span.start >= span.end
            || span.end > graph.source().len()
            || !graph.source().is_char_boundary(span.start)
            || !graph.source().is_char_boundary(span.end)
        {
            return Err(TypedProofError::Invariant);
        }
        match site.operation {
            Operation::Empty { owner } => {
                shape(owner_types, owner)?;
                if owner != next_owner || !live.insert(owner) {
                    return Err(TypedProofError::Invariant);
                }
                next_owner += 1;
            }
            Operation::Move { source, dest } => {
                if dest != next_owner
                    || !live.remove(&source)
                    || !live.insert(dest)
                    || shape(owner_types, source)? != shape(owner_types, dest)?
                {
                    return Err(TypedProofError::Invariant);
                }
                next_owner += 1;
            }
            Operation::Drop { owner } => {
                if !live.remove(&owner) {
                    return Err(TypedProofError::Invariant);
                }
            }
            Operation::Reserve {
                owner,
                target,
                dest,
            } => {
                if !live.contains(&owner) || !graph.tier().allows_capacity(target) {
                    return Err(TypedProofError::Invariant);
                }
                reserves += usize::from(target > 0);
                result(dest, TypedResultKind::Reserve)?;
            }
            Operation::Put {
                owner,
                key,
                value,
                dest,
            } => {
                if !live.contains(&owner) {
                    return Err(TypedProofError::Invariant);
                }
                let (k, v) = shape(owner_types, owner)?;
                decode(k, key)?;
                decode(v, value)?;
                result(dest, TypedResultKind::Put(v))?;
            }
            Operation::Get { owner, key, dest } | Operation::Remove { owner, key, dest } => {
                if !live.contains(&owner) {
                    return Err(TypedProofError::Invariant);
                }
                let (k, v) = shape(owner_types, owner)?;
                decode(k, key)?;
                result(dest, TypedResultKind::Lookup(v))?;
            }
        }
        if live.len() > graph::MAX_LIVE_OWNERS {
            return Err(TypedProofError::Invariant);
        }
    }
    if !live.is_empty()
        || next_owner != owner_types.len()
        || next_result != result_types.len()
        || reserves != graph.positive_reserve_sites()
    {
        return Err(TypedProofError::Invariant);
    }
    match graph.return_value() {
        ReturnValue::Literal(bits) => {
            decode(graph.return_kind(), bits)?;
        }
        ReturnValue::Field { result, field } => {
            if result_types
                .get(result)
                .and_then(|kind| kind.field_kind(field))
                != Some(graph.return_kind())
            {
                return Err(TypedProofError::Invariant);
            }
        }
    }
    Ok(())
}

#[derive(Default)]
struct ProofState {
    raw: State,
    witnesses: BTreeMap<u64, CollectionType>,
}
impl ProofState {
    // Observation data types only are shared with the independent Store.
    // These values come from the elementary State, not the reference replay.
    fn snapshot(&self, catalog: &[CollectionType]) -> R<observation::Snapshot> {
        self.raw.check().map_err(|_| TypedProofError::Invariant)?;
        if !self.witnesses.keys().copied().eq(0..self.raw.next_owner) {
            return Err(TypedProofError::Invariant);
        }
        let raw = self.raw.snapshot();
        let mut owners = Vec::new();
        for owner in raw.owners {
            let collection = self
                .witnesses
                .get(&owner.identity)
                .copied()
                .ok_or(TypedProofError::Invariant)?;
            if catalog.get(owner.place) != Some(&collection) {
                return Err(TypedProofError::Invariant);
            }
            let (key, value) = shape(catalog, owner.place)?;
            let slots = owner
                .slots
                .iter()
                .map(|slot| {
                    // Both stale and occupied lanes are canonical, occupancy
                    // is separate, and canonical zero is a valid member value.
                    Ok(observation::Slot {
                        occupied: slot.tag == 1,
                        key: decode(key, slot.key)?,
                        value: Some(decode(value, slot.value)?),
                    })
                })
                .collect::<R<Vec<_>>>()?;
            owners.push(observation::OwnerSnapshot {
                place: owner.place,
                identity: owner.identity,
                backing: owner.backing,
                revision: owner.revision,
                collection,
                slots,
                len: owner.len,
            });
        }
        Ok(observation::Snapshot {
            owners,
            loans: Vec::new(),
            retired_owners: raw.retired_owners,
            retired_backings: raw.retired_backings,
            ended_loans: Vec::new(),
            witnesses: self.witnesses.iter().map(|(&id, &ty)| (id, ty)).collect(),
            next_owner: raw.next_owner,
            next_backing: raw.next_backing,
            next_loan: 0,
        })
    }

    fn step(
        &mut self,
        graph: &TypedGraph,
        op: Operation,
        responses: &[ReserveResponse],
        consumed: &mut usize,
    ) -> R<Option<(usize, TypedProofResult)>> {
        let catalog = graph.owner_types();
        // Pre-observation checks every live owner and stale lane even if the
        // next operation does not access it. New owner identity is minted
        // only by Empty; move retains the identical type witness forever.
        self.snapshot(catalog)?;
        let new = if let Operation::Empty { owner } = op {
            Some((
                self.raw.next_owner,
                *catalog.get(owner).ok_or(TypedProofError::Invariant)?,
            ))
        } else {
            None
        };
        let pair = self
            .raw
            .operation(op, responses, consumed)
            .map_err(|_| TypedProofError::Invariant)?;
        if let Some((id, kind)) = new
            && self.witnesses.insert(id, kind).is_some()
        {
            return Err(TypedProofError::Invariant);
        }
        self.snapshot(catalog)?;
        let expected = match op {
            Operation::Reserve {
                owner: _,
                target: _,
                dest,
            } => Some((dest, TypedResultKind::Reserve)),
            Operation::Put { owner, dest, .. } => {
                Some((dest, TypedResultKind::Put(shape(catalog, owner)?.1)))
            }
            Operation::Get { owner, dest, .. } | Operation::Remove { owner, dest, .. } => {
                Some((dest, TypedResultKind::Lookup(shape(catalog, owner)?.1)))
            }
            _ => None,
        };
        match (expected, pair) {
            (None, None) => Ok(None),
            (Some((dest, kind)), Some((actual, pair)))
                if dest == actual && graph.result_types().get(dest) == Some(&kind) =>
            {
                Ok(Some((dest, typed_pair(kind, pair)?)))
            }
            _ => Err(TypedProofError::Invariant),
        }
    }
}

fn typed_pair(kind: TypedResultKind, pair: OperationResult) -> R<TypedProofResult> {
    let value = match kind {
        TypedResultKind::Reserve if pair.status <= 2 && pair.value == 0 => None,
        TypedResultKind::Put(v) if pair.status <= 2 && (pair.status == 1 || pair.value == 0) => {
            Some(decode(v, pair.value)?)
        }
        TypedResultKind::Lookup(v) if pair.status <= 1 && (pair.status == 1 || pair.value == 0) => {
            Some(decode(v, pair.value)?)
        }
        _ => return Err(TypedProofError::Invariant),
    };
    Ok(TypedProofResult {
        kind,
        status: pair.status,
        value,
    })
}

fn history(graph: &TypedGraph, responses: Vec<ReserveResponse>) -> R<TypedHistory> {
    let mut state = ProofState {
        raw: State {
            tier: graph.tier(),
            ..State::default()
        },
        ..ProofState::default()
    };
    let mut consumed = 0;
    let mut steps = Vec::new();
    let mut results = vec![None; graph.result_types().len()];
    for (site, op) in graph.sites().iter().enumerate() {
        let before = state.snapshot(graph.owner_types())?;
        if let Operation::Reserve { owner, target, .. } = op.operation
            && target
                > state
                    .raw
                    .owner(owner)
                    .map_err(|_| TypedProofError::Invariant)?
                    .slots
                    .len() as u64
            && consumed == responses.len()
        {
            return Ok(TypedHistory {
                responses,
                consumed,
                unused: 0,
                steps,
                completion: TypedCompletion::MissingResponse {
                    site,
                    owner,
                    target,
                },
                final_state: before,
            });
        }
        let result = state.step(graph, op.operation, &responses, &mut consumed)?;
        if let Some((dest, result)) = result {
            let slot = results.get_mut(dest).ok_or(TypedProofError::Invariant)?;
            if slot.replace(result).is_some() {
                return Err(TypedProofError::Invariant);
            }
        }
        steps.push(TypedProofStep {
            site,
            result,
            before,
            after: state.snapshot(graph.owner_types())?,
        });
    }
    if !state.raw.owners.is_empty() || results.iter().any(Option::is_none) {
        return Err(TypedProofError::Invariant);
    }
    let returned = match graph.return_value() {
        ReturnValue::Literal(bits) => decode(graph.return_kind(), bits)?,
        ReturnValue::Field { result, field } => results
            .get(result)
            .copied()
            .flatten()
            .ok_or(TypedProofError::Invariant)?
            .field(field)?,
    };
    let returned_bits = graph
        .return_kind()
        .encode(returned)
        .map_err(|_| TypedProofError::Invariant)?;
    if !graph.allowed_returns().contains(&returned_bits) {
        return Err(TypedProofError::Refuted {
            responses,
            returned,
        });
    }
    let unused = responses
        .len()
        .checked_sub(consumed)
        .ok_or(TypedProofError::Invariant)?;
    Ok(TypedHistory {
        responses,
        consumed,
        unused,
        steps,
        completion: TypedCompletion::Returned(returned),
        final_state: state.snapshot(graph.owner_types())?,
    })
}

fn role(kind: TypedResultKind) -> bridge::ResultRole {
    match kind {
        TypedResultKind::Reserve => bridge::ResultRole::Reserve,
        TypedResultKind::Put(v) => bridge::ResultRole::Put(v),
        TypedResultKind::Lookup(v) => bridge::ResultRole::Lookup(v),
    }
}

fn compare(
    graph: &TypedGraph,
    h: &TypedHistory,
    reference: &bridge::TypedEvaluation,
    index: usize,
) -> R<()> {
    let disagreement = |site| TypedProofError::Disagreement {
        history: index,
        site,
    };
    let raw = reference.raw();
    if raw.allocations_consumed != h.consumed
        || raw.unused_allocations != h.unused
        || reference.steps().len() != h.steps.len()
        || raw.steps.len() != h.steps.len()
    {
        return Err(disagreement(None));
    }
    for (site, (proof, expected)) in h.steps.iter().zip(reference.steps()).enumerate() {
        if proof.site != site {
            return Err(disagreement(Some(site)));
        }
        let pair = proof.result.map(|(id, result)| {
            (
                id,
                bridge::TypedResult {
                    role: role(result.kind),
                    status: result.status,
                    value: result.value,
                },
            )
        });
        if (pair, &proof.before, &proof.after)
            != (expected.result, &expected.before, &expected.after)
        {
            return Err(disagreement(Some(proof.site)));
        }
    }
    let initial = ProofState::default().snapshot(graph.owner_types())?;
    if &h.final_state != reference.steps().last().map_or(&initial, |s| &s.after) {
        return Err(disagreement(None));
    }
    match h.completion {
        TypedCompletion::Returned(value) => {
            if raw.completion != footprint::Completion::Finished
                || raw.missing.is_some()
                || reference
                    .return_scalar(graph.return_value(), graph.return_kind())
                    .map_err(TypedProofError::Reference)?
                    != value
            {
                return Err(disagreement(None));
            }
        }
        TypedCompletion::MissingResponse {
            site,
            owner,
            target,
        } => {
            if raw.completion != (footprint::Completion::MissingResponse { site })
                || raw.missing != Some(footprint::MissingBoundary { owner, target })
            {
                return Err(disagreement(Some(site)));
            }
        }
    }
    Ok(())
}

/// Exhaustively prove every full/short finite allocation schedule for this
/// exact sealed source and compare each complete observation independently.
/// A false typed contract is refuted before constructing reference evidence.
pub fn verify_typed(source: &str) -> R<VerifiedTypedHeapMap> {
    let graph = graph::lower_typed_source(source).map_err(TypedProofError::Projection)?;
    verify_typed_graph(graph)
}

pub(super) fn verify_typed_graph(graph: TypedGraph) -> R<VerifiedTypedHeapMap> {
    check_catalog(&graph)?;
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
        .any(|h| matches!(h.completion, TypedCompletion::Returned(_)))
        || histories
            .iter()
            .filter(|h| h.responses.len() == graph.positive_reserve_sites())
            .any(|h| !matches!(h.completion, TypedCompletion::Returned(_)))
    {
        return Err(TypedProofError::Invariant);
    }
    let roles: Vec<_> = graph.result_types().iter().copied().map(role).collect();
    let mut references = Vec::new();
    for (index, h) in histories.iter().enumerate() {
        let reference = bridge::evaluate_sites(
            bridge::HeapMapTier::Slots8,
            graph.owner_types(),
            &roles,
            graph.sites(),
            &h.responses,
        )
        .map_err(TypedProofError::Reference)?;
        compare(&graph, h, &reference, index)?;
        references.push(reference);
    }
    Ok(VerifiedTypedHeapMap {
        graph,
        histories,
        references,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::heap_map_proof::{OwnerSnapshot, Slot};

    #[test]
    fn rejects_noncanonical_stale_lane_and_retyped_identity() {
        let collection = CollectionType::Map {
            key: ScalarKind::U8,
            value: ScalarKind::I16,
        };
        let mut state = ProofState::default();
        state.raw.next_owner = 1;
        state.raw.next_backing = 1;
        state.raw.owners.insert(
            0,
            OwnerSnapshot {
                place: 0,
                identity: 0,
                backing: Some(0),
                revision: 1,
                slots: vec![
                    Slot {
                        tag: 0,
                        key: 1,
                        value: 65535,
                    },
                    Slot::default(),
                ],
                len: 0,
            },
        );
        state.witnesses.insert(0, collection);
        assert!(state.snapshot(&[collection]).is_ok());
        // Vacancy is not a permission to ignore stale high bits.
        state.raw.owners.get_mut(&0).unwrap().slots[0].value = u64::MAX;
        assert_eq!(
            state.snapshot(&[collection]),
            Err(TypedProofError::Invariant)
        );
        state.raw.owners.get_mut(&0).unwrap().slots[0].value = 65535;
        let same_words_wrong_type = CollectionType::Map {
            key: ScalarKind::U64,
            value: ScalarKind::I16,
        };
        assert_eq!(
            state.snapshot(&[same_words_wrong_type]),
            Err(TypedProofError::Invariant)
        );
        state.witnesses.clear();
        assert_eq!(
            state.snapshot(&[collection]),
            Err(TypedProofError::Invariant)
        );
    }

    #[test]
    fn rejects_forged_result_bits_or_independent_history_disagreement() {
        for (kind, status, value) in [
            (TypedResultKind::Reserve, 0, 1),
            (TypedResultKind::Lookup(ScalarKind::Bool), 1, 2),
            (TypedResultKind::Put(ScalarKind::U8), 1, 256),
            (TypedResultKind::Lookup(ScalarKind::I16), 0, 65535),
            (TypedResultKind::Lookup(ScalarKind::U64), 2, 0),
        ] {
            assert_eq!(
                typed_pair(kind, OperationResult { status, value }),
                Err(TypedProofError::Invariant)
            );
        }
        let source = "#[verified] fn main() -> bool effects [Alloc] ensures { result == false || result == true } {
            let mut m: HashMap<u8,bool> = map_empty();
            let r: MapReserveResult = map_try_reserve(&mut m, 2);
            let p: MapPutResult<bool> = map_put(&mut m, cast::<u8>(1), true);
            let g: MapLookupResult<bool> = map_get(&m, cast::<u8>(1));
            map_drop(m);
            return g.value;
        }";
        let proof = verify_typed(source).unwrap();
        let index = 1; // one Available response
        let mut h = proof.histories[index].clone();
        assert_eq!(h.completion, TypedCompletion::Returned(Scalar::Bool(true)));
        let (_, pair) = h.steps[3].result.as_mut().unwrap();
        pair.value = Some(Scalar::U8(1)); // same word 1, wrong shape
        assert_eq!(
            compare(&proof.graph, &h, &proof.references[index], index),
            Err(TypedProofError::Disagreement {
                history: index,
                site: Some(3)
            })
        );
        let mut h = proof.histories[index].clone();
        h.completion = TypedCompletion::Returned(Scalar::Bool(false));
        assert_eq!(
            compare(&proof.graph, &h, &proof.references[index], index),
            Err(TypedProofError::Disagreement {
                history: index,
                site: None
            })
        );
    }
}
