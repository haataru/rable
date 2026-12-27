//! Independent typed validation for the exact existing aligned heap-map
//! reference and decoded footprint. A raw word never supplies a type witness.
//! Map-only, fixed one-frame operations; no source admission, native launch,
//! new allocator or widened execution profile is granted by this module.
use crate::{
    dynamic_map_reference as dynamic,
    heap_map_comparison::{self, ComparisonError},
    heap_map_reference as raw,
    resource_reference::ReserveResponse,
    typed_map_reference as typed,
};
use rable_mir::heap_map_graph as graph;
pub use raw::HeapMapTier;
use std::collections::BTreeSet;
pub use typed::{CollectionType, Scalar, ScalarKind};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResultRole {
    Reserve,
    Put(ScalarKind),
    Lookup(ScalarKind),
}

/// The status lane is always u64, while the payload belongs to its exact
/// declared collection value kind. Absent/inserted/full payloads are the
/// canonical typed zero, not a status or a present previous value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TypedResult {
    pub role: ResultRole,
    pub status: u64,
    pub value: Option<Scalar>,
}
impl TypedResult {
    pub fn field(self, field: graph::Field) -> Result<Scalar, BridgeError> {
        match field {
            graph::Field::Status => Ok(Scalar::U64(self.status)),
            graph::Field::Value => self.value.ok_or(BridgeError::ResultRole),
        }
    }
    pub fn previous_or_found(self) -> Option<Scalar> {
        match (self.role, self.status) {
            (ResultRole::Put(_) | ResultRole::Lookup(_), 1) => self.value,
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TypedOperation {
    Empty {
        owner: usize,
    },
    Reserve {
        owner: usize,
        target: u64,
        dest: usize,
    },
    Put {
        owner: usize,
        key: Scalar,
        value: Scalar,
        dest: usize,
    },
    Get {
        owner: usize,
        key: Scalar,
        dest: usize,
    },
    Remove {
        owner: usize,
        key: Scalar,
        dest: usize,
    },
    Move {
        source: usize,
        dest: usize,
    },
    Drop {
        owner: usize,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BridgeError {
    OwnerCatalog,
    WrongCollection,
    WrongScalar {
        expected: ScalarKind,
        actual: ScalarKind,
    },
    Noncanonical {
        kind: ScalarKind,
        bits: u64,
    },
    ResultRole,
    Raw(dynamic::Error),
    Typed(typed::Error),
    Operation,
    RawState,
    RawResult,
    Completion,
    Machine(ComparisonError),
}
impl From<dynamic::Error> for BridgeError {
    fn from(e: dynamic::Error) -> Self {
        Self::Raw(e)
    }
}
impl From<typed::Error> for BridgeError {
    fn from(e: typed::Error) -> Self {
        Self::Typed(e)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedStep {
    pub operation: TypedOperation,
    pub before: typed::Snapshot,
    pub after: typed::Snapshot,
    pub result: Option<(usize, TypedResult)>,
}

/// Private fields prevent substitution of an arbitrary raw evaluation after
/// the source catalog and typed replay have been checked. The independent
/// raw decoder comparison still checks every exact byte/event/identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedEvaluation {
    raw: raw::Evaluation,
    steps: Vec<TypedStep>,
}
impl TypedEvaluation {
    pub fn raw(&self) -> &raw::Evaluation {
        &self.raw
    }
    pub fn steps(&self) -> &[TypedStep] {
        &self.steps
    }
    pub fn return_scalar(
        &self,
        value: graph::ReturnValue,
        kind: ScalarKind,
    ) -> Result<Scalar, BridgeError> {
        if self.raw.completion != raw::Completion::Finished {
            return Err(BridgeError::Completion);
        }
        let scalar = match value {
            graph::ReturnValue::Literal(bits) => decode(kind, bits)?,
            graph::ReturnValue::Field { result, field } => self
                .steps
                .iter()
                .filter_map(|s| s.result)
                .find(|(id, _)| *id == result)
                .ok_or(BridgeError::ResultRole)?
                .1
                .field(field)?,
        };
        if scalar.kind() != kind {
            return Err(BridgeError::WrongScalar {
                expected: kind,
                actual: scalar.kind(),
            });
        }
        Ok(scalar)
    }
}

fn decode(kind: ScalarKind, bits: u64) -> Result<Scalar, BridgeError> {
    kind.decode(bits)
        .map_err(|_| BridgeError::Noncanonical { kind, bits })
}
fn encode(kind: ScalarKind, scalar: Scalar) -> Result<u64, BridgeError> {
    kind.encode(scalar).map_err(|_| BridgeError::WrongScalar {
        expected: kind,
        actual: scalar.kind(),
    })
}
fn map(catalog: &[CollectionType], owner: usize) -> Result<(ScalarKind, ScalarKind), BridgeError> {
    match catalog.get(owner).ok_or(BridgeError::OwnerCatalog)? {
        CollectionType::Map { key, value } => Ok((*key, *value)),
        // A duplicate set insertion is a no-write operation in the pure
        // set model, unlike raw map Put. Do not equate these semantics.
        CollectionType::Set { .. } => Err(BridgeError::WrongCollection),
    }
}

/// Exact canonical source words are decoded only under the separately
/// supplied owner type catalog. The caller must take both from a sealed
/// typed source projection; this bridge alone is not source authority.
pub fn operations_from_sites(
    catalog: &[CollectionType],
    sites: &[graph::Site],
) -> Result<Vec<TypedOperation>, BridgeError> {
    use graph::Operation as G;
    sites
        .iter()
        .map(|s| {
            Ok(match s.operation {
                G::Empty { owner } => TypedOperation::Empty { owner },
                G::Reserve {
                    owner,
                    target,
                    dest,
                } => TypedOperation::Reserve {
                    owner,
                    target,
                    dest,
                },
                G::Put {
                    owner,
                    key,
                    value,
                    dest,
                } => {
                    let (k, v) = map(catalog, owner)?;
                    TypedOperation::Put {
                        owner,
                        key: decode(k, key)?,
                        value: decode(v, value)?,
                        dest,
                    }
                }
                G::Get { owner, key, dest } => {
                    let (k, _) = map(catalog, owner)?;
                    TypedOperation::Get {
                        owner,
                        key: decode(k, key)?,
                        dest,
                    }
                }
                G::Remove { owner, key, dest } => {
                    let (k, _) = map(catalog, owner)?;
                    TypedOperation::Remove {
                        owner,
                        key: decode(k, key)?,
                        dest,
                    }
                }
                G::Move { source, dest } => TypedOperation::Move { source, dest },
                G::Drop { owner } => TypedOperation::Drop { owner },
            })
        })
        .collect()
}

fn introduce(
    catalog: &[CollectionType],
    place: usize,
    declared: &mut BTreeSet<usize>,
    live: &mut BTreeSet<usize>,
) -> Result<(), BridgeError> {
    map(catalog, place)?;
    if !declared.insert(place) || !live.insert(place) || live.len() > 2 {
        return Err(BridgeError::OwnerCatalog);
    }
    Ok(())
}
fn require_live(live: &BTreeSet<usize>, place: usize) -> Result<(), BridgeError> {
    if live.contains(&place) {
        Ok(())
    } else {
        Err(BridgeError::OwnerCatalog)
    }
}
fn result_role(
    roles: &[ResultRole],
    seen: &mut BTreeSet<usize>,
    dest: usize,
    wanted: ResultRole,
) -> Result<(), BridgeError> {
    if roles.get(dest) != Some(&wanted) || !seen.insert(dest) {
        return Err(BridgeError::ResultRole);
    }
    Ok(())
}

// Validate the full straight-line typed graph (including every site after a
// possible missing-response stop) before interpreting any allocation choice.
fn lower(
    catalog: &[CollectionType],
    roles: &[ResultRole],
    ops: &[TypedOperation],
) -> Result<Vec<raw::Operation>, BridgeError> {
    if catalog.is_empty()
        || ops.is_empty()
        || catalog.len() > raw::MAX_OWNER_LOCALS
        || roles.len() > raw::MAX_OPERATIONS
        || ops.len() > raw::MAX_OPERATIONS
    {
        return Err(BridgeError::OwnerCatalog);
    }
    let mut declared = BTreeSet::new();
    let mut live = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut raw_ops = Vec::with_capacity(ops.len());
    for &op in ops {
        raw_ops.push(match op {
            TypedOperation::Empty { owner } => {
                introduce(catalog, owner, &mut declared, &mut live)?;
                raw::Operation::Empty { owner }
            }
            TypedOperation::Reserve {
                owner,
                target,
                dest,
            } => {
                require_live(&live, owner)?;
                result_role(roles, &mut seen, dest, ResultRole::Reserve)?;
                raw::Operation::Reserve { owner, target }
            }
            TypedOperation::Put {
                owner,
                key,
                value,
                dest,
            } => {
                require_live(&live, owner)?;
                let (k, v) = map(catalog, owner)?;
                result_role(roles, &mut seen, dest, ResultRole::Put(v))?;
                raw::Operation::Put {
                    owner,
                    key: encode(k, key)?,
                    value: encode(v, value)?,
                }
            }
            TypedOperation::Get { owner, key, dest }
            | TypedOperation::Remove { owner, key, dest } => {
                require_live(&live, owner)?;
                let (k, v) = map(catalog, owner)?;
                result_role(roles, &mut seen, dest, ResultRole::Lookup(v))?;
                let key = encode(k, key)?;
                if matches!(op, TypedOperation::Get { .. }) {
                    raw::Operation::Get { owner, key }
                } else {
                    raw::Operation::Remove { owner, key }
                }
            }
            TypedOperation::Move { source, dest } => {
                require_live(&live, source)?;
                if map(catalog, source)? != map(catalog, dest)? {
                    return Err(BridgeError::WrongCollection);
                }
                live.remove(&source);
                introduce(catalog, dest, &mut declared, &mut live)?;
                raw::Operation::Move { source, dest }
            }
            TypedOperation::Drop { owner } => {
                require_live(&live, owner)?;
                live.remove(&owner);
                raw::Operation::Drop { owner }
            }
        });
    }
    if !live.is_empty() || !declared.iter().copied().eq(0..catalog.len()) {
        return Err(BridgeError::OwnerCatalog);
    }
    if !seen.iter().copied().eq(0..roles.len()) {
        return Err(BridgeError::ResultRole);
    }
    Ok(raw_ops)
}

fn compare_snapshot(
    catalog: &[CollectionType],
    raw: &dynamic::Snapshot,
    expected: &typed::Snapshot,
) -> Result<(), BridgeError> {
    if raw.next_owner != expected.next_owner
        || raw.next_backing != expected.next_backing
        || raw.next_loan != expected.next_loan
        || raw.retired_owners != expected.retired_owners
        || raw.retired_backings != expected.retired_backings
        || raw.ended_loans != expected.ended_loans
        || raw.loans != expected.loans
        || raw.owners.len() != expected.owners.len()
    {
        return Err(BridgeError::RawState);
    }
    for (r, t) in raw.owners.iter().zip(&expected.owners) {
        if r.place != t.place
            || r.identity != t.identity
            || r.backing != t.backing
            || r.revision != t.revision
            || r.len != t.len
            || r.initialized.len() != t.slots.len()
        {
            return Err(BridgeError::RawState);
        }
        let (key, value) = map(catalog, r.place)?;
        let collection = CollectionType::Map { key, value };
        if t.collection != collection || !expected.witnesses.contains(&(r.identity, collection)) {
            return Err(BridgeError::WrongCollection);
        }
        // Every initialized slot, including a vacant slot's stale key and
        // value, must have exact canonical words in its identity's domain.
        for (r, t) in r.initialized.iter().zip(&t.slots) {
            let key = decode(key, r.key)?;
            let value = decode(value, r.value)?;
            if r.occupied != t.occupied || key != t.key || Some(value) != t.value {
                return Err(BridgeError::RawState);
            }
        }
    }
    Ok(())
}

fn tier_slots(tier: HeapMapTier) -> u64 {
    match tier {
        HeapMapTier::Slots8 => 8,
        HeapMapTier::Slots16 => 16,
        HeapMapTier::Slots64 => 64,
        HeapMapTier::Slots256 | HeapMapTier::Slots4096 => 0, // no widened typed reference profile
    }
}

fn limits(tier: HeapMapTier) -> typed::Limits {
    // Independently select the same bounded profile, not a general typed
    // store horizon or an allocator byte-width inferred from the scalar.
    let slots = tier_slots(tier);
    typed::Limits {
        table_slots: slots,
        live_and_temporary_slots: 3 * slots,
        owners: 2,
        loans: 0,
        generations: raw::MAX_OPERATIONS as u64,
    }
}

fn pair(
    role: ResultRole,
    status: u64,
    payload: Option<Scalar>,
    actual: raw::Outcome,
) -> Result<TypedResult, BridgeError> {
    let raw::Outcome::Pair {
        status: raw_status,
        value: bits,
    } = actual
    else {
        return Err(BridgeError::RawResult);
    };
    let actual_value = match role {
        ResultRole::Reserve if bits == 0 => None,
        ResultRole::Reserve => return Err(BridgeError::RawResult),
        ResultRole::Put(kind) | ResultRole::Lookup(kind) => Some(decode(kind, bits)?),
    };
    if raw_status != status || actual_value != payload {
        return Err(BridgeError::RawResult);
    }
    Ok(TypedResult {
        role,
        status,
        value: payload,
    })
}

/// Replay typed Store independently against the raw evaluation. This
/// validation interface returns observations only; it cannot construct a
/// `TypedEvaluation` or admit a forged raw footprint to machine comparison.
pub fn validate_typed_projection(
    tier: HeapMapTier,
    catalog: &[CollectionType],
    roles: &[ResultRole],
    ops: &[TypedOperation],
    responses: &[ReserveResponse],
    evaluation: &raw::Evaluation,
) -> Result<Vec<TypedStep>, BridgeError> {
    if tier_slots(tier) == 0 {
        return Err(BridgeError::Raw(dynamic::Error::OutsideProfile));
    }
    let lowered = lower(catalog, roles, ops)?;
    if responses.len()>raw::MAX_GROWTH_SITES
        || lowered.iter().filter(|op|matches!(op,raw::Operation::Reserve{target,..} if *target>0)).count()>raw::MAX_GROWTH_SITES
        || lowered.iter().any(|op|matches!(op,raw::Operation::Reserve{target,..} if *target!=0 && (!target.is_power_of_two() || *target<2 || *target>tier_slots(tier)))) {
        return Err(BridgeError::Raw(dynamic::Error::OutsideProfile));
    }
    if evaluation.tier() != tier || evaluation.steps.len() > ops.len() {
        return Err(BridgeError::Completion);
    }
    let mut store = typed::Store::new(limits(tier))?;
    let mut used = 0;
    let mut steps = Vec::new();
    for (site, raw_step) in evaluation.steps.iter().enumerate() {
        let operation = ops[site];
        if raw_step.operation != lowered[site] {
            return Err(BridgeError::Operation);
        }
        let before = store.snapshot()?;
        compare_snapshot(catalog, &raw_step.before, &before)?;
        let result = match operation {
            TypedOperation::Empty { owner } => {
                let id = store.create(owner, catalog[owner])?;
                if raw_step.outcome != (raw::Outcome::Created { identity: id }) {
                    return Err(BridgeError::RawResult);
                }
                None
            }
            TypedOperation::Reserve {
                owner,
                target,
                dest,
            } => {
                let outcome = store.try_reserve(owner, target, responses.get(used).copied())?;
                used += usize::from(outcome.consumed);
                let status = match outcome.outcome {
                    typed::Growth::AlreadySufficient => 0,
                    typed::Growth::Grown => 1,
                    typed::Growth::AllocationDenied => 2,
                    typed::Growth::CapacityOverflow => return Err(BridgeError::Completion),
                };
                Some((
                    dest,
                    pair(ResultRole::Reserve, status, None, raw_step.outcome)?,
                ))
            }
            TypedOperation::Put {
                owner,
                key,
                value,
                dest,
            } => {
                let (_, v) = map(catalog, owner)?;
                let (status, previous) = match store.put(owner, key, value)? {
                    typed::Put::Inserted { .. } => (0, decode(v, 0)?),
                    typed::Put::Replaced { previous, .. } => (1, previous),
                    typed::Put::Full { key: k, value: x } if (k, x) == (key, value) => {
                        (2, decode(v, 0)?)
                    }
                    _ => return Err(BridgeError::RawResult),
                };
                Some((
                    dest,
                    pair(ResultRole::Put(v), status, Some(previous), raw_step.outcome)?,
                ))
            }
            TypedOperation::Get { owner, key, dest }
            | TypedOperation::Remove { owner, key, dest } => {
                let (_, v) = map(catalog, owner)?;
                let found = if matches!(operation, TypedOperation::Get { .. }) {
                    store.get(owner, key)?
                } else {
                    store.remove(owner, key)?
                };
                let status = u64::from(found.is_some());
                let payload = found.unwrap_or(decode(v, 0)?);
                Some((
                    dest,
                    pair(
                        ResultRole::Lookup(v),
                        status,
                        Some(payload),
                        raw_step.outcome,
                    )?,
                ))
            }
            TypedOperation::Move { source, dest } => {
                store.move_owner(source, dest)?;
                if raw_step.outcome != raw::Outcome::Moved {
                    return Err(BridgeError::RawResult);
                }
                None
            }
            TypedOperation::Drop { owner } => {
                store.drop_owner(owner)?;
                if raw_step.outcome != raw::Outcome::Dropped {
                    return Err(BridgeError::RawResult);
                }
                None
            }
        };
        let after = store.snapshot()?;
        compare_snapshot(catalog, &raw_step.after, &after)?;
        steps.push(TypedStep {
            operation,
            before,
            after,
            result,
        });
    }
    match evaluation.completion {
        raw::Completion::Finished => {
            if evaluation.missing.is_some()
                || steps.len() != ops.len()
                || !store.snapshot()?.owners.is_empty()
            {
                return Err(BridgeError::Completion);
            }
        }
        raw::Completion::MissingResponse { site } => {
            let Some(TypedOperation::Reserve { owner, target, .. }) = ops.get(site).copied() else {
                return Err(BridgeError::Completion);
            };
            if site != steps.len()
                || evaluation.missing != Some(raw::MissingBoundary { owner, target })
                || used != responses.len()
            {
                return Err(BridgeError::Completion);
            }
            let before = store.snapshot()?;
            if store.try_reserve(owner, target, None)
                != Err(typed::Error::Store(dynamic::Error::MissingResponse))
                || store.snapshot()? != before
            {
                return Err(BridgeError::Completion);
            }
        }
    }
    if used != evaluation.allocations_consumed
        || responses.len().checked_sub(used) != Some(evaluation.unused_allocations)
    {
        return Err(BridgeError::Completion);
    }
    Ok(steps)
}

pub fn evaluate_typed(
    tier: HeapMapTier,
    catalog: &[CollectionType],
    roles: &[ResultRole],
    ops: &[TypedOperation],
    responses: &[ReserveResponse],
) -> Result<TypedEvaluation, BridgeError> {
    if tier_slots(tier) == 0 {
        return Err(BridgeError::Raw(dynamic::Error::OutsideProfile));
    }
    let lowered = lower(catalog, roles, ops)?;
    let raw = raw::evaluate_tier(tier, &lowered, responses)?;
    let steps = validate_typed_projection(tier, catalog, roles, ops, responses, &raw)?;
    Ok(TypedEvaluation { raw, steps })
}
pub fn evaluate_sites(
    tier: HeapMapTier,
    catalog: &[CollectionType],
    roles: &[ResultRole],
    sites: &[graph::Site],
    responses: &[ReserveResponse],
) -> Result<TypedEvaluation, BridgeError> {
    let ops = operations_from_sites(catalog, sites)?;
    evaluate_typed(tier, catalog, roles, &ops, responses)
}

/// Preserve the existing exact raw 24-byte layout/event/identity comparison.
/// Typed replay has checked every canonical value and stale initialized
/// lane; byte equality binds those observations to the decoded image.
pub fn compare_typed_machine(
    expected: &TypedEvaluation,
    actual: &rable_x86_model::HeapMapModelRun,
) -> Result<(), BridgeError> {
    heap_map_comparison::compare_machine_tier(expected.raw.tier(), &expected.raw, actual)
        .map_err(BridgeError::Machine)
}
