//! Independent comparison of actual captured heap-map records against the
//! expected semantic/footprint trace. The wire records contain observations,
//! not evidence by themselves; only a separate decoder can authenticate them.
use crate::{
    dynamic_map_reference::Snapshot,
    heap_map_reference::{
        Completion, Evaluation, Event, HeapMapTier, Operation, Outcome, SLOT_BYTES, mappings_tier,
    },
};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Kind {
    Create,
    Reserve,
    Put,
    Get,
    Remove,
    Drop,
    Move,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObservedMapping {
    pub base: u64,
    pub bytes: Vec<u8>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ObservedTable {
    pub token: u64,
    pub base: u64,
    pub capacity_bytes: u64,
    pub initialized_bytes: u64,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ObservedEvent {
    Allocate { bytes: u64, base: Option<u64> },
    Release { base: u64, bytes: u64 },
    Access { address: u64, byte: u8, write: bool },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObservedStep {
    pub site: u32,
    pub kind: Kind,
    pub args: [u64; 4],
    pub result: [u64; 2],
    pub owners_before: Vec<(u16, u64)>,
    pub owners_after: Vec<(u16, u64)>,
    pub table_before: Vec<ObservedTable>,
    pub table_after: Vec<ObservedTable>,
    pub before: Vec<ObservedMapping>,
    pub after: Vec<ObservedMapping>,
    pub events: Vec<ObservedEvent>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Mismatch {
    Tier,
    Mode,
    Catalog,
    Source,
    Descriptor,
    StepCount,
    Site,
    Kind,
    Arguments,
    Result,
    OwnerBinding,
    TableBinding,
    MappingBytes,
    Event,
    FreshAllocation,
    Completion,
    AllocationConsumption,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ComparisonError {
    pub site: usize,
    pub mismatch: Mismatch,
}

pub(crate) struct Bindings {
    tier: HeapMapTier,
    /// Retired generation bindings stay here, never implying access rights.
    backings: BTreeMap<u64, (u64, u64)>,
    /// Actual runtime tokens are strictly monotonically minted, and never recycled.
    owners: BTreeMap<u64, u64>,
    last_token: u64,
}
impl Bindings {
    pub(crate) fn new(tier: HeapMapTier) -> Self {
        Self {
            tier,
            backings: BTreeMap::new(),
            owners: BTreeMap::new(),
            last_token: 0,
        }
    }
    pub(crate) fn bind_owner(&mut self, identity: u64, result: [u64; 2]) -> Result<(), Mismatch> {
        let token = result[0];
        if token <= self.last_token
            || result[1] != 0
            || self.owners.values().any(|&t| t == token)
            || self.owners.contains_key(&identity)
        {
            return Err(Mismatch::OwnerBinding);
        }
        self.owners.insert(identity, token);
        self.last_token = token;
        Ok(())
    }
    pub(crate) fn retire_owner(&mut self, identity: u64, token: u64) -> Result<(), Mismatch> {
        if self.owners.get(&identity) != Some(&token) {
            return Err(Mismatch::OwnerBinding);
        }
        self.owners.remove(&identity);
        Ok(())
    }
    pub(crate) fn token(&self, snapshot: &Snapshot, place: usize) -> Result<u64, Mismatch> {
        let id = snapshot
            .owners
            .iter()
            .find(|o| o.place == place)
            .ok_or(Mismatch::OwnerBinding)?
            .identity;
        self.owners.get(&id).copied().ok_or(Mismatch::OwnerBinding)
    }
    fn base(&self, backing: u64) -> Result<u64, Mismatch> {
        self.backings
            .get(&backing)
            .map(|p| p.0)
            .ok_or(Mismatch::FreshAllocation)
    }
    fn bind(&mut self, backing: u64, base: u64, bytes: u64) -> Result<(), Mismatch> {
        let end = base.checked_add(bytes).ok_or(Mismatch::FreshAllocation)?;
        if base == 0
            || !base.is_multiple_of(8)
            || bytes == 0
            || self.backings.contains_key(&backing)
            || self
                .backings
                .values()
                .any(|&(b, n)| base < b + n && b < end)
        {
            return Err(Mismatch::FreshAllocation);
        }
        self.backings.insert(backing, (base, bytes));
        Ok(())
    }
    pub(crate) fn state(
        &self,
        snapshot: &Snapshot,
        owners: &[(u16, u64)],
        tables: &[ObservedTable],
        actual: &[ObservedMapping],
    ) -> Result<(), Mismatch> {
        let mut wanted_owners = Vec::new();
        let mut wanted_tables = Vec::new();
        for o in &snapshot.owners {
            let token = self
                .owners
                .get(&o.identity)
                .copied()
                .ok_or(Mismatch::OwnerBinding)?;
            wanted_owners.push((
                u16::try_from(o.place).map_err(|_| Mismatch::OwnerBinding)?,
                token,
            ));
            let (base, capacity_bytes) = match o.backing {
                Some(b) => *self.backings.get(&b).ok_or(Mismatch::TableBinding)?,
                None => (0, 0),
            };
            wanted_tables.push(ObservedTable {
                token,
                base,
                capacity_bytes,
                initialized_bytes: capacity_bytes,
            });
        }
        wanted_owners.sort_unstable();
        // Owner records are an exact set; duplicates cannot collapse here.
        let mut actual_owners = owners.to_vec();
        actual_owners.sort_unstable();
        if wanted_owners != actual_owners {
            return Err(Mismatch::OwnerBinding);
        }
        wanted_tables.sort_by_key(|t| t.token);
        let mut actual_tables = tables.to_vec();
        actual_tables.sort_by_key(|t| t.token);
        if wanted_tables != actual_tables {
            return Err(Mismatch::TableBinding);
        }
        let mut expected_maps = Vec::new();
        for m in mappings_tier(self.tier, snapshot).map_err(|_| Mismatch::MappingBytes)? {
            expected_maps.push(ObservedMapping {
                base: self.base(m.backing)?,
                bytes: m.bytes,
            });
        }
        expected_maps.sort_by_key(|m| m.base);
        let mut actual_maps = actual.to_vec();
        actual_maps.sort_by_key(|m| m.base);
        if expected_maps != actual_maps {
            return Err(Mismatch::MappingBytes);
        }
        Ok(())
    }
    pub(crate) fn events(
        &mut self,
        expected: &[Event],
        actual: &[ObservedEvent],
    ) -> Result<(), Mismatch> {
        let mut cursor = 0;
        for e in expected {
            match *e {
                Event::Allocate { bytes, backing } => {
                    let Some(&ObservedEvent::Allocate { bytes: b, base }) = actual.get(cursor)
                    else {
                        return Err(Mismatch::Event);
                    };
                    if b != bytes {
                        return Err(Mismatch::Event);
                    }
                    match (backing, base) {
                        (None, None) => {}
                        (Some(id), Some(base)) => self.bind(id, base, bytes)?,
                        _ => return Err(Mismatch::Event),
                    }
                    cursor += 1;
                }
                Event::Release { backing, bytes } => {
                    if actual.get(cursor)
                        != Some(&ObservedEvent::Release {
                            base: self.base(backing)?,
                            bytes,
                        })
                    {
                        return Err(Mismatch::Event);
                    }
                    cursor += 1;
                }
                Event::Lane {
                    backing,
                    offset,
                    value,
                    write,
                } => {
                    let (base, len) = *self
                        .backings
                        .get(&backing)
                        .ok_or(Mismatch::FreshAllocation)?;
                    if !offset.is_multiple_of(8)
                        || offset.checked_add(8).is_none_or(|end| end > len)
                    {
                        return Err(Mismatch::Event);
                    }
                    for (i, byte) in value.to_le_bytes().into_iter().enumerate() {
                        let address = base.checked_add(offset + i as u64).ok_or(Mismatch::Event)?;
                        if actual.get(cursor)
                            != Some(&ObservedEvent::Access {
                                address,
                                byte,
                                write,
                            })
                        {
                            return Err(Mismatch::Event);
                        }
                        cursor += 1;
                    }
                }
            }
        }
        if cursor != actual.len() {
            return Err(Mismatch::Event);
        }
        Ok(())
    }
}

/// Compare each completed operation, including the entire heap footprint and
/// exact before/after owner slots. This accepts the completed prefix only;
/// the caller must separately match the observed termination and allocation
/// consumption (especially the boundary where a short response is missing).
fn compare_records(
    expected: &Evaluation,
    observed: &[ObservedStep],
) -> Result<Bindings, ComparisonError> {
    if expected.steps.len() != observed.len() {
        return Err(ComparisonError {
            site: expected.steps.len().min(observed.len()),
            mismatch: Mismatch::StepCount,
        });
    }
    let mut b = Bindings::new(expected.tier());
    for (site, (want, got)) in expected.steps.iter().zip(observed).enumerate() {
        let fail = |mismatch| ComparisonError { site, mismatch };
        let mut check = || -> Result<(), Mismatch> {
            if usize::try_from(got.site).ok() != Some(site) {
                return Err(Mismatch::Site);
            }
            b.state(
                &want.before,
                &got.owners_before,
                &got.table_before,
                &got.before,
            )?;
            let (kind, args) = match want.operation {
                Operation::Empty { .. } => (Kind::Create, [0; 4]),
                Operation::Reserve { owner, target } => {
                    (Kind::Reserve, [b.token(&want.before, owner)?, target, 0, 0])
                }
                Operation::Put { owner, key, value } => {
                    (Kind::Put, [b.token(&want.before, owner)?, key, value, 0])
                }
                Operation::Get { owner, key } => {
                    (Kind::Get, [b.token(&want.before, owner)?, key, 0, 0])
                }
                Operation::Remove { owner, key } => {
                    (Kind::Remove, [b.token(&want.before, owner)?, key, 0, 0])
                }
                Operation::Drop { owner } => (Kind::Drop, [b.token(&want.before, owner)?, 0, 0, 0]),
                Operation::Move { source, .. } => {
                    (Kind::Move, [b.token(&want.before, source)?, 0, 0, 0])
                }
            };
            if got.kind != kind {
                return Err(Mismatch::Kind);
            }
            if got.args != args {
                return Err(Mismatch::Arguments);
            }
            match want.outcome {
                Outcome::Created { identity } => {
                    b.bind_owner(identity, got.result)?;
                }
                Outcome::Pair { status, value } => {
                    if got.result != [status, value] {
                        return Err(Mismatch::Result);
                    }
                }
                Outcome::Moved => {
                    if got.result != [args[0], 0] {
                        return Err(Mismatch::Result);
                    }
                }
                Outcome::Dropped => {
                    if got.result != [0, 0] {
                        return Err(Mismatch::Result);
                    }
                    let Operation::Drop { owner } = want.operation else {
                        return Err(Mismatch::Kind);
                    };
                    let identity = want
                        .before
                        .owners
                        .iter()
                        .find(|o| o.place == owner)
                        .ok_or(Mismatch::OwnerBinding)?
                        .identity;
                    b.retire_owner(identity, args[0])?;
                }
            }
            b.events(&want.events, &got.events)?;
            b.state(&want.after, &got.owners_after, &got.table_after, &got.after)?;
            Ok(())
        };
        check().map_err(fail)?;
    }
    Ok(b)
}

pub fn compare_completed_prefix(
    expected: &Evaluation,
    observed: &[ObservedStep],
) -> Result<(), ComparisonError> {
    compare_records(expected, observed).map(|_| ())
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObservedMissing {
    pub site: u32,
    pub args: [u64; 4],
    pub requested_bytes: u64,
    pub allocations_consumed: usize,
    pub owners: Vec<(u16, u64)>,
    pub tables: Vec<ObservedTable>,
    pub mappings: Vec<ObservedMapping>,
}

/// The exact syscall boundary at which an allocation response is missing.
/// No invented denial and no completed current operation may be accepted.
pub fn compare_missing(
    expected: &Evaluation,
    observed: &[ObservedStep],
    missing: &ObservedMissing,
) -> Result<(), ComparisonError> {
    let b = compare_records(expected, observed)?;
    let site = expected.steps.len();
    let fail = |mismatch| ComparisonError { site, mismatch };
    if expected.completion != (Completion::MissingResponse { site })
        || usize::try_from(missing.site).ok() != Some(site)
    {
        return Err(fail(Mismatch::Completion));
    }
    let boundary = expected.missing.ok_or(fail(Mismatch::Completion))?;
    let before = &expected
        .steps
        .last()
        .ok_or(fail(Mismatch::Completion))?
        .after;
    if missing.args
        != [
            b.token(before, boundary.owner).map_err(fail)?,
            boundary.target,
            0,
            0,
        ]
        || missing.requested_bytes != boundary.target * SLOT_BYTES
    {
        return Err(fail(Mismatch::Arguments));
    }
    if missing.allocations_consumed != expected.allocations_consumed
        || expected.unused_allocations != 0
    {
        return Err(fail(Mismatch::AllocationConsumption));
    }
    b.state(before, &missing.owners, &missing.tables, &missing.mappings)
        .map_err(fail)
}

pub fn compare_finished(
    expected: &Evaluation,
    observed: &[ObservedStep],
    consumed: usize,
    unused: usize,
) -> Result<(), ComparisonError> {
    compare_records(expected, observed)?;
    let site = expected.steps.len();
    if expected.completion != Completion::Finished || expected.missing.is_some() {
        return Err(ComparisonError {
            site,
            mismatch: Mismatch::Completion,
        });
    }
    if consumed != expected.allocations_consumed || unused != expected.unused_allocations {
        return Err(ComparisonError {
            site,
            mismatch: Mismatch::AllocationConsumption,
        });
    }
    Ok(())
}

pub(crate) fn wire_table(t: &rable_x86_model::HeapMapTableState) -> ObservedTable {
    ObservedTable {
        token: t.token,
        base: t.base,
        capacity_bytes: t.capacity_bytes,
        initialized_bytes: t.initialized_bytes,
    }
}
pub(crate) fn wire_mapping(m: &rable_x86_model::HeapMapMapping) -> ObservedMapping {
    ObservedMapping {
        base: m.base,
        bytes: m.bytes.clone(),
    }
}
pub(crate) fn wire_events(events: &[rable_x86_model::HeapMapEvent]) -> Vec<ObservedEvent> {
    use rable_x86_model::HeapMapEvent as E;
    events
        .iter()
        .map(|e| match *e {
            E::Allocate { bytes, base } => ObservedEvent::Allocate { bytes, base },
            E::Release { base, bytes } => ObservedEvent::Release { base, bytes },
            E::Access {
                address,
                byte,
                write,
            } => ObservedEvent::Access {
                address,
                byte,
                write,
            },
        })
        .collect()
}
fn wire_steps(
    operations: &[rable_x86_model::HeapMapOperationObservation],
) -> Result<Vec<ObservedStep>, ComparisonError> {
    use rable_x86_model::HeapMapOperation as O;
    operations
        .iter()
        .map(|o| {
            Ok(ObservedStep {
                site: o.site,
                kind: match o.kind {
                    O::Create => Kind::Create,
                    O::Reserve => Kind::Reserve,
                    O::Put => Kind::Put,
                    O::SetInsert => {
                        return Err(ComparisonError {
                            site: o.site as usize,
                            mismatch: Mismatch::Kind,
                        });
                    }
                    O::Get => Kind::Get,
                    O::Remove => Kind::Remove,
                    O::Drop => Kind::Drop,
                    O::Move => Kind::Move,
                },
                args: o.args,
                result: o.result,
                before: o.before.iter().map(wire_mapping).collect(),
                after: o.after.iter().map(wire_mapping).collect(),
                owners_before: o.owners_before.clone(),
                owners_after: o.owners_after.clone(),
                table_before: o.table_before.iter().map(wire_table).collect(),
                table_after: o.table_after.iter().map(wire_table).collect(),
                events: wire_events(&o.events),
            })
        })
        .collect()
}

/// The exact instruction observer supplies the actual map operations and the
/// typed stopping reason. The gate separately verifies captured caller PCs,
/// descriptor writes, graph proof, full root return and retained image identity.
pub fn compare_machine(
    expected: &Evaluation,
    run: &rable_x86_model::HeapMapModelRun,
) -> Result<(), ComparisonError> {
    compare_machine_tier(HeapMapTier::Slots8, expected, run)
}

/// Opt-in widened comparison, with the selected tier authenticated against
/// both the independent reference evaluation and the decoder's actual result.
pub fn compare_machine_tier(
    tier: HeapMapTier,
    expected: &Evaluation,
    run: &rable_x86_model::HeapMapModelRun,
) -> Result<(), ComparisonError> {
    use rable_x86_model::{HeapMapMode, HeapMapModelRun as Run};
    let (actual_tier, mode) = match run {
        Run::Complete(actual) => (actual.tier, actual.mode),
        Run::MissingResponse(actual) => (actual.tier, actual.mode),
    };
    if expected.tier() != tier || actual_tier != tier || mode != HeapMapMode::Map {
        return Err(ComparisonError {
            site: 0,
            mismatch: Mismatch::Tier,
        });
    }
    match run {
        Run::Complete(actual) => compare_finished(
            expected,
            &wire_steps(&actual.operations)?,
            actual.allocations_consumed,
            actual.unused_allocations,
        ),
        Run::MissingResponse(actual) => compare_missing(
            expected,
            &wire_steps(&actual.operations)?,
            &ObservedMissing {
                site: actual.site,
                args: actual.args,
                requested_bytes: actual.requested_bytes,
                allocations_consumed: actual.allocations_consumed,
                owners: actual.owners.clone(),
                tables: actual.tables.iter().map(wire_table).collect(),
                mappings: actual.mappings.iter().map(wire_mapping).collect(),
            },
        ),
    }
}
