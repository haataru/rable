//! Original one-frame Mixed model-only Build policy, data only.
//! No publication, executable authority, raw image, path or host process.
use super::{
    OwnO0Error, OwnO0OriginalSingleTypedSequenceModelArtifact,
    OwnO0OriginalTypedSequenceModelReport, Route, VerifiedSequenceModule,
};
use rable_semantics::{
    ElfObservation, ResourceFixtureAllocation as A, ResourceFixtureSnapshot as Snapshot,
    TypedMutationBoundary as Boundary, TypedMutationExitKind as Kind,
    TypedMutationExitOperation as Operation, TypedMutationFixtureFrame as Frame,
    TypedMutationMarkerOutcome as Outcome, TypedMutationObservation as Observation,
    TypedMutationPrimitive as Primitive, TypedMutationPrimitiveObservation as Event,
    TypedMutationSite as Site, TypedSampleOwnerBinding as Owner,
};
use std::collections::BTreeSet;

type R<T> = Result<T, OwnO0Error>;
pub(in crate::o0) type Replay<'a> = dyn Fn() -> R<MixedData> + 'a;
fn rejected(reason: &str) -> OwnO0Error {
    OwnO0Error::BindingRejected(format!("single Mixed Build data: {reason}"))
}

/// Aggregate observation counts, not a proof of arbitrary programs or of
/// physical allocation histories. Counts include complete shorter histories.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct OwnO0SingleMixedWitnessCounts {
    pub pop_some: usize,
    pub pop_none: usize,
    pub replace_some: usize,
    pub replace_none: usize,
    pub old_payload_bytes: usize,
    pub unchanged_peer_snapshots: usize,
    pub retired_owners: usize,
}

// Internal exact witnessed source site, owner, old value, post-allocation and
// peer state. These actual witnesses stay private inside the scoped data.
#[derive(Clone, Debug, Eq, PartialEq)]
struct MutationWitness {
    block: u16,
    kind: Kind,
    owner: Owner,
    old: Option<Vec<u8>>,
    before: Snapshot,
    after: Snapshot,
    peers: Vec<Snapshot>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
struct CompleteWitness {
    elf: ElfObservation,
    consumed: usize,
    unused: usize,
    retired: Vec<u64>,
    mutations: Vec<MutationWitness>,
}
type History = (Vec<A>, Result<CompleteWitness, String>);
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::o0) struct MixedData {
    histories: Vec<History>,
    growth: usize,
    counts: (usize, usize, usize),
    statuses: BTreeSet<u8>,
    normal: u8,
    witnesses: OwnO0SingleMixedWitnessCounts,
}

fn find_owner(live: &[Snapshot], id: u64) -> R<&Snapshot> {
    let mut same = live.iter().filter(|s| s.id == id);
    let selected = same
        .next()
        .ok_or_else(|| rejected("selected owner backing absent"))?;
    if same.next().is_some() {
        return Err(rejected("selected owner backing duplicate"));
    }
    Ok(selected)
}
fn peers(live: &[Snapshot], id: u64) -> Vec<Snapshot> {
    live.iter().filter(|s| s.id != id).cloned().collect()
}

// Decode a completed mutation boundary against the preceding owner snapshot.
// This is an extra source-role/actual-state witness after the independent
// original proof/source/byte/CPU comparator; it does not replace that gate.
fn mutation(
    frame: &Frame,
    before: &Boundary,
    after: &Boundary,
    events: &[Event],
) -> R<MutationWitness> {
    let Site::Exit { block, kind } = after.site.site else {
        return Err(rejected("mutation witness is not an exit"));
    };
    let mut sites = frame.exits.iter().filter(|s| {
        s.block == block
            && matches!(
                (s.operation, kind),
                (Operation::Pop, Kind::Pop) | (Operation::Replace { .. }, Kind::Replace)
            )
    });
    let site = sites
        .next()
        .ok_or_else(|| rejected("source mutation site absent"))?;
    if sites.next().is_some()
        || !frame.markers.contains(&after.site)
        || before.owners != after.owners
    {
        return Err(rejected("source mutation marker or owner identity differs"));
    }
    let mut bindings = before
        .owners
        .iter()
        .filter(|o| o.local == site.owner && o.shape == site.shape && o.stride == site.stride);
    let owner = *bindings
        .next()
        .ok_or_else(|| rejected("selected source owner absent"))?;
    if bindings.next().is_some() {
        return Err(rejected("selected source owner duplicate"));
    }
    let prior = find_owner(&before.live, owner.id)?;
    let next = find_owner(&after.live, owner.id)?;
    let peer = peers(&before.live, owner.id);
    if peer != peers(&after.live, owner.id) || prior.capacity != next.capacity {
        return Err(rejected("peer backing or selected capacity differs"));
    }
    let width = usize::from(owner.stride);
    let len = prior.bytes.len();
    if width == 0 || !len.is_multiple_of(width) {
        return Err(rejected("source mutation element extent differs"));
    }
    let start = match site.operation {
        Operation::Pop => len.checked_sub(width),
        Operation::Replace { index, .. } => {
            if index < (len / width) as u64 {
                usize::try_from(index)
                    .ok()
                    .and_then(|i| i.checked_mul(width))
            } else {
                None
            }
        }
    };
    // Independent event group inventory. The original source comparator also
    // verifies every intermediate full backing byte and ABI argument.
    if events.iter().any(|e| {
        e.owner_id != owner.id
            || e.site.owner != site.owner
            || e.site.site != after.site.site
            || e.owners_before != before.owners
            || peers(&e.before, owner.id) != peer
            || peers(&e.after, owner.id) != peer
    }) {
        return Err(rejected(
            "mutation primitive selected owner or peer differs",
        ));
    }
    let mut expected = vec![Primitive::Cap, Primitive::Len];
    let old = if let Some(start) = start {
        let end = start
            .checked_add(width)
            .ok_or_else(|| rejected("source mutation range overflow"))?;
        let payload = prior
            .bytes
            .get(start..end)
            .ok_or_else(|| rejected("source old value range absent"))?;
        let mut fresh = after
            .copies
            .iter()
            .filter(|c| c.freshly_written.iter().any(|f| *f));
        let dest = fresh
            .next()
            .ok_or_else(|| rejected("source old payload destination absent"))?;
        if fresh.next().is_some()
            || dest.local != site.dest
            || dest.shape != site.shape
            || dest.bytes.as_slice() != payload
            || dest.freshly_written.len() != width
            || !dest.freshly_written.iter().all(|f| *f)
            || after.site.outcome != Outcome::Some
        {
            return Err(rejected("source old payload or destination differs"));
        }
        expected.extend(std::iter::repeat_n(Primitive::Read, width));
        let read = events
            .get(2..2 + width)
            .ok_or_else(|| rejected("old value read extent absent"))?;
        if read.iter().enumerate().any(|(i, e)| {
            e.argument != Some((start + i) as u64) || e.result != i64::from(payload[i])
        }) {
            return Err(rejected("old value read bytes differ"));
        }
        match site.operation {
            Operation::Pop => {
                expected.push(Primitive::TruncateTail);
                if next.bytes != prior.bytes[..start]
                    || !events.get(2 + width).is_some_and(|e| {
                        e.argument == Some(len as u64)
                            && e.second_argument == Some(width as u64)
                            && e.result == 0
                    })
                {
                    return Err(rejected("exact tail truncation differs"));
                }
            }
            Operation::Replace { range, .. } => {
                if range != Some((start as u64, end as u64))
                    || next.bytes.len() != len
                    || next.bytes[..start] != prior.bytes[..start]
                    || next.bytes[end..] != prior.bytes[end..]
                {
                    return Err(rejected("exact replacement range or adjacent bytes differ"));
                }
                expected.extend(std::iter::repeat_n(Primitive::Write, width));
                let written = events
                    .get(2 + width..2 + 2 * width)
                    .ok_or_else(|| rejected("replacement write extent absent"))?;
                if written.iter().enumerate().any(|(i, e)| {
                    e.argument != Some((start + i) as u64)
                        || e.second_argument != Some(u64::from(next.bytes[start + i]))
                        || e.result != 0
                }) {
                    return Err(rejected("replacement write bytes differ"));
                }
            }
        }
        expected.extend([Primitive::Len, Primitive::Cap]);
        Some(payload.to_vec())
    } else {
        if after.site.outcome != Outcome::None
            || prior != next
            || after
                .copies
                .iter()
                .any(|c| c.freshly_written.iter().any(|f| *f))
        {
            return Err(rejected("None mutation wrote owner or copy"));
        }
        None
    };
    if events.iter().map(|e| e.site.primitive).ne(expected) {
        return Err(rejected("source mutation primitive chronology differs"));
    }
    Ok(MutationWitness {
        block,
        kind,
        owner,
        old,
        before: prior.clone(),
        after: next.clone(),
        peers: peer,
    })
}

type ActualRows = [(Vec<A>, Result<Observation, String>)];

#[cfg(test)]
pub(crate) fn check_mixed_witness_projection(
    k: usize,
    frame: &Frame,
    observations: &ActualRows,
) -> R<()> {
    collect(k, frame, observations).map(|_| ())
}

pub(in crate::o0) fn collect(k: usize, frame: &Frame, observations: &ActualRows) -> R<MixedData> {
    if k > 3
        || frame.profile != rable_semantics::TypedMutationProfile::Mixed
        || usize::from(frame.max_growth_responses) != k
        || observations.len() != (1usize << (k + 1)) - 1
    {
        return Err(rejected(
            "original Mixed history or descriptor extent differs",
        ));
    }
    let mut histories = Vec::new();
    let mut seen = BTreeSet::new();
    let mut statuses = BTreeSet::new();
    let mut normal = None;
    let mut counts = (0, 0, 0);
    let mut witnesses = OwnO0SingleMixedWitnessCounts::default();
    for (schedule, actual) in observations {
        if schedule.len() > k {
            return Err(rejected("allocation schedule exceeds sealed extent"));
        }
        let mask = schedule
            .iter()
            .fold(0usize, |n, &a| 2 * n + usize::from(a == A::Available));
        if !seen.insert((schedule.len(), mask)) {
            return Err(rejected("duplicate allocation schedule"));
        }
        let actual = match actual {
            Err(why) => {
                if schedule.len() == k
                    || !crate::typed_mutation_compare::is_exhausted_diagnostic(why)
                {
                    return Err(rejected("original Mixed incomplete diagnostic differs"));
                }
                counts.2 += 1;
                histories.push((schedule.clone(), Err(why.clone())));
                continue;
            }
            Ok(actual) => actual,
        };
        if actual.elf.exit_arg != u64::from(actual.elf.exit)
            || actual.elf.instructions == 0
            || schedule.len().checked_sub(actual.allocations_consumed)
                != Some(actual.unused_allocations)
        {
            return Err(rejected(
                "original Mixed full exit or allocation extent differs",
            ));
        }
        if schedule.len() == k {
            counts.0 += 1;
            statuses.insert(actual.elf.exit);
            if schedule.iter().all(|&a| a == A::Available)
                && normal.replace(actual.elf.exit).is_some()
            {
                return Err(rejected("all-available history not unique"));
            }
        } else {
            counts.1 += 1;
        }
        let mut mutations = Vec::new();
        let mut previous: Option<&Boundary> = None;
        let mut begin = 0;
        for boundary in &actual.boundaries {
            let group = actual
                .events
                .get(begin..boundary.primitive_count)
                .ok_or_else(|| rejected("mutation primitive boundary extent differs"))?;
            if matches!(boundary.site.site, Site::Exit { .. }) {
                let before = previous
                    .ok_or_else(|| rejected("source mutation prior owner boundary absent"))?;
                let witness = mutation(frame, before, boundary, group)?;
                match (witness.kind, witness.old.is_some()) {
                    (Kind::Pop, true) => witnesses.pop_some += 1,
                    (Kind::Pop, false) => witnesses.pop_none += 1,
                    (Kind::Replace, true) => witnesses.replace_some += 1,
                    (Kind::Replace, false) => witnesses.replace_none += 1,
                };
                witnesses.old_payload_bytes += witness.old.as_ref().map_or(0, Vec::len);
                witnesses.unchanged_peer_snapshots += witness.peers.len();
                mutations.push(witness);
            }
            begin = boundary.primitive_count;
            previous = Some(boundary);
        }
        if begin != actual.events.len()
            || !previous.is_some_and(|b| b.live.is_empty() && b.owners.is_empty())
        {
            return Err(rejected(
                "original Mixed terminal live or primitive extent differs",
            ));
        }
        witnesses.retired_owners += actual.retired.len();
        histories.push((
            schedule.clone(),
            Ok(CompleteWitness {
                elf: actual.elf.clone(),
                consumed: actual.allocations_consumed,
                unused: actual.unused_allocations,
                retired: actual.retired.clone(),
                mutations,
            }),
        ));
    }
    if counts.0 != 1usize << k || counts.1 + counts.2 != (1usize << k) - 1 {
        return Err(rejected("original Mixed exact coverage differs"));
    }
    Ok(MixedData {
        histories,
        growth: k,
        counts,
        statuses,
        normal: normal.ok_or_else(|| rejected("all-available completed history absent"))?,
        witnesses,
    })
}

fn match_report(report: &OwnO0OriginalTypedSequenceModelReport<'_>, data: &MixedData) -> R<()> {
    if report.route() != Route::SingleMixed
        || report.max_growth_responses() != data.growth
        || report.history_counts() != data.counts
        || report.modeled_normal_status() != data.normal
        || report.checked_full_statuses() != &data.statuses
    {
        return Err(rejected("original Mixed report differs"));
    }
    Ok(())
}

/// Report for the separate explicit original Mixed Build. These values are
/// model observations, not results from a physical process or allocation trace.
#[cfg(feature = "own-o0-single-mixed-build")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OwnO0SingleMixedBuildReport {
    pub modeled_full_histories: usize,
    pub modeled_short_complete: usize,
    pub modeled_short_incomplete: usize,
    pub max_growth_responses: usize,
    pub modeled_normal_status: u8,
    pub witnesses: OwnO0SingleMixedWitnessCounts,
}
#[cfg(feature = "own-o0-single-mixed-build")]
impl MixedData {
    pub(in crate::o0) fn build_report(&self) -> OwnO0SingleMixedBuildReport {
        OwnO0SingleMixedBuildReport {
            modeled_full_histories: self.counts.0,
            modeled_short_complete: self.counts.1,
            modeled_short_incomplete: self.counts.2,
            max_growth_responses: self.growth,
            modeled_normal_status: self.normal,
            witnesses: self.witnesses,
        }
    }
}

/// Opaque evidence for the original model-only policy on exactly one scoped
/// Mixed artifact. It is not a Build authority, executable or conversion of
/// data captured to a file. Complete and shorter observations and witness
/// payloads stay private. No claim about physical allocator traces follows.
pub struct OwnO0SingleMixedBuildData<'p, 'a> {
    report: &'a OwnO0OriginalTypedSequenceModelReport<'p>,
    replay: &'a Replay<'a>,
    data: MixedData,
}
impl OwnO0SingleMixedBuildData<'_, '_> {
    pub fn history_counts(&self) -> (usize, usize, usize) {
        self.data.counts
    }
    pub fn modeled_normal_status(&self) -> u8 {
        self.data.normal
    }
    pub fn witness_counts(&self) -> OwnO0SingleMixedWitnessCounts {
        self.data.witnesses
    }
    pub fn check_binding(&self, proof: &VerifiedSequenceModule, route: Route) -> R<()> {
        self.report.check_proof_identity(proof, route)?;
        let fresh = (self.replay)()?;
        match_report(self.report, &fresh)?;
        if fresh != self.data {
            return Err(rejected("fresh exact Mixed witnesses differ"));
        }
        Ok(())
    }
}
impl<'p> OwnO0OriginalSingleTypedSequenceModelArtifact<'p, '_> {
    /// Check only the original one-frame Mixed model-only Build policy's
    /// data prerequisites. Other routes still require their own original
    /// controlled-native prerequisite and may not use this report.
    pub fn mixed_build_data<'a>(
        &'a self,
        proof: &VerifiedSequenceModule,
        route: Route,
    ) -> R<OwnO0SingleMixedBuildData<'p, 'a>> {
        self.report.check_proof_identity(proof, route)?;
        if route != Route::SingleMixed {
            return Err(OwnO0Error::RouteRejected(
                "original single Mixed model-only Build data requires both stored operations"
                    .into(),
            ));
        }
        let replay = self
            .access
            .mixed_build_data
            .ok_or_else(|| rejected("selected original Mixed producer missing"))?;
        let data = replay()?;
        match_report(&self.report, &data)?;
        Ok(OwnO0SingleMixedBuildData {
            report: &self.report,
            replay,
            data,
        })
    }
}
