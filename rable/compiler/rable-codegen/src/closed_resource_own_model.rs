//! Test-only finite resource evidence using the original independent
//! checkers. Only the two accepted fixed source proofs can select a route.
//! No external path, object, ELF, allocation schedule or process is accepted.
use super::*;
use crate::o0::{
    mixed_companion_reloc as companion, mixed_own_validate::compare_all_fixed_histories,
    mixed_resource_reloc as caller, resource_reloc as record,
};
use rable_logic::canonical_resource::VerifiedCanonicalResource;
use rable_semantics::CanonicalMixedResourceRun;
use std::os::unix::fs::PermissionsExt;

fn directory() -> Result<tempfile::TempDir, String> {
    tempfile::Builder::new()
        .permissions(fs::Permissions::from_mode(0o700))
        .tempdir()
        .map_err(|why| why.to_string())
}

#[derive(Debug)]
pub(crate) struct FixedRecordModel<'g, 'p, 'v> {
    candidate: record::Candidate<'g, 'p, 'v>,
    bytes: Vec<u8>,
    histories: Vec<(Vec<ResourceFixtureAllocation>, check::CheckedHistory)>,
}
impl<'g, 'p, 'v> FixedRecordModel<'g, 'p, 'v> {
    pub(crate) fn build(graph: &'g PreparedBoundedResourceGraph<'p, 'v>) -> Result<Self, String> {
        let exact =
            rp::lower_source(&rable_syntax::parse(JOURNAL).map_err(|why| format!("{why:?}"))?)
                .map_err(|why| format!("{why:?}"))?;
        if graph.prepared_plan().verified_plan().plan().source() != &exact
            || graph.entry_bound().positive_reserve_sites != 3
        {
            return Err("own O0 fixed record route differs from accepted original".into());
        }
        let candidate = record::Candidate::build(graph)?;
        candidate.check(graph)?;
        let runtime = buffer_link::compile_buffer_runtime(false, false)?;
        candidate.validate_fixed_runtime(&runtime)?;
        let directory = directory()?;
        let output = directory.path().join("model-only-own-o0-record");
        link_parts(candidate.object(), Some(&runtime), None, &output)?;
        let (original, bytes) = retain_graph_image(directory, &output)?;
        let fixture = PreparedGraphFixture {
            graph,
            bytes,
            entry: u16::try_from(graph.entry()).map_err(|why| why.to_string())?,
            frames: candidate.frames().to_vec(),
        };
        let mut histories = vec![];
        for mask in 0..8 {
            let schedule = (0..3)
                .rev()
                .map(|bit| {
                    if mask & (1usize << bit) == 0 {
                        ResourceFixtureAllocation::Denied
                    } else {
                        ResourceFixtureAllocation::Available
                    }
                })
                .collect::<Vec<_>>();
            original.check(&fixture.bytes)?;
            candidate.bind_linked_image(&fixture.bytes)?;
            let evidence = check::check_history(&fixture, &schedule)?;
            original.check(&fixture.bytes)?;
            candidate.bind_linked_image(&fixture.bytes)?;
            histories.push((schedule, evidence));
        }
        let artifact = Self {
            candidate,
            bytes: fixture.bytes,
            histories,
        };
        original.check(artifact.bytes())?;
        artifact.check_binding(graph)?;
        if artifact.summary() != (8, [20, 21, 22, 42].into(), 274, 14, 12, 14) {
            return Err("own O0 fixed record full evidence differs".into());
        }
        // The original file is never returned, nor made executable.
        Ok(artifact)
    }
    pub(crate) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(crate) fn check_binding(
        &self,
        graph: &PreparedBoundedResourceGraph<'_, '_>,
    ) -> Result<(), String> {
        self.candidate.check(graph)?;
        self.candidate.bind_linked_image(&self.bytes)
    }
    pub(crate) fn summary(&self) -> (usize, BTreeSet<u8>, usize, usize, usize, usize) {
        let mut exits = BTreeSet::new();
        let (mut events, mut consumed, mut retired, mut accepted) = (0, 0, 0, 0);
        for (schedule, history) in &self.histories {
            // Complete schedule inventory is retained, including unused choices.
            assert_eq!(schedule.len(), 3);
            exits.insert(history.result);
            events += history.events.len();
            consumed += history.consumed;
            retired += history.retired.len();
            accepted += history.accepted.len();
        }
        (
            self.histories.len(),
            exits,
            events,
            consumed,
            retired,
            accepted,
        )
    }
}

#[derive(Debug)]
pub(crate) struct FixedMixedModel<'r, 'p, 'g> {
    caller: caller::Candidate<'r, 'p, 'g>,
    companion: companion::Candidate<'p, 'g>,
    bytes: Vec<u8>,
    histories: Vec<CanonicalMixedResourceRun>,
}
impl<'r, 'p, 'g> FixedMixedModel<'r, 'p, 'g> {
    pub(crate) fn build(proof: &'r VerifiedCanonicalResource<'p, 'g>) -> Result<Self, String> {
        if proof.graph().source() != crate::canonical_mixed_native::MIXED_SOURCE {
            return Err("own O0 fixed mixed route differs from accepted original".into());
        }
        let roles = ex::lower_canonical(proof.graph()).map_err(|why| format!("{why:?}"))?;
        let site = crate::closed_resource_fixture::fixed_pure_site(
            roles
                .frame(roles.entry())
                .ok_or("fixed mixed entry missing")?,
        )?
        .site;
        let companion = companion::Candidate::build(proof.pure(), site)?;
        let caller = caller::Candidate::build(proof, &companion)?;
        let runtime = buffer_link::compile_buffer_runtime(false, false)?;
        caller.validate_fixed_runtime(&runtime)?;
        let directory = directory()?;
        let output = directory.path().join("model-only-own-o0-mixed");
        link_parts_inner(
            caller.object(),
            Some(&runtime),
            None,
            Some(companion.object()),
            &output,
        )?;
        let (original, bytes) = retain_graph_image(directory, &output)?;
        original.check(&bytes)?;
        caller.bind_linked_image(proof, &companion, &bytes)?;
        let histories = compare_all_fixed_histories(proof, &companion, &bytes, caller.plan())?;
        let artifact = Self {
            caller,
            companion,
            bytes,
            histories,
        };
        original.check(artifact.bytes())?;
        artifact.check_binding(proof)?;
        if artifact.histories().len() != 3 {
            return Err("own O0 fixed mixed complete and prefix evidence differs".into());
        }
        Ok(artifact)
    }
    pub(crate) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(crate) fn histories(&self) -> &[CanonicalMixedResourceRun] {
        &self.histories
    }
    pub(crate) fn check_binding(
        &self,
        proof: &VerifiedCanonicalResource<'_, '_>,
    ) -> Result<(), String> {
        self.caller.check(proof, &self.companion)?;
        self.caller
            .bind_linked_image(proof, &self.companion, &self.bytes)
    }
}
