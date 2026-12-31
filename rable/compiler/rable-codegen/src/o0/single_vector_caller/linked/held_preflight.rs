//! Original SingleOrdinary fresh held-image and initial descriptor model data.
//! Native-required policy is unchanged. No executable publication or launch.
use super::{
    Linked,
    artifact::{Evidence as GraphEvidence, collect},
};
use crate::{
    OwnO0OriginalTypedSequenceRoute as Route, classify_experimental_own_original_typed_sequence,
    o0::{
        experimental::OwnO0Error,
        single_vector_caller::held_descriptors::Descriptors,
        typed_sequence_profile_model::native_preflight::{NormalData, normal_data},
    },
};
use rable_logic::{
    PreparedTypedMachineLayout, VerifiedSequenceModule, lower_byte_sequence_graph,
    prepare_native_sequence_layout, prepare_typed_machine_layout,
};
use rable_semantics::ResourceFixtureAllocation as A;
use std::time::Duration;

type R<T> = Result<T, OwnO0Error>;
const LABEL: &str = "single ordinary held preflight";
const INPUT: &[u8] = b"";
fn reject(why: impl std::fmt::Display) -> OwnO0Error {
    OwnO0Error::BindingRejected(format!("{LABEL}: {why}"))
}
#[derive(Clone, Debug, Eq, PartialEq)]
struct Summary {
    counts: (usize, usize, usize),
    exit: u8,
    instructions: u64,
    consumed: (usize, usize),
}
#[derive(Eq, PartialEq)]
struct Evidence {
    graph: GraphEvidence,
    normal: NormalData,
    summary: Summary,
}
fn capture(
    candidate: &Linked<'_, '_>,
    descriptors: &Descriptors,
    proof: &VerifiedSequenceModule,
    plan: &PreparedTypedMachineLayout<'_>,
) -> R<Evidence> {
    if !std::ptr::eq(candidate.caller.plan, plan)
        || !std::ptr::eq(plan.graph().prepared().verified_module(), proof)
    {
        return Err(reject("original proof or prepared layout differs"));
    }
    let check = || -> R<()> {
        candidate.check().map_err(reject)?;
        descriptors.check()
    };
    check()?;
    let graph = collect(plan, candidate.descriptor(), |s| {
        check().map_err(|why| why.to_string())?;
        let row = candidate.observe(s);
        check().map_err(|why| why.to_string())?;
        row
    })
    .map_err(OwnO0Error::ModelRejected)?;
    let k = plan.max_growth_responses();
    let normal = normal_data(k, candidate.held.bytes.len(), &graph.observations, |v| {
        (&v.elf, v.allocations_consumed, v.unused_allocations)
    })?;
    let full = graph
        .observations
        .iter()
        .find(|(s, _)| s.len() == k && s.iter().all(|a| *a == A::Available))
        .and_then(|(_, v)| v.as_ref().ok())
        .ok_or_else(|| reject("normal full row absent"))?;
    let summary = Summary {
        counts: (
            graph.rows.iter().filter(|(s, _)| s.len() == k).count(),
            graph
                .rows
                .iter()
                .filter(|(s, v)| s.len() < k && v.is_some())
                .count(),
            graph
                .rows
                .iter()
                .filter(|(s, v)| s.len() < k && v.is_none())
                .count(),
        ),
        exit: full.elf.exit,
        instructions: full.elf.instructions,
        consumed: (full.allocations_consumed, full.unused_allocations),
    };
    check()?;
    Ok(Evidence {
        graph,
        normal,
        summary,
    })
}

/// Scoped initial-data evidence, not a native result or publication permit.
/// The required physical observation has not been performed.
pub struct OwnO0SingleOrdinaryHeldPreflightData<'p, 'a> {
    proof: &'p VerifiedSequenceModule,
    summary: &'a Summary,
    replay: &'a dyn Fn() -> R<()>,
}
impl OwnO0SingleOrdinaryHeldPreflightData<'_, '_> {
    pub fn route(&self) -> Route {
        Route::SingleOrdinary
    }
    pub fn history_counts(&self) -> (usize, usize, usize) {
        self.summary.counts
    }
    pub fn expected_normal_exit(&self) -> u8 {
        self.summary.exit
    }
    pub fn modeled_instruction_count(&self) -> u64 {
        self.summary.instructions
    }
    pub fn modeled_allocation_consumption(&self) -> (usize, usize) {
        self.summary.consumed
    }
    pub fn expected_stdin_contents(&self) -> &'static [u8] {
        INPUT
    }
    pub fn expected_initial_offsets(&self) -> (u64, u64, u64) {
        (0, 0, 0)
    }
    pub fn expected_output_lengths(&self) -> (u64, u64) {
        (0, 0)
    }
    pub fn legacy_deadline(&self) -> Duration {
        Duration::from_secs(5)
    }
    pub fn legacy_core_limit(&self) -> u64 {
        0
    }
    pub fn legacy_file_size_limit(&self) -> Option<u64> {
        None
    }
    pub fn check_binding(&self, proof: &VerifiedSequenceModule, route: Route) -> R<()> {
        if !std::ptr::eq(proof, self.proof) || route != Route::SingleOrdinary {
            return Err(reject("detached original proof or route"));
        }
        (self.replay)()
    }
}
/// Select only the original ordinary route, retain the same fresh read-only
/// inode and real initial descriptor fixture throughout independent replay.
pub fn with_experimental_own_single_ordinary_held_preflight<'p, T>(
    proof: &'p VerifiedSequenceModule,
    f: impl for<'a> FnOnce(&OwnO0SingleOrdinaryHeldPreflightData<'p, 'a>) -> R<T>,
) -> R<T> {
    if classify_experimental_own_original_typed_sequence(proof)
        .map_err(OwnO0Error::RouteRejected)?
        != Route::SingleOrdinary
    {
        return Err(OwnO0Error::RouteRejected(
            "original same-held ordinary precondition requires SingleOrdinary".into(),
        ));
    }
    let typed = prepare_native_sequence_layout(proof)
        .map_err(|why| OwnO0Error::RouteRejected(format!("single typed layout: {why:?}")))?;
    let graph = lower_byte_sequence_graph(&typed)
        .map_err(|why| OwnO0Error::RouteRejected(format!("single typed byte graph: {why:?}")))?;
    let plan = prepare_typed_machine_layout(&graph).map_err(|why| {
        OwnO0Error::RouteRejected(format!("single typed machine preparation: {why:?}"))
    })?;
    let candidate = Linked::new(proof, &plan).map_err(OwnO0Error::BindingRejected)?;
    let result = (|| -> R<T> {
        let descriptors = Descriptors::new(
            candidate
                .held
                .initial_mutation_descriptor_dir()
                .map_err(reject)?,
            INPUT,
            LABEL,
        )?;
        let evidence = capture(&candidate, &descriptors, proof, &plan)?;
        let replay = || {
            if capture(&candidate, &descriptors, proof, &plan)? != evidence {
                return Err(reject("fresh same-held original model evidence differs"));
            }
            Ok(())
        };
        let data = OwnO0SingleOrdinaryHeldPreflightData {
            proof,
            summary: &evidence.summary,
            replay: &replay,
        };
        data.check_binding(proof, Route::SingleOrdinary)?;
        let result = f(&data);
        data.check_binding(proof, Route::SingleOrdinary)?;
        descriptors.finish()?;
        result
    })();
    candidate.check().map_err(reject)?;
    let closed = candidate.held.readback_and_close().map_err(reject)?;
    if closed.bytes != closed.readback {
        return Err(reject("final ordinary held readback differs"));
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::verify_sequence_module;
    use rable_mir::owned_sequence;
    use std::{
        fs,
        io::{Seek, SeekFrom},
        os::unix::fs::FileExt,
    };
    const SCALAR: &str =
        include_str!("../../../../../../examples/closed-typed-sequence/signed-scalar.rb");
    fn proof(s: &str) -> VerifiedSequenceModule {
        verify_sequence_module(
            &owned_sequence::lower_module(&rable_syntax::parse(s).unwrap()).unwrap(),
        )
        .unwrap()
    }
    #[test]
    fn exact_ordinary_descriptor_and_same_held_negative_controls_no_launch() {
        let p = proof(SCALAR);
        let detached = proof(SCALAR);
        let layout = prepare_native_sequence_layout(&p).unwrap();
        let graph = lower_byte_sequence_graph(&layout).unwrap();
        let plan = prepare_typed_machine_layout(&graph).unwrap();
        let candidate = Linked::new(&p, &plan).unwrap();
        let fixture = Descriptors::new(
            candidate.held.initial_mutation_descriptor_dir().unwrap(),
            INPUT,
            LABEL,
        )
        .unwrap();
        let original = capture(&candidate, &fixture, &p, &plan).unwrap();
        assert_eq!(original.summary.counts, (4, 1, 2));
        assert!(capture(&candidate, &fixture, &detached, &plan).is_err());
        let mut input = &fixture.files[0];
        input.seek(SeekFrom::Start(1)).unwrap();
        assert!(capture(&candidate, &fixture, &p, &plan).is_err());
        input.seek(SeekFrom::Start(0)).unwrap();
        input.write_all_at(b"X", 0).unwrap();
        assert!(capture(&candidate, &fixture, &p, &plan).is_err());
        input.set_len(0).unwrap();
        fixture.files[2].write_all_at(b"X", 0).unwrap();
        assert!(capture(&candidate, &fixture, &p, &plan).is_err());
        fixture.files[2].set_len(0).unwrap();
        let path = fixture.directory.path().join("stdin");
        let alias = fixture.directory.path().join("alias");
        fs::hard_link(&path, &alias).unwrap();
        assert!(capture(&candidate, &fixture, &p, &plan).is_err());
        fs::remove_file(&alias).unwrap();
        fs::rename(&path, &alias).unwrap();
        use std::os::unix::fs::OpenOptionsExt;
        fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .mode(0o600)
            .open(&path)
            .unwrap();
        assert!(capture(&candidate, &fixture, &p, &plan).is_err());
        fs::remove_file(&path).unwrap();
        fs::rename(&alias, &path).unwrap();
        assert!(capture(&candidate, &fixture, &p, &plan).unwrap() == original);
        candidate.rejection_controls();
        fixture.finish().unwrap();
        candidate.finish().unwrap();
    }
    #[test]
    fn exact_ordinary_equal_exit_distinct_source_and_actual_observations_no_launch() {
        let p = proof(SCALAR);
        let changed = SCALAR.replace("-12345", "-12344");
        assert_ne!(changed, SCALAR);
        let peer = proof(&changed);
        let record = |p: &VerifiedSequenceModule| {
            let layout = prepare_native_sequence_layout(p).unwrap();
            let graph = lower_byte_sequence_graph(&layout).unwrap();
            let plan = prepare_typed_machine_layout(&graph).unwrap();
            let candidate = Linked::new(p, &plan).unwrap();
            let fixture = Descriptors::new(
                candidate.held.initial_mutation_descriptor_dir().unwrap(),
                INPUT,
                LABEL,
            )
            .unwrap();
            let evidence = capture(&candidate, &fixture, p, &plan).unwrap();
            fixture.finish().unwrap();
            candidate.check().unwrap();
            let closed = candidate.held.readback_and_close().unwrap();
            assert_eq!(closed.bytes, closed.readback);
            (evidence, closed.bytes)
        };
        let (a, ab) = record(&p);
        let (b, bb) = record(&peer);
        assert_eq!(a.summary.exit, 73);
        assert_eq!(b.summary.exit, 73);
        assert_ne!(ab, bb);
        assert_ne!(a.graph, b.graph);
    }
}
