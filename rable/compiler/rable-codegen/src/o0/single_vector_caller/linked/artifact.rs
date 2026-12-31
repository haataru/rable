//! Private immutable model-data for the original one-frame ordinary Vector.
//! Retain the actual generated caller, object, runtime and closed held ELF.
//! Replay is read-only: no new emission, compilation or linkage.
use super::{Catalog, Linked, bind, err};
use crate::o0::{
    experimental::OwnO0Error, reloc_object::RelocObject, single_vector_caller::SingleVectorCaller,
    typed_vector_runtime_binding::RuntimeCorrespondence,
};
use rable_logic::{PreparedTypedMachineLayout, VerifiedSequenceModule};
use rable_semantics::{
    ResourceFixtureAllocation as A, TypedGraphFixtureFrame, TypedGraphFixtureObservation,
};

type R<T> = Result<T, String>;
type ModelResult<T> = Result<T, OwnO0Error>;
pub(in crate::o0) type Rows = Vec<(Vec<A>, Option<(u8, usize)>)>;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Evidence {
    pub(super) rows: Rows,
    pub(super) observations: Vec<(Vec<A>, R<TypedGraphFixtureObservation>)>,
}

pub(super) fn collect(
    plan: &PreparedTypedMachineLayout<'_>,
    frame: &TypedGraphFixtureFrame,
    mut observe: impl FnMut(&[A]) -> R<TypedGraphFixtureObservation>,
) -> R<Evidence> {
    use crate::typed_graph_compare::{compare_all, compare_short};
    let k = plan.max_growth_responses();
    if k > 3 {
        return Err(err("ordinary artifact history bound differs"));
    }
    let mut observations = Vec::new();
    let mut capture = |schedule: &[A]| {
        let actual = observe(schedule);
        observations.push((schedule.to_vec(), actual.clone()));
        actual
    };
    let mut rows = compare_all(plan, frame, &mut capture)?
        .into_iter()
        .map(|fact| (fact.schedule, Some((fact.status, fact.consumed))))
        .collect::<Rows>();
    for n in 0..k {
        for mask in 0..(1usize << n) {
            let schedule = (0..n)
                .map(|i| {
                    if mask & (1 << i) == 0 {
                        A::Denied
                    } else {
                        A::Available
                    }
                })
                .collect::<Vec<_>>();
            let outcome = compare_short(plan, frame, &schedule, &mut capture)?
                .map(|fact| (fact.status, fact.consumed));
            rows.push((schedule, outcome));
        }
    }
    // Preserve the full actual observations and precise incomplete errors,
    // not merely equal-looking final statuses or trace counts.
    if rows.len() != (1usize << (k + 1)) - 1
        || rows.len() != observations.len()
        || rows
            .iter()
            .zip(&observations)
            .any(|((schedule, row), (seen, actual))| {
                schedule != seen
                    || match (row, actual) {
                        (Some((status, consumed)), Ok(actual)) => {
                            u64::from(*status) != actual.elf.exit_arg
                                || *consumed != actual.allocations_consumed
                                || schedule.len().checked_sub(*consumed)
                                    != Some(actual.unused_allocations)
                        }
                        (None, Err(why)) => {
                            schedule.len() == k
                                || !crate::composed_typed_compare::is_exhausted_diagnostic(why)
                        }
                        _ => true,
                    }
            })
    {
        return Err(err("ordinary artifact exact replay history differs"));
    }
    Ok(Evidence { rows, observations })
}

// No accessor for bytes, caller or runtime. The original source and prepared
// plan are borrowed, and their identity is checked before observing any byte.
struct Artifact<'a, 'g> {
    caller: SingleVectorCaller<'a, 'g>,
    object: RelocObject,
    catalog: Catalog,
    runtime: Box<[u8]>,
    original_runtime: Box<[u8]>,
    bytes: Box<[u8]>,
    readback: Box<[u8]>,
    facts: RuntimeCorrespondence,
    report: Evidence,
    report_seal: Evidence,
}
impl Artifact<'_, '_> {
    fn check_image(
        &self,
        proof: &VerifiedSequenceModule,
        plan: &PreparedTypedMachineLayout<'_>,
    ) -> R<()> {
        if !std::ptr::eq(self.caller.plan, plan)
            || !std::ptr::eq(plan.graph().prepared().verified_module(), proof)
            || plan.capacity_limit() != crate::typed_graph_common::CAP
            || self.bytes.is_empty()
            || self.bytes != self.readback
            || self.runtime != self.original_runtime
            || self.report != self.report_seal
        {
            return Err(err(
                "original ordinary artifact proof, image, runtime or full evidence differs",
            ));
        }
        self.object
            .check_binding(self.catalog.view(self.caller.text()))?;
        if bind(&self.caller, &self.runtime, &self.bytes)? != self.facts {
            return Err(err("original ordinary artifact runtime facts differ"));
        }
        Ok(())
    }
    fn check_replay(
        &self,
        proof: &VerifiedSequenceModule,
        plan: &PreparedTypedMachineLayout<'_>,
    ) -> ModelResult<()> {
        self.check_image(proof, plan)
            .map_err(OwnO0Error::BindingRejected)?;
        let evidence = collect(plan, self.caller.descriptor(), |schedule| {
            crate::typed_graph_common::observe_held(
                &self.bytes,
                self.caller.descriptor(),
                schedule,
                || self.check_image(proof, plan),
                || self.check_image(proof, plan),
            )
        })
        .map_err(OwnO0Error::ModelRejected)?;
        if evidence != self.report {
            return Err(OwnO0Error::BindingRejected(err(
                "ordinary artifact independent same-byte replay differs",
            )));
        }
        self.check_image(proof, plan)
            .map_err(OwnO0Error::BindingRejected)?;
        Ok(())
    }
}

#[cfg(feature = "own-o0-single-typed-sequence-native-preflight")]
impl Artifact<'_, '_> {
    fn preflight(
        &self,
        proof: &VerifiedSequenceModule,
        plan: &PreparedTypedMachineLayout<'_>,
    ) -> ModelResult<crate::o0::typed_sequence_profile_model::native_preflight::NormalData> {
        self.check_replay(proof, plan)?;
        crate::o0::typed_sequence_profile_model::native_preflight::normal_data(
            plan.max_growth_responses(),
            self.bytes.len(),
            &self.report.observations,
            |a| (&a.elf, a.allocations_consumed, a.unused_allocations),
        )
    }
}

impl<'a, 'g> Linked<'a, 'g> {
    fn into_artifact(self) -> ModelResult<Artifact<'a, 'g>> {
        let plan = self.caller.plan;
        let proof = plan.graph().prepared().verified_module();
        let report = collect(plan, self.descriptor(), |s| self.observe(s))
            .map_err(OwnO0Error::ModelRejected)?;
        // The original normal model gate repeats every held inode history;
        // equality now covers exact observed bytes, owner states, effects,
        // primitive chronology and incomplete errors as well as result rows.
        if collect(plan, self.descriptor(), |s| self.observe(s))
            .map_err(OwnO0Error::ModelRejected)?
            != report
        {
            return Err(OwnO0Error::BindingRejected(err(
                "ordinary held replay differs",
            )));
        }
        self.check().map_err(OwnO0Error::BindingRejected)?;
        let Linked {
            caller,
            object,
            catalog,
            runtime,
            held,
            facts,
        } = self;
        let closed = held
            .readback_and_close()
            .map_err(OwnO0Error::BindingRejected)?;
        let runtime = runtime.into_boxed_slice();
        let artifact = Artifact {
            caller,
            object,
            catalog,
            original_runtime: runtime.clone(),
            runtime,
            bytes: closed.bytes,
            readback: closed.readback,
            facts,
            report_seal: report.clone(),
            report,
        };
        artifact.check_replay(proof, plan)?;
        Ok(artifact)
    }
    // The closed artifact and exact original borrowed source/plan remain
    // scoped to this call. The replay callback can only return model results.
    #[cfg(feature = "own-o0-single-typed-sequence-artifact")]
    pub(in crate::o0) fn with_closed_model<T>(
        self,
        f: impl FnOnce(
            &Rows,
            crate::o0::typed_sequence_profile_model::ClosedModelAccess<'_>,
        ) -> ModelResult<T>,
    ) -> ModelResult<T> {
        let artifact = self.into_artifact()?;
        let plan = artifact.caller.plan;
        let proof = plan.graph().prepared().verified_module();
        let replay = || artifact.check_replay(proof, plan);
        #[cfg(feature = "own-o0-single-typed-sequence-native-preflight")]
        let preflight = || artifact.preflight(proof, plan);
        #[cfg(feature = "own-o0-single-typed-sequence-nonexec")]
        let capture=|root:&crate::o0::typed_sequence_profile_model::OwnO0SingleTypedSequenceOutputDirectory,leaf:&str|{
            crate::o0::typed_sequence_profile_model::nonexec::capture(&artifact.bytes,root,leaf,&replay)
        };
        f(
            &artifact.report.rows,
            crate::o0::typed_sequence_profile_model::ClosedModelAccess {
                replay: &replay,
                #[cfg(feature = "own-o0-single-typed-sequence-native-preflight")]
                native_preflight: &preflight,
                #[cfg(feature = "own-o0-single-mixed-build-data")]
                mixed_build_data: None,
                #[cfg(feature = "own-o0-single-typed-sequence-nonexec")]
                capture: &capture,
            },
        )
    }

    // The existing opt-in summary obtains rows only, after the complete
    // immutable replay. The private artifact never crosses this boundary.
    pub(in crate::o0) fn sealed_rows(self) -> ModelResult<Rows> {
        Ok(self.into_artifact()?.report.rows)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::{
        lower_byte_sequence_graph, prepare_native_sequence_layout, prepare_typed_machine_layout,
        verify_sequence_module,
    };
    use rable_mir::owned_sequence;
    const SCALAR: &str =
        include_str!("../../../../../../examples/closed-typed-sequence/signed-scalar.rb");
    const NOMINAL: &str =
        include_str!("../../../../../../examples/closed-typed-sequence/distinct-records.rb");
    const ZERO: &str =
        include_str!("../../../../../../examples/closed-typed-sequence/zero-growth.rb");

    fn proof(source: &str) -> VerifiedSequenceModule {
        let source = owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
        verify_sequence_module(&source).unwrap()
    }

    #[cfg(feature = "own-o0-single-typed-sequence-native-preflight")]
    #[test]
    fn original_ordinary_native_preflight_rejects_detached_and_paired_normal_projection_no_launch()
    {
        let p = proof(SCALAR);
        let detached = proof(SCALAR);
        let layout = prepare_native_sequence_layout(&p).unwrap();
        let graph = lower_byte_sequence_graph(&layout).unwrap();
        let plan = prepare_typed_machine_layout(&graph).unwrap();
        let mut artifact = Linked::new(&p, &plan).unwrap().into_artifact().unwrap();
        let correct = artifact.preflight(&p, &plan).unwrap();
        assert!(artifact.preflight(&detached, &plan).is_err());
        let original = artifact.report.clone();
        let normal = artifact
            .report
            .observations
            .iter_mut()
            .find(|(s, _)| s.len() == 2 && s.iter().all(|r| *r == A::Available))
            .unwrap()
            .1
            .as_mut()
            .unwrap();
        normal.elf.instructions += 1;
        artifact.report_seal = artifact.report.clone();
        assert!(
            matches!(artifact.preflight(&p,&plan),Err(OwnO0Error::BindingRejected(e)) if e.contains("independent same-byte replay differs"))
        );
        artifact.report = original.clone();
        artifact.report_seal = original;
        artifact.bytes[0] ^= 1;
        artifact.readback[0] ^= 1;
        assert!(artifact.preflight(&p, &plan).is_err());
        artifact.bytes[0] ^= 1;
        artifact.readback[0] ^= 1;
        assert_eq!(artifact.preflight(&p, &plan).unwrap(), correct);
    }

    #[test]
    fn original_ordinary_immutable_full_prefix_report_replay_no_launch() {
        let nominal = NOMINAL.replace("149", "73");
        for (src, k, full, short, missing, normal) in [
            (SCALAR, 2, 4, 1, 2, 73),
            (&nominal, 2, 4, 1, 2, 73),
            (ZERO, 0, 1, 0, 0, 157),
        ] {
            let p = proof(src);
            let layout = prepare_native_sequence_layout(&p).unwrap();
            let graph = lower_byte_sequence_graph(&layout).unwrap();
            let plan = prepare_typed_machine_layout(&graph).unwrap();
            let artifact = Linked::new(&p, &plan).unwrap().into_artifact().unwrap();
            assert_eq!(plan.max_growth_responses(), k);
            assert_eq!(artifact.report.rows.len(), full + short + missing);
            assert_eq!(
                artifact
                    .report
                    .rows
                    .iter()
                    .filter(|(s, _)| s.len() == k)
                    .count(),
                full
            );
            assert_eq!(
                artifact
                    .report
                    .rows
                    .iter()
                    .filter(|(s, f)| s.len() < k && f.is_some())
                    .count(),
                short
            );
            assert_eq!(
                artifact
                    .report
                    .rows
                    .iter()
                    .filter(|(_, f)| f.is_none())
                    .count(),
                missing
            );
            assert_eq!(
                artifact
                    .report
                    .rows
                    .iter()
                    .find(|(s, _)| s.len() == k && s.iter().all(|r| *r == A::Available))
                    .unwrap()
                    .1
                    .unwrap()
                    .0,
                normal
            );
            artifact.check_replay(&p, &plan).unwrap();
        }
    }

    #[test]
    fn original_ordinary_immutable_rejects_detached_and_paired_evidence_no_launch() {
        let p = proof(SCALAR);
        let detached = proof(SCALAR);
        let layout = prepare_native_sequence_layout(&p).unwrap();
        let graph = lower_byte_sequence_graph(&layout).unwrap();
        let plan = prepare_typed_machine_layout(&graph).unwrap();
        let other_layout = prepare_native_sequence_layout(&p).unwrap();
        let other_graph = lower_byte_sequence_graph(&other_layout).unwrap();
        let other_plan = prepare_typed_machine_layout(&other_graph).unwrap();
        let peer = proof(&NOMINAL.replace("149", "73"));
        let peer_layout = prepare_native_sequence_layout(&peer).unwrap();
        let peer_graph = lower_byte_sequence_graph(&peer_layout).unwrap();
        let peer_plan = prepare_typed_machine_layout(&peer_graph).unwrap();
        let peer_artifact = Linked::new(&peer, &peer_plan)
            .unwrap()
            .into_artifact()
            .unwrap();
        let mut a = Linked::new(&p, &plan).unwrap().into_artifact().unwrap();
        assert!(a.check_replay(&detached, &plan).is_err());
        assert!(a.check_replay(&p, &other_plan).is_err());
        assert!(a.check_replay(&peer, &peer_plan).is_err());
        assert_ne!(a.bytes, peer_artifact.bytes);
        let bytes = a.bytes.clone();
        let readback = a.readback.clone();
        a.bytes[0] ^= 1;
        assert!(a.check_replay(&p, &plan).is_err());
        a.readback[0] ^= 1;
        assert!(a.check_replay(&p, &plan).is_err());
        a.bytes = peer_artifact.bytes.clone();
        a.readback = peer_artifact.readback.clone();
        assert!(a.check_replay(&p, &plan).is_err());
        a.bytes = bytes;
        a.readback = readback;
        // A forged matching whole-image seal must still pass the original
        // physical/runtime binder. Corrupt the original STATE initializer.
        use object_reader::{Object, ObjectSection};
        let file = super::super::Elf::parse(&*a.bytes).unwrap();
        let data = file.section_by_name(".data").unwrap();
        let at = data.file_range().unwrap().0 as usize;
        a.bytes[at] ^= 1;
        a.readback[at] ^= 1;
        assert!(
            matches!(a.check_replay(&p,&plan), Err(OwnO0Error::BindingRejected(e)) if e.contains("STATE initializer"))
        );
        a.bytes[at] ^= 1;
        a.readback[at] ^= 1;
        let runtime = a.runtime.clone();
        let original_runtime = a.original_runtime.clone();
        a.runtime[0] ^= 1;
        a.original_runtime[0] ^= 1;
        assert!(a.check_replay(&p, &plan).is_err());
        a.runtime = runtime;
        a.original_runtime = original_runtime;
        let report = a.report.clone();
        let report_seal = a.report_seal.clone();
        let row = a
            .report
            .observations
            .iter_mut()
            .find_map(|(_, r)| r.as_mut().ok())
            .unwrap();
        row.boundaries[0].primitive_count = usize::MAX;
        assert!(a.check_replay(&p, &plan).is_err());
        a.report_seal = a.report.clone();
        assert!(
            matches!(a.check_replay(&p,&plan), Err(OwnO0Error::BindingRejected(e)) if e.contains("independent same-byte replay differs"))
        );
        a.report = report.clone();
        a.report_seal = report_seal.clone();
        a.report
            .observations
            .iter_mut()
            .find_map(|(_, r)| r.as_mut().err())
            .unwrap()
            .push_str(" changed");
        a.report_seal = a.report.clone();
        assert!(
            matches!(a.check_replay(&p,&plan), Err(OwnO0Error::BindingRejected(e)) if e.contains("independent same-byte replay differs"))
        );
        a.report = report;
        a.report_seal = report_seal;
        a.check_replay(&p, &plan).unwrap();
    }
    #[cfg(feature = "own-o0-single-typed-sequence-artifact")]
    #[test]
    fn original_ordinary_closed_metadata_fixture_no_executable_authority() {
        use crate::OwnO0OriginalTypedSequenceRoute as Route;
        use crate::o0::single_vector_caller::metadata_stage::{exercise, rejects_before_staging};
        let p = proof(SCALAR);
        let detached = proof(SCALAR);
        let layout = prepare_native_sequence_layout(&p).unwrap();
        let graph = lower_byte_sequence_graph(&layout).unwrap();
        let plan = prepare_typed_machine_layout(&graph).unwrap();
        let mut a = Linked::new(&p, &plan).unwrap().into_artifact().unwrap();
        let check = |artifact: &Artifact<'_, '_>, proof: &VerifiedSequenceModule, route: Route| {
            if route != Route::SingleOrdinary {
                return Err("ordinary fixture route differs".to_string());
            }
            artifact
                .check_replay(proof, &plan)
                .map_err(|why| why.to_string())
        };
        exercise(SCALAR, &a.bytes, || check(&a, &p, Route::SingleOrdinary));
        rejects_before_staging(SCALAR, &a.bytes, || {
            check(&a, &detached, Route::SingleOrdinary)
        });
        rejects_before_staging(SCALAR, &a.bytes, || check(&a, &p, Route::SingleMixed));
        // Distinct original source/nominal layout with same success73.
        let peer = proof(&NOMINAL.replace("149", "73"));
        let peer_layout = prepare_native_sequence_layout(&peer).unwrap();
        let peer_graph = lower_byte_sequence_graph(&peer_layout).unwrap();
        let peer_plan = prepare_typed_machine_layout(&peer_graph).unwrap();
        let other = Linked::new(&peer, &peer_plan)
            .unwrap()
            .into_artifact()
            .unwrap();
        assert_ne!(a.bytes, other.bytes);
        let bytes = std::mem::replace(&mut a.bytes, other.bytes);
        let readback = std::mem::replace(&mut a.readback, other.readback);
        rejects_before_staging(SCALAR, &a.bytes, || check(&a, &p, Route::SingleOrdinary));
        a.bytes = bytes;
        a.readback = readback;
        check(&a, &p, Route::SingleOrdinary).unwrap();
    }
    #[cfg(feature = "own-o0-single-typed-sequence-nonexec")]
    #[test]
    fn original_ordinary_nonexec_actual_stage_controls_no_launch() {
        let p = proof(SCALAR);
        let layout = prepare_native_sequence_layout(&p).unwrap();
        let graph = lower_byte_sequence_graph(&layout).unwrap();
        let plan = prepare_typed_machine_layout(&graph).unwrap();
        let a = Linked::new(&p, &plan).unwrap().into_artifact().unwrap();
        crate::o0::typed_sequence_profile_model::nonexec::exercise_stage_controls(
            &a.bytes,
            &|| a.check_replay(&p, &plan),
        );
    }
}
