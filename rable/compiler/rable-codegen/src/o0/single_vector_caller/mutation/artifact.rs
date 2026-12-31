//! Private closed original one-frame mutation model image. This retains the
//! original linked caller/runtime and full observations; it neither regenerates
//! nor executes an image, and exposes only the existing summary rows.
use super::{Catalog, Emitted, LinkedMutation, MutationRows, bind, err};
use crate::o0::{
    experimental::OwnO0Error, reloc_object::RelocObject, typed_vector_retained::FUEL,
    typed_vector_runtime_binding::RuntimeCorrespondence,
};
use rable_logic::{
    PreparedTypedMutationMachineLayout, TypedMutationProfile, VerifiedSequenceModule,
};
use rable_semantics::{
    self as model, ResourceFixtureAllocation as A, TypedMutationFixtureFrame,
    TypedMutationObservation,
};
use std::collections::BTreeSet;

type Result<T> = std::result::Result<T, String>;
type ModelResult<T> = std::result::Result<T, OwnO0Error>;
type MutationEvidence = Vec<(Vec<A>, Result<TypedMutationObservation>)>;

// Shared original mutation comparator, with exactly the original complete and
// strict-prefix coverage checks. The observer is either the held inode or its
// checked closed immutable bytes, never a new linked image.
fn replay(
    plan: &PreparedTypedMutationMachineLayout<'_>,
    frame: &TypedMutationFixtureFrame,
    mut observe: impl FnMut(&[A]) -> Result<TypedMutationObservation>,
) -> ModelResult<MutationEvidence> {
    use crate::typed_mutation_compare::{
        CompareFailure, compare_all, compare_case, is_exhausted_diagnostic,
    };
    let k = plan.max_growth_responses();
    if k > 3 {
        return Err(OwnO0Error::BindingRejected(err(
            "mutation artifact history bound differs",
        )));
    }
    let mut called = false;
    let excess = vec![A::Available; k + 1];
    if !matches!(
        compare_case(plan, frame, &excess, |_| {
            called = true;
            Err("unexpected excessive callback".into())
        }),
        Err(CompareFailure::OutsideSchedule)
    ) || called
    {
        return Err(OwnO0Error::ModelRejected(err(
            "mutation excessive preflight did not reject before decode",
        )));
    }
    let mut evidence = MutationEvidence::new();
    let coverage = compare_all(plan, frame, |schedule| {
        let actual = observe(schedule);
        evidence.push((schedule.to_vec(), actual.clone()));
        actual
    })
    .map_err(|why| OwnO0Error::ModelRejected(why.to_string()))?;
    // The original comparator admits a negative decoder result only for the
    // independently established exact missing-response case. Check the
    // callback inventory, including full-value and consumption evidence.
    let mut seen = BTreeSet::new();
    let mut complete = 0;
    let mut incomplete = 0;
    for (schedule, actual) in &evidence {
        let mask = schedule.iter().fold(0usize, |n, &response| {
            2 * n + usize::from(response == A::Available)
        });
        if schedule.len() > k || !seen.insert((schedule.len(), mask)) {
            return Err(OwnO0Error::BindingRejected(err(
                "mutation replay schedule inventory differs",
            )));
        }
        if schedule.len() == k {
            let Some(full) = coverage.full.iter().find(|f| f.schedule == *schedule) else {
                return Err(OwnO0Error::BindingRejected(err(
                    "mutation full proof history absent",
                )));
            };
            let Ok(a) = actual else {
                return Err(OwnO0Error::ModelRejected(err("mutation full row rejected")));
            };
            if a.elf.exit_arg != u64::from(full.status) || a.allocations_consumed != full.consumed {
                return Err(OwnO0Error::BindingRejected(err(
                    "mutation full actual/proof row differs",
                )));
            }
        } else {
            match actual {
                Ok(_) => complete += 1,
                Err(why) if is_exhausted_diagnostic(why) => incomplete += 1,
                Err(_) => {
                    return Err(OwnO0Error::ModelRejected(err(
                        "mutation nonexhaustion rejection in replay",
                    )));
                }
            }
        }
    }
    if evidence.len() != (1usize << (k + 1)) - 1
        || coverage.full.len() != 1usize << k
        || (complete, incomplete) != (coverage.shorter_complete, coverage.shorter_incomplete)
    {
        return Err(OwnO0Error::BindingRejected(err(
            "mutation exact complete/prefix coverage differs",
        )));
    }
    Ok(evidence)
}

struct Artifact<'a, 'g> {
    plan: &'a PreparedTypedMutationMachineLayout<'g>,
    profile: TypedMutationProfile,
    emitted: Emitted,
    catalog: Catalog,
    object: RelocObject,
    runtime: Box<[u8]>,
    original_runtime: Box<[u8]>,
    bytes: Box<[u8]>,
    readback: Box<[u8]>,
    facts: RuntimeCorrespondence,
    report: MutationEvidence,
    report_seal: MutationEvidence,
}
impl Artifact<'_, '_> {
    fn check_image(
        &self,
        proof: &VerifiedSequenceModule,
        plan: &PreparedTypedMutationMachineLayout<'_>,
        selected: TypedMutationProfile,
    ) -> Result<()> {
        if !std::ptr::eq(self.plan, plan)
            || !std::ptr::eq(plan.verified_module(), proof)
            || selected != self.profile
            || selected != plan.profile()
            || self.bytes.is_empty()
            || self.bytes != self.readback
            || self.runtime != self.original_runtime
            || self.report != self.report_seal
        {
            return Err(err(
                "original mutation artifact proof, profile, image, runtime or full evidence differs",
            ));
        }
        self.object
            .check_binding(self.catalog.view(&self.emitted))?;
        if bind(self.plan, &self.emitted, &self.runtime, &self.bytes)? != self.facts {
            return Err(err("original mutation artifact runtime facts differ"));
        }
        Ok(())
    }
    fn observe_closed(
        &self,
        proof: &VerifiedSequenceModule,
        plan: &PreparedTypedMutationMachineLayout<'_>,
        selected: TypedMutationProfile,
        schedule: &[A],
    ) -> Result<TypedMutationObservation> {
        if schedule.len() > plan.max_growth_responses() {
            return Err("mutation allocation schedule outside sealed bound".into());
        }
        self.check_image(proof, plan, selected)?;
        let actual = model::model_closed_typed_mutation_elf(
            &self.bytes,
            FUEL,
            &self.emitted.frame,
            schedule,
        );
        self.check_image(proof, plan, selected)?;
        actual
    }
    fn check_replay(
        &self,
        proof: &VerifiedSequenceModule,
        plan: &PreparedTypedMutationMachineLayout<'_>,
        selected: TypedMutationProfile,
    ) -> ModelResult<()> {
        self.check_image(proof, plan, selected)
            .map_err(OwnO0Error::BindingRejected)?;
        let evidence = replay(plan, &self.emitted.frame, |schedule| {
            self.observe_closed(proof, plan, selected, schedule)
        })?;
        if evidence != self.report {
            return Err(OwnO0Error::BindingRejected(err(
                "mutation artifact independent same-byte replay differs",
            )));
        }
        self.check_image(proof, plan, selected)
            .map_err(OwnO0Error::BindingRejected)?;
        Ok(())
    }
}
#[cfg(feature = "own-o0-single-typed-sequence-native-preflight")]
impl Artifact<'_, '_> {
    fn preflight(
        &self,
        proof: &VerifiedSequenceModule,
        plan: &PreparedTypedMutationMachineLayout<'_>,
        profile: TypedMutationProfile,
    ) -> ModelResult<crate::o0::typed_sequence_profile_model::native_preflight::NormalData> {
        if profile == TypedMutationProfile::Mixed {
            return Err(OwnO0Error::RouteRejected(
                "original single Mixed has no controlled native Build requirement".into(),
            ));
        }
        self.check_replay(proof, plan, profile)?;
        self.original_build_negative_controls(proof, plan, profile, "native preflight")?;
        let k = plan.max_growth_responses();
        crate::o0::typed_sequence_profile_model::native_preflight::normal_data(
            k,
            self.bytes.len(),
            &self.report,
            |a| (&a.elf, a.allocations_consumed, a.unused_allocations),
        )
    }
}

#[cfg(any(
    feature = "own-o0-single-typed-sequence-native-preflight",
    feature = "own-o0-single-mixed-build-data"
))]
impl Artifact<'_, '_> {
    fn original_build_negative_controls(
        &self,
        proof: &VerifiedSequenceModule,
        plan: &PreparedTypedMutationMachineLayout<'_>,
        profile: TypedMutationProfile,
        gate: &str,
    ) -> ModelResult<()> {
        original_negative_controls(plan, &self.emitted.frame, &self.report, gate, |s| {
            self.observe_closed(proof, plan, profile, s)
        })?;
        self.check_image(proof, plan, profile)
            .map_err(OwnO0Error::BindingRejected)?;
        Ok(())
    }
}

#[cfg(any(
    feature = "own-o0-single-typed-sequence-native-preflight",
    feature = "own-o0-single-mixed-build-data"
))]
fn original_negative_controls(
    plan: &PreparedTypedMutationMachineLayout<'_>,
    frame: &TypedMutationFixtureFrame,
    report: &MutationEvidence,
    gate: &str,
    observe: impl FnOnce(&[A]) -> Result<TypedMutationObservation>,
) -> ModelResult<()> {
    use crate::typed_mutation_compare::{CompareFailure, compare_case};
    let k = plan.max_growth_responses();
    let normal = vec![A::Available; k];
    let actual = report
        .iter()
        .find(|(s, _)| *s == normal)
        .and_then(|(_, a)| a.as_ref().ok())
        .ok_or_else(|| {
            OwnO0Error::BindingRejected(err(&format!("{gate} normal observation absent")))
        })?;
    // All three original mutation Build modes require the generic negative
    // controls as well as comparison of all full and shorter histories.
    // Re-run them on this exact retained data, not a new caller or image.
    let mut called = false;
    let excessive = vec![A::Available; k + 1];
    let outcome = compare_case(plan, frame, &excessive, |_| {
        called = true;
        Err("unexpected native preflight callback".into())
    });
    if !matches!(outcome, Err(CompareFailure::OutsideSchedule)) || called {
        return Err(OwnO0Error::ModelRejected(err(&format!(
            "{gate} excessive schedule not rejected before decode"
        ))));
    }
    if observe(&excessive).err().as_deref()
        != Some("mutation allocation schedule outside sealed bound")
    {
        return Err(OwnO0Error::ModelRejected(err(&format!(
            "{gate} excess decoder boundary differs"
        ))));
    }
    let mut changed = frame.clone();
    changed.tag_bound ^= 1;
    let outcome = compare_case(plan, &changed, &normal, |_| {
        called = true;
        Err("unexpected changed descriptor callback".into())
    });
    if !matches!(outcome, Err(CompareFailure::Descriptor(_))) || called {
        return Err(OwnO0Error::ModelRejected(err(&format!(
            "{gate} changed descriptor not rejected before decode"
        ))));
    }
    let forged = |mut value: TypedMutationObservation, role: bool| -> ModelResult<()> {
        if role {
            value
                .events
                .first_mut()
                .ok_or_else(|| {
                    OwnO0Error::BindingRejected(err(&format!(
                        "{gate} no actual primitive observation"
                    )))
                })?
                .site
                .ordinal ^= 1;
        } else {
            value.elf.exit_arg ^= 1;
        }
        if !matches!(
            compare_case(plan, frame, &normal, |_| Ok(value.clone())),
            Err(CompareFailure::Mismatch(_))
        ) {
            return Err(OwnO0Error::ModelRejected(err(&format!(
                "{gate} fabricated observation not rejected"
            ))));
        }
        Ok(())
    };
    forged(actual.clone(), false)?;
    forged(actual.clone(), true)?;
    Ok(())
}

#[cfg(feature = "own-o0-single-mixed-build-data")]
impl Artifact<'_, '_> {
    fn mixed_build_data(
        &self,
        proof: &VerifiedSequenceModule,
        plan: &PreparedTypedMutationMachineLayout<'_>,
        profile: TypedMutationProfile,
    ) -> ModelResult<crate::o0::typed_sequence_profile_model::mixed_build_data::MixedData> {
        if profile != TypedMutationProfile::Mixed {
            return Err(OwnO0Error::RouteRejected(
                "original single Mixed model-only Build data requires both stored operations"
                    .into(),
            ));
        }
        self.check_replay(proof, plan, profile)?;
        self.original_build_negative_controls(proof, plan, profile, "mixed model-only Build data")?;
        crate::o0::typed_sequence_profile_model::mixed_build_data::collect(
            plan.max_growth_responses(),
            &self.emitted.frame,
            &self.report,
        )
    }
}

impl<'a, 'g> LinkedMutation<'a, 'g> {
    fn into_artifact(self) -> ModelResult<Artifact<'a, 'g>> {
        let plan = self.plan;
        let proof = plan.verified_module();
        let profile = plan.profile();
        let report = replay(plan, self.descriptor(), |s| self.observe(s))?;
        if replay(plan, self.descriptor(), |s| self.observe(s))? != report {
            return Err(OwnO0Error::BindingRejected(err(
                "mutation exact same-held replay differs",
            )));
        }
        self.check().map_err(OwnO0Error::BindingRejected)?;
        let LinkedMutation {
            plan,
            emitted,
            catalog,
            object,
            runtime,
            held,
            facts,
        } = self;
        let closed = held
            .readback_and_close()
            .map_err(OwnO0Error::BindingRejected)?;
        let runtime = runtime.into_boxed_slice();
        let artifact = Artifact {
            plan,
            profile,
            emitted,
            catalog,
            object,
            original_runtime: runtime.clone(),
            runtime,
            bytes: closed.bytes,
            readback: closed.readback,
            facts,
            report_seal: report.clone(),
            report,
        };
        artifact.check_replay(proof, plan, profile)?;
        Ok(artifact)
    }
    #[cfg(feature = "own-o0-single-typed-sequence-artifact")]
    pub(super) fn with_closed_model<T>(
        self,
        f: impl FnOnce(
            MutationRows,
            crate::o0::typed_sequence_profile_model::ClosedModelAccess<'_>,
        ) -> ModelResult<T>,
    ) -> ModelResult<T> {
        let artifact = self.into_artifact()?;
        let plan = artifact.plan;
        let proof = plan.verified_module();
        let profile = artifact.profile;
        let replay = || artifact.check_replay(proof, plan, profile);
        #[cfg(feature = "own-o0-single-typed-sequence-native-preflight")]
        let preflight = || artifact.preflight(proof, plan, profile);
        #[cfg(feature = "own-o0-single-mixed-build-data")]
        let mixed_data = || artifact.mixed_build_data(proof, plan, profile);
        let rows = artifact.summary_rows();
        #[cfg(feature = "own-o0-single-typed-sequence-nonexec")]
        let capture=|root:&crate::o0::typed_sequence_profile_model::OwnO0SingleTypedSequenceOutputDirectory,leaf:&str|{
            crate::o0::typed_sequence_profile_model::nonexec::capture(&artifact.bytes,root,leaf,&replay)
        };
        f(
            rows,
            crate::o0::typed_sequence_profile_model::ClosedModelAccess {
                replay: &replay,
                #[cfg(feature = "own-o0-single-typed-sequence-native-preflight")]
                native_preflight: &preflight,
                #[cfg(feature = "own-o0-single-mixed-build-data")]
                mixed_build_data: if profile == TypedMutationProfile::Mixed {
                    Some(&mixed_data)
                } else {
                    None
                },
                #[cfg(feature = "own-o0-single-typed-sequence-nonexec")]
                capture: &capture,
            },
        )
    }

    // Only summary data, after closed byte/model replay. No artifact accessor.
    pub(super) fn sealed_rows(self) -> ModelResult<MutationRows> {
        let artifact = self.into_artifact()?;
        Ok(artifact.summary_rows())
    }
}

impl Artifact<'_, '_> {
    fn summary_rows(&self) -> MutationRows {
        let growth = self.plan.max_growth_responses();
        let statuses = self
            .report
            .iter()
            .filter(|(s, _)| s.len() == growth)
            .filter_map(|(_, a)| a.as_ref().ok().map(|a| a.elf.exit))
            .collect();
        let rows = self
            .report
            .iter()
            .map(|(s, a)| (s.clone(), a.as_ref().ok().map(|a| a.elf.exit_arg)))
            .collect();
        MutationRows {
            growth,
            rows,
            statuses,
        }
    }
}

#[cfg(feature = "own-o0-single-mixed-build")]
mod mixed_build;
#[cfg(feature = "own-o0-single-mixed-build")]
pub(in crate::o0) use mixed_build::{StagePermit, build_mixed};

#[cfg(feature = "own-o0-single-mutation-held-preflight")]
mod held_preflight;
#[cfg(feature = "own-o0-single-mutation-held-preflight")]
pub use held_preflight::{
    OwnO0SingleMutationHeldPreflightData, with_experimental_own_single_mutation_held_preflight,
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::o0::single_mutation_caller::with_selected_caller;
    use model::{TypedMutationMarkerOutcome as O, TypedMutationSite as S};
    use object_reader::{Object, ObjectSection, read::elf::ElfFile64};
    use rable_logic::verify_sequence_module;
    use rable_mir::owned_sequence;
    const POP: &str =
        include_str!("../../../../../../examples/closed-typed-sequence/pop-status.rb");
    const REPLACE: &str =
        include_str!("../../../../../../examples/closed-typed-sequence/replace-sample.rb");
    const MIXED: &str =
        include_str!("../../../../../../examples/closed-typed-sequence/mixed-status.rb");

    fn proof(source: &str) -> VerifiedSequenceModule {
        let source = owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
        verify_sequence_module(&source).unwrap()
    }

    #[cfg(feature = "own-o0-single-typed-sequence-native-preflight")]
    #[test]
    fn original_mutation_native_preflight_preserves_negative_controls_and_paired_old_payload_no_launch()
     {
        use TypedMutationProfile as P;
        for (src, profile) in [(POP, P::Pop), (REPLACE, P::Replace)] {
            let p = proof(src);
            let detached = proof(src);
            with_selected_caller(&p,profile,|caller| {
                let plan=caller.plan();
                let mut a=LinkedMutation::new(caller)?.into_artifact().unwrap();
                let correct=a.preflight(&p,plan,profile).unwrap();
                assert!(a.preflight(&detached,plan,profile).is_err());
                assert!(a.preflight(&p,plan,if profile==P::Pop {P::Replace}else{P::Pop}).is_err());
                let original=a.report.clone();
                let obs=a.report.iter_mut().find(|(s,_)|s==&[A::Available]).unwrap().1.as_mut().unwrap();
                let b=obs.boundaries.iter_mut().find(|b|matches!(b.site.site,S::Exit{..})&&b.site.outcome==O::Some).unwrap();
                b.copies.iter_mut().find(|c|c.freshly_written.iter().all(|f|*f)).unwrap().bytes[0]^=1;
                a.report_seal=a.report.clone();
                assert!(matches!(a.preflight(&p,plan,profile),Err(OwnO0Error::BindingRejected(e)) if e.contains("independent same-byte replay differs")));
                a.report=original.clone(); a.report_seal=original;
                a.bytes[0]^=1; a.readback[0]^=1;
                assert!(a.preflight(&p,plan,profile).is_err());
                a.bytes[0]^=1; a.readback[0]^=1;
                assert_eq!(a.preflight(&p,plan,profile).unwrap(),correct);
                Ok(())
            }).unwrap();
        }
    }

    #[cfg(feature = "own-o0-single-mixed-build-data")]
    #[test]
    fn original_mixed_build_data_rejects_detached_paired_payload_image_and_peer_no_launch() {
        use TypedMutationProfile as P;
        let p = proof(MIXED);
        let detached = proof(MIXED);
        let peer = proof(&MIXED.replace(
            "vec_try_push(&mut codes,93)",
            "vec_try_push(&mut codes,173)",
        ));
        with_selected_caller(&p,P::Mixed,|caller| {
            let plan=caller.plan();
            let mut a=LinkedMutation::new(caller)?.into_artifact().unwrap();
            let data=a.mixed_build_data(&p,plan,P::Mixed).unwrap();
            assert!(a.mixed_build_data(&detached,plan,P::Mixed).is_err());
            assert!(a.mixed_build_data(&p,plan,P::Pop).is_err());
            with_selected_caller(&peer,P::Mixed,|other| {
                let other_plan=other.plan();
                let same=LinkedMutation::new(other)?.into_artifact().unwrap();
                assert_ne!(same.mixed_build_data(&peer,other_plan,P::Mixed).unwrap(),data);
                assert!(a.mixed_build_data(&peer,other_plan,P::Mixed).is_err());
                let image=std::mem::replace(&mut a.bytes,same.bytes);
                let readback=std::mem::replace(&mut a.readback,same.readback);
                assert!(a.mixed_build_data(&p,plan,P::Mixed).is_err());
                a.bytes=image;a.readback=readback;
                Ok(())
            })?;
            let original=a.report.clone();
            let obs=a.report.iter_mut().find(|(s,_)|s==&[A::Available]).unwrap().1.as_mut().unwrap();
            let actual=obs.boundaries.iter_mut().find(|b|matches!(b.site.site,S::Exit{..})&&b.site.outcome==O::Some).unwrap();
            actual.copies.iter_mut().find(|c|c.freshly_written.iter().all(|f|*f)).unwrap().bytes[0]^=1;
            a.report_seal=a.report.clone();
            assert!(matches!(a.mixed_build_data(&p,plan,P::Mixed),Err(OwnO0Error::BindingRejected(e)) if e.contains("independent same-byte replay differs")));
            a.report=original.clone();a.report_seal=original;
            assert_eq!(a.mixed_build_data(&p,plan,P::Mixed).unwrap(),data);
            Ok(())
        }).unwrap();
    }

    #[test]
    fn original_mutation_immutable_all_three_profiles_reports_and_old_payloads_no_launch() {
        use TypedMutationProfile as P;
        for (src, profile, status, old) in [
            (POP, P::Pop, 93u8, vec![vec![93u8]]),
            (REPLACE, P::Replace, 137u8, vec![vec![0, 128, 1, 137]]),
            (MIXED, P::Mixed, 41u8, vec![vec![93], vec![41]]),
        ] {
            let p = proof(src);
            with_selected_caller(&p, profile, |caller| {
                let plan = caller.plan();
                let a = LinkedMutation::new(caller)?.into_artifact().unwrap();
                assert_eq!(a.report.len(), 3);
                let actual = a
                    .report
                    .iter()
                    .find(|(s, _)| s == &[A::Available])
                    .unwrap()
                    .1
                    .as_ref()
                    .unwrap();
                assert_eq!(actual.elf.exit_arg, u64::from(status));
                assert_eq!(actual.allocations_consumed, 1);
                let available = actual
                    .boundaries
                    .iter()
                    .filter(|b| matches!(b.site.site, S::Exit { .. }) && b.site.outcome == O::Some)
                    .flat_map(|b| {
                        b.copies
                            .iter()
                            .filter(|c| c.freshly_written.iter().all(|f| *f))
                    })
                    .map(|c| c.bytes.clone())
                    .collect::<Vec<_>>();
                // Literal old payload, including signed record field and
                // canonical Bool; not a new value or merely exit status.
                assert_eq!(available, old);
                assert_eq!(
                    a.report
                        .iter()
                        .find(|(s, _)| s == &[A::Denied])
                        .unwrap()
                        .1
                        .as_ref()
                        .unwrap()
                        .elf
                        .exit_arg,
                    17
                );
                assert!(
                    a.report
                        .iter()
                        .find(|(s, _)| s.is_empty())
                        .unwrap()
                        .1
                        .as_ref()
                        .unwrap_err()
                        .contains("allocation schedule exhausted")
                );
                a.check_replay(&p, plan, profile).unwrap();
                Ok(())
            })
            .unwrap();
        }
    }

    #[test]
    fn original_mutation_immutable_rejects_detached_and_paired_old_payload_evidence_no_launch() {
        use TypedMutationProfile as P;
        for (src, profile) in [(POP, P::Pop), (REPLACE, P::Replace), (MIXED, P::Mixed)] {
            let p = proof(src);
            let detached = proof(src);
            let peer_src = if profile == P::Mixed {
                MIXED.replace(
                    "vec_try_push(&mut codes,93)",
                    "vec_try_push(&mut codes,173)",
                )
            } else {
                src.to_owned()
            };
            let peer = proof(&peer_src);
            with_selected_caller(&p,profile,|caller|{
                let plan=caller.plan();
                let mut a=LinkedMutation::new(caller)?.into_artifact().unwrap();
                assert!(a.check_replay(&detached,plan,profile).is_err());
                with_selected_caller(&p,profile,|other| {
                    assert!(a.check_replay(&p,other.plan(),profile).is_err());
                    Ok(())
                })?;
                let wrong_profile=if profile==P::Replace {P::Pop}else{P::Replace};
                assert!(a.check_replay(&p,plan,wrong_profile).is_err());
                if profile==P::Mixed {
                    with_selected_caller(&peer,profile,|other| {
                        let same_status=LinkedMutation::new(other)?.into_artifact().unwrap();
                        let get=|r:&Artifact<'_,'_>|r.report.iter().find(|(s,_)|s==&[A::Available]).unwrap().1.as_ref().unwrap().elf.exit_arg;
                        assert_eq!(get(&a),get(&same_status));
                        assert_ne!(a.bytes,same_status.bytes);
                        let bytes=std::mem::replace(&mut a.bytes,same_status.bytes);
                        let readback=std::mem::replace(&mut a.readback,same_status.readback);
                        assert!(a.check_replay(&p,plan,profile).is_err());
                        a.bytes=bytes;
                        a.readback=readback;
                        Ok(())
                    })?;
                }
                a.bytes[0]^=1;
                assert!(a.check_replay(&p,plan,profile).is_err());
                a.readback[0]^=1;
                assert!(a.check_replay(&p,plan,profile).is_err());
                a.bytes[0]^=1;
                a.readback[0]^=1;
                let file=ElfFile64::<object_reader::Endianness>::parse(&*a.bytes).unwrap();
                let at=file.section_by_name(".data").unwrap().file_range().unwrap().0 as usize;
                a.bytes[at]^=1;
                a.readback[at]^=1;
                assert!(matches!(a.check_replay(&p,plan,profile),Err(OwnO0Error::BindingRejected(e)) if e.contains("STATE initializer")));
                a.bytes[at]^=1;
                a.readback[at]^=1;
                a.runtime[0]^=1;
                a.original_runtime[0]^=1;
                assert!(a.check_replay(&p,plan,profile).is_err());
                a.runtime[0]^=1;
                a.original_runtime[0]^=1;
                let report=a.report.clone();
                let report_seal=a.report_seal.clone();
                let obs=a.report.iter_mut().find(|(s,_)|s==&[A::Available]).unwrap().1.as_mut().unwrap();
                let b=obs.boundaries.iter_mut().find(|b|matches!(b.site.site,S::Exit{..})&&b.site.outcome==O::Some).unwrap();
                b.copies.iter_mut().find(|c|c.freshly_written.iter().all(|f|*f)).unwrap().bytes[0]^=1;
                assert!(a.check_replay(&p,plan,profile).is_err());
                a.report_seal=a.report.clone();
                assert!(matches!(a.check_replay(&p,plan,profile),Err(OwnO0Error::BindingRejected(e)) if e.contains("independent same-byte replay differs")));
                a.report=report.clone();
                a.report_seal=report_seal.clone();
                a.report.iter_mut().find(|(s,_)|s.is_empty()).unwrap().1.as_mut().unwrap_err().push_str(" changed");
                a.report_seal=a.report.clone();
                assert!(matches!(a.check_replay(&p,plan,profile),Err(OwnO0Error::BindingRejected(e)) if e.contains("independent same-byte replay differs")));
                a.report=report;
                a.report_seal=report_seal;
                a.check_replay(&p,plan,profile).unwrap();
                Ok(())
            }).unwrap();
        }
    }
    #[cfg(feature = "own-o0-single-typed-sequence-artifact")]
    #[test]
    fn original_mutation_closed_metadata_fixture_no_executable_authority() {
        use crate::o0::single_vector_caller::metadata_stage::{exercise, rejects_before_staging};
        use TypedMutationProfile as P;
        for (src, profile) in [(POP, P::Pop), (REPLACE, P::Replace), (MIXED, P::Mixed)] {
            let p = proof(src);
            let detached = proof(src);
            with_selected_caller(&p, profile, |caller| {
                let plan = caller.plan();
                let mut a = LinkedMutation::new(caller)?.into_artifact().unwrap();
                exercise(src, &a.bytes, || {
                    a.check_replay(&p, plan, profile)
                        .map_err(|why| why.to_string())
                });
                rejects_before_staging(src, &a.bytes, || {
                    a.check_replay(&detached, plan, profile)
                        .map_err(|why| why.to_string())
                });
                let wrong = if profile == P::Replace {
                    P::Pop
                } else {
                    P::Replace
                };
                rejects_before_staging(src, &a.bytes, || {
                    a.check_replay(&p, plan, wrong)
                        .map_err(|why| why.to_string())
                });
                if profile == P::Mixed {
                    let changed = MIXED.replace(
                        "vec_try_push(&mut codes,93)",
                        "vec_try_push(&mut codes,173)",
                    );
                    let peer = proof(&changed);
                    with_selected_caller(&peer, profile, |other| {
                        let b = LinkedMutation::new(other)?.into_artifact().unwrap();
                        let normal = |r: &Artifact<'_, '_>| {
                            r.report
                                .iter()
                                .find(|(s, _)| s == &[A::Available])
                                .unwrap()
                                .1
                                .as_ref()
                                .unwrap()
                                .elf
                                .exit_arg
                        };
                        assert_eq!(normal(&a), normal(&b));
                        let bytes = std::mem::replace(&mut a.bytes, b.bytes);
                        let readback = std::mem::replace(&mut a.readback, b.readback);
                        rejects_before_staging(src, &a.bytes, || {
                            a.check_replay(&p, plan, profile)
                                .map_err(|why| why.to_string())
                        });
                        a.bytes = bytes;
                        a.readback = readback;
                        Ok(())
                    })?;
                }
                a.check_replay(&p, plan, profile).unwrap();
                Ok(())
            })
            .unwrap();
        }
    }
    #[cfg(feature = "own-o0-single-typed-sequence-nonexec")]
    #[test]
    fn original_mutation_nonexec_actual_stage_controls_no_launch() {
        use TypedMutationProfile as P;
        for (src, profile) in [(POP, P::Pop), (REPLACE, P::Replace), (MIXED, P::Mixed)] {
            let p = proof(src);
            with_selected_caller(&p, profile, |caller| {
                let plan = caller.plan();
                let a = LinkedMutation::new(caller)?.into_artifact().unwrap();
                crate::o0::typed_sequence_profile_model::nonexec::exercise_stage_controls(
                    &a.bytes,
                    &|| a.check_replay(&p, plan, profile),
                );
                Ok(())
            })
            .unwrap();
        }
    }
}
