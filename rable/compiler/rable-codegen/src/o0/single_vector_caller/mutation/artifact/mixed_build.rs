//! The only original one-frame Mixed executable Build authority. No conversion
//! from a closed-data artifact or generic publisher, no generated host child.
use super::{
    A, FUEL, LinkedMutation, MutationEvidence, OwnO0Error, TypedMutationObservation,
    TypedMutationProfile, VerifiedSequenceModule, bind, err, model, original_negative_controls,
    replay,
};
use crate::o0::{
    single_mutation_caller::with_selected_caller,
    typed_sequence_profile_model::mixed_build_data::{
        MixedData, OwnO0SingleMixedBuildReport, collect,
    },
    typed_vector_retained::mixed_build_stage::{
        Destination, OwnO0SingleMixedBuildError as Error, StageIdentity,
    },
};
type R<T> = Result<T, Error>;

// Only Matched can create one of these after a fresh replay at that mode.
// The directory stage verifies the exact held inode and destination token.
pub(in crate::o0) struct StagePermit<'a, 'd> {
    held: &'a crate::o0::typed_vector_retained::Retained,
    destination: &'a Destination<'d>,
    identity: StageIdentity,
    mode: u32,
}
impl StagePermit<'_, '_> {
    pub(in crate::o0) fn matches(
        &self,
        destination: &Destination<'_>,
        held: &crate::o0::typed_vector_retained::Retained,
        identity: StageIdentity,
        mode: u32,
    ) -> bool {
        std::ptr::eq(self.held, held)
            && std::ptr::eq(self.destination, destination)
            && self.identity == identity
            && self.mode == mode
    }
}

fn binding(why: impl std::fmt::Display) -> Error {
    Error::BindingRejected(OwnO0Error::BindingRejected(why.to_string()))
}

// Fresh exact model evidence for the *same* original held linked image. In
// particular, full actual observations cannot be replaced by counts, a copied
// witness report, or another image with the same final status.
#[derive(Eq, PartialEq)]
struct Evidence {
    observations: MutationEvidence,
    witnesses: MixedData,
}
struct Matched<'a, 'g, 'd> {
    candidate: LinkedMutation<'a, 'g>,
    destination: Destination<'d>,
    identity: StageIdentity,
    evidence: Evidence,
}
fn check_candidate(
    candidate: &LinkedMutation<'_, '_>,
    destination: &Destination<'_>,
    identity: StageIdentity,
    proof: &VerifiedSequenceModule,
    mode: u32,
) -> R<()> {
    if !std::ptr::eq(candidate.plan.verified_module(), proof)
        || candidate.plan.profile() != TypedMutationProfile::Mixed
    {
        return Err(binding("original Mixed Build proof or plan differs"));
    }
    destination.check(&candidate.held, identity, mode)?;
    candidate
        .object
        .check_binding(candidate.catalog.view(&candidate.emitted))
        .map_err(binding)?;
    if bind(
        candidate.plan,
        &candidate.emitted,
        &candidate.runtime,
        &candidate.held.bytes,
    )
    .map_err(binding)?
        != candidate.facts
    {
        return Err(binding(
            "original Mixed Build retained runtime facts differ",
        ));
    }
    destination.check(&candidate.held, identity, mode)
}
fn observe(
    candidate: &LinkedMutation<'_, '_>,
    destination: &Destination<'_>,
    identity: StageIdentity,
    proof: &VerifiedSequenceModule,
    mode: u32,
    schedule: &[A],
) -> Result<TypedMutationObservation, String> {
    if schedule.len() > candidate.plan.max_growth_responses() {
        return Err("mutation allocation schedule outside sealed bound".into());
    }
    let check = || {
        check_candidate(candidate, destination, identity, proof, mode)
            .map_err(|why| why.to_string())
    };
    check()?;
    let actual = model::model_closed_typed_mutation_elf(
        &candidate.held.bytes,
        FUEL,
        &candidate.emitted.frame,
        schedule,
    );
    check()?;
    actual
}
fn captured(
    candidate: &LinkedMutation<'_, '_>,
    destination: &Destination<'_>,
    identity: StageIdentity,
    proof: &VerifiedSequenceModule,
    mode: u32,
) -> R<Evidence> {
    check_candidate(candidate, destination, identity, proof, mode)?;
    let observe = |s: &[A]| observe(candidate, destination, identity, proof, mode, s);
    let observations = replay(candidate.plan, &candidate.emitted.frame, observe)
        .map_err(Error::BindingRejected)?;
    original_negative_controls(
        candidate.plan,
        &candidate.emitted.frame,
        &observations,
        "mixed model-only Build",
        observe,
    )
    .map_err(Error::BindingRejected)?;
    let witnesses = collect(
        candidate.plan.max_growth_responses(),
        &candidate.emitted.frame,
        &observations,
    )
    .map_err(Error::BindingRejected)?;
    check_candidate(candidate, destination, identity, proof, mode)?;
    Ok(Evidence {
        observations,
        witnesses,
    })
}
impl<'a, 'g, 'd> Matched<'a, 'g, 'd> {
    fn new(
        candidate: LinkedMutation<'a, 'g>,
        destination: Destination<'d>,
        proof: &VerifiedSequenceModule,
    ) -> R<Self> {
        let identity = destination.bind(&candidate.held)?;
        let evidence = captured(&candidate, &destination, identity, proof, 0o400)?;
        let this = Self {
            candidate,
            destination,
            identity,
            evidence,
        };
        this.recheck(proof, 0o400)?;
        Ok(this)
    }
    fn recheck(&self, proof: &VerifiedSequenceModule, mode: u32) -> R<()> {
        if captured(
            &self.candidate,
            &self.destination,
            self.identity,
            proof,
            mode,
        )? != self.evidence
        {
            return Err(binding(
                "original Mixed Build same-held model evidence differs",
            ));
        }
        Ok(())
    }
    fn publish(self, proof: &VerifiedSequenceModule) -> R<OwnO0SingleMixedBuildReport> {
        self.recheck(proof, 0o400)?;
        self.destination.promote(
            &self.candidate.held,
            self.identity,
            StagePermit {
                held: &self.candidate.held,
                destination: &self.destination,
                identity: self.identity,
                mode: 0o400,
            },
        )?;
        self.recheck(proof, 0o500)?;
        let report = self.evidence.witnesses.build_report();
        self.destination.install(
            &self.candidate.held,
            self.identity,
            StagePermit {
                held: &self.candidate.held,
                destination: &self.destination,
                identity: self.identity,
                mode: 0o500,
            },
        )?;
        // Atomic hard link is the final fallible operation. The private
        // retained stage drop removes only the private name afterwards.
        Ok(report)
    }
}

pub(in crate::o0) fn build_mixed(
    proof: &VerifiedSequenceModule,
    destination: Destination<'_>,
) -> R<OwnO0SingleMixedBuildReport> {
    // Selection was already made once by the original stored-site classifier.
    // Link once into the actual held same-parent stage; no other producer.
    with_selected_caller(proof, TypedMutationProfile::Mixed, |caller| {
        let result =
            LinkedMutation::new_with(caller, |object, runtime| destination.link(object, runtime))
                .map_err(|why| binding(err(&why)))
                .and_then(|candidate| Matched::new(candidate, destination, proof))
                .and_then(|matched| matched.publish(proof));
        Ok(result)
    })
    .map_err(|why| Error::BindingRejected(OwnO0Error::RouteRejected(why)))?
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::OwnO0SingleMixedBuildDirectory;
    use rable_logic::verify_sequence_module;
    use rable_mir::owned_sequence;
    use std::{
        fs,
        os::unix::fs::{MetadataExt, PermissionsExt},
    };
    const MIXED: &str =
        include_str!("../../../../../../../examples/closed-typed-sequence/mixed-status.rb");
    fn proof(s: &str) -> VerifiedSequenceModule {
        verify_sequence_module(
            &owned_sequence::lower_module(&rable_syntax::parse(s).unwrap()).unwrap(),
        )
        .unwrap()
    }

    #[test]
    fn original_mixed_build_same_linked_inode_fresh_binding_and_stage_controls_no_launch() {
        let p = proof(MIXED);
        let detached = proof(MIXED);
        let outer = tempfile::tempdir().unwrap();
        let dir = outer.path().join("original");
        let moved = outer.path().join("moved");
        fs::create_dir(&dir).unwrap();
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
        let root =
            OwnO0SingleMixedBuildDirectory::open_private(&fs::canonicalize(&dir).unwrap()).unwrap();
        let destination = root.destination("output").unwrap();
        with_selected_caller(&p, TypedMutationProfile::Mixed, |caller| {
            let candidate =
                LinkedMutation::new_with(caller, |o, r| destination.link(o, r)).unwrap();
            let mut matched = Matched::new(candidate, destination, &p).unwrap();
            assert!(matched.recheck(&detached, 0o400).is_err());
            // Paired same-result old value evidence may not substitute for
            // fresh full original source/byte/CPU/owner replay.
            let saved = matched.evidence.observations.clone();
            let actual = matched
                .evidence
                .observations
                .iter_mut()
                .find(|(s, _)| s == &[A::Available])
                .unwrap()
                .1
                .as_mut()
                .unwrap();
            let old = actual
                .boundaries
                .iter_mut()
                .find(|b| {
                    matches!(b.site.site, model::TypedMutationSite::Exit { .. })
                        && b.site.outcome == model::TypedMutationMarkerOutcome::Some
                })
                .unwrap();
            old.copies
                .iter_mut()
                .find(|c| c.freshly_written.iter().all(|f| *f))
                .unwrap()
                .bytes[0] ^= 1;
            assert!(matched.recheck(&p, 0o400).is_err());
            matched.evidence.observations = saved;
            assert!(
                matched
                    .destination
                    .promote(
                        &matched.candidate.held,
                        matched.identity,
                        StagePermit {
                            held: &matched.candidate.held,
                            destination: &matched.destination,
                            identity: matched.identity,
                            mode: 0o500
                        }
                    )
                    .is_err()
            );
            let identity = matched
                .destination
                .exercise_stage_controls(&matched.candidate.held, matched.identity)
                .unwrap();
            fs::rename(&dir, &moved).unwrap();
            fs::create_dir(&dir).unwrap();
            fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
            assert!(matched.recheck(&p, 0o400).is_err());
            assert_eq!(fs::read_dir(&dir).unwrap().count(), 0);
            fs::remove_dir(&dir).unwrap();
            fs::rename(&moved, &dir).unwrap();
            matched.recheck(&p, 0o400).unwrap();
            let bytes = matched.candidate.held.bytes.clone();
            let report = matched.publish(&p).unwrap();
            assert_eq!(report.modeled_normal_status, 41);
            let named = dir.join("output");
            let metadata = fs::symlink_metadata(&named).unwrap();
            assert_eq!((metadata.dev(), metadata.ino()), identity);
            assert_eq!(metadata.mode() & 0o7777, 0o500);
            assert_eq!(metadata.nlink(), 1);
            assert_eq!(fs::read(named).unwrap(), bytes);
            assert_eq!(fs::read_dir(&dir).unwrap().count(), 1);
            Ok(())
        })
        .unwrap();
    }

    #[test]
    fn original_mixed_build_prelink_late_occupant_and_detached_permit_no_launch() {
        let p = proof(MIXED);
        let peer = proof(&MIXED.replace(
            "vec_try_push(&mut codes,93)",
            "vec_try_push(&mut codes,173)",
        ));
        let dir = tempfile::tempdir().unwrap();
        fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).unwrap();
        let root =
            OwnO0SingleMixedBuildDirectory::open_private(&fs::canonicalize(dir.path()).unwrap())
                .unwrap();
        let destination = root.destination("output").unwrap();
        let peer_destination = root.destination("peer").unwrap();
        with_selected_caller(&p,TypedMutationProfile::Mixed,|caller|{
            let candidate=LinkedMutation::new_with(caller,|o,r|destination.link(o,r)).unwrap();
            let matched=Matched::new(candidate,destination,&p).unwrap();
            with_selected_caller(&peer,TypedMutationProfile::Mixed,|other|{
                let other_candidate=LinkedMutation::new_with(other,|o,r|peer_destination.link(o,r)).unwrap();
                let other=Matched::new(other_candidate,peer_destination,&peer).unwrap();
                other.recheck(&peer,0o400).unwrap();
                assert_eq!(other.evidence.witnesses.build_report().modeled_normal_status,matched.evidence.witnesses.build_report().modeled_normal_status);
                assert!(matched.destination.promote(&matched.candidate.held,matched.identity,StagePermit{held:&other.candidate.held,destination:&other.destination,identity:other.identity,mode:0o400}).is_err());
                Ok(())
            })?;
            matched.recheck(&p,0o400).unwrap();
            matched.destination.promote(&matched.candidate.held,matched.identity,StagePermit{held:&matched.candidate.held,destination:&matched.destination,identity:matched.identity,mode:0o400}).unwrap();
            matched.recheck(&p,0o500).unwrap();
            let permit=StagePermit{held:&matched.candidate.held,destination:&matched.destination,identity:matched.identity,mode:0o500};
            // Occupancy appeared only after the final full replay.
            let output=dir.path().join("output");
            fs::write(&output,b"late occupant").unwrap();
            let before=fs::symlink_metadata(&output).unwrap();
            assert!(matches!(matched.destination.install(&matched.candidate.held,matched.identity,permit),Err(Error::OutputRejected(e)) if e.contains("already exists")));
            let after=fs::symlink_metadata(&output).unwrap();
            assert_eq!((after.dev(),after.ino()),(before.dev(),before.ino()));
            assert_eq!(fs::read(&output).unwrap(),b"late occupant");
            Ok(())
        }).unwrap();
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
        assert_eq!(
            fs::read(dir.path().join("output")).unwrap(),
            b"late occupant"
        );
    }
}
