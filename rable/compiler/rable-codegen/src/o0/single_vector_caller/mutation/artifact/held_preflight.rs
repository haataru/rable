//! Fresh same-held precondition for the original one-kind mutation Build.
//! No process creation, output publication or executable promotion.
use super::{
    LinkedMutation, MutationEvidence, OwnO0Error, TypedMutationProfile, VerifiedSequenceModule,
    original_negative_controls, replay,
};
use crate::o0::single_vector_caller::held_descriptors::Descriptors;
use crate::{
    OwnO0OriginalTypedSequenceRoute as Route, classify_experimental_own_original_typed_sequence,
    o0::{
        single_mutation_caller::with_selected_caller,
        typed_sequence_profile_model::native_preflight::{NormalData, normal_data},
    },
};
use rable_semantics::ResourceFixtureAllocation as A;
use std::time::Duration;
#[cfg(test)]
use std::{
    fs::{self, OpenOptions},
    io::{Seek, SeekFrom, Write},
    os::unix::fs::{FileExt, OpenOptionsExt},
};

type R<T> = Result<T, OwnO0Error>;
const INPUT: &[u8] = b"unused typed mutation input";
fn rejected(why: impl std::fmt::Display) -> OwnO0Error {
    OwnO0Error::BindingRejected(format!("single mutation held preflight: {why}"))
}
#[derive(Clone, Debug, Eq, PartialEq)]
struct Summary {
    counts: (usize, usize, usize),
    normal: u8,
    instructions: u64,
    consumption: (usize, usize),
}
#[derive(Eq, PartialEq)]
struct Evidence {
    source_and_cpu: MutationEvidence,
    normal: NormalData,
    summary: Summary,
}

fn capture(
    candidate: &LinkedMutation<'_, '_>,
    descriptors: &Descriptors,
    proof: &VerifiedSequenceModule,
    profile: TypedMutationProfile,
) -> R<Evidence> {
    if !std::ptr::eq(candidate.plan.verified_module(), proof)
        || candidate.plan.profile() != profile
        || !matches!(
            profile,
            TypedMutationProfile::Pop | TypedMutationProfile::Replace
        )
    {
        return Err(rejected("original proof or selected one-kind plan differs"));
    }
    let check = || -> R<()> {
        candidate.check().map_err(rejected)?;
        descriptors.check()
    };
    check()?;
    let observe = |s: &[A]| {
        check().map_err(|why| why.to_string())?;
        let observed = candidate.observe(s);
        check().map_err(|why| why.to_string())?;
        observed
    };
    let rows = replay(candidate.plan, &candidate.emitted.frame, observe)?;
    original_negative_controls(
        candidate.plan,
        &candidate.emitted.frame,
        &rows,
        "same-held mutation precondition",
        observe,
    )?;
    let k = candidate.plan.max_growth_responses();
    let normal = normal_data(k, candidate.held.bytes.len(), &rows, |a| {
        (&a.elf, a.allocations_consumed, a.unused_allocations)
    })?;
    let all = rows
        .iter()
        .find(|(s, _)| s.len() == k && s.iter().all(|r| *r == A::Available))
        .and_then(|(_, a)| a.as_ref().ok())
        .ok_or_else(|| rejected("normal full row absent"))?;
    let summary = Summary {
        counts: (
            rows.iter().filter(|(s, _)| s.len() == k).count(),
            rows.iter()
                .filter(|(s, a)| s.len() < k && a.is_ok())
                .count(),
            rows.iter()
                .filter(|(s, a)| s.len() < k && a.is_err())
                .count(),
        ),
        normal: all.elf.exit,
        instructions: all.elf.instructions,
        consumption: (all.allocations_consumed, all.unused_allocations),
    };
    check()?;
    Ok(Evidence {
        source_and_cpu: rows,
        normal,
        summary,
    })
}

/// Scoped initial-data evidence for a fresh, still-held original Pop or
/// Replace image. The original controlled physical execution is **still
/// required** before executable Build admission. This is not a native result,
/// publication permit, image or descriptor handle.
pub struct OwnO0SingleMutationHeldPreflightData<'p, 'a> {
    proof: &'p VerifiedSequenceModule,
    route: Route,
    summary: &'a Summary,
    replay: &'a dyn Fn() -> R<()>,
}
impl OwnO0SingleMutationHeldPreflightData<'_, '_> {
    pub fn route(&self) -> Route {
        self.route
    }
    pub fn history_counts(&self) -> (usize, usize, usize) {
        self.summary.counts
    }
    pub fn expected_normal_exit(&self) -> u8 {
        self.summary.normal
    }
    pub fn modeled_instruction_count(&self) -> u64 {
        self.summary.instructions
    }
    pub fn modeled_allocation_consumption(&self) -> (usize, usize) {
        self.summary.consumption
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
    pub fn legacy_file_size_limit(&self) -> u64 {
        4096
    }
    /// Repeat the original source/CPU/owner model and exact descriptor checks
    /// on the same held image; detached proof and route cannot be substituted.
    pub fn check_binding(&self, proof: &VerifiedSequenceModule, route: Route) -> R<()> {
        if !std::ptr::eq(self.proof, proof) || self.route != route {
            return Err(rejected("detached original proof or route"));
        }
        (self.replay)()
    }
}

/// Select the original one-frame Pop/Replace route once, keep the exact fresh
/// private read-only linked image and controlled initial descriptor fixture for
/// the duration of a callback. Neither is accessible to the caller. Every
/// history and original negative control is independently replayed before and
/// after the callback, then private file cleanup completes. No process runs.
pub fn with_experimental_own_single_mutation_held_preflight<'p, T>(
    proof: &'p VerifiedSequenceModule,
    f: impl for<'a> FnOnce(&OwnO0SingleMutationHeldPreflightData<'p, 'a>) -> R<T>,
) -> R<T> {
    let route = classify_experimental_own_original_typed_sequence(proof)
        .map_err(OwnO0Error::RouteRejected)?;
    let profile = match route {
        Route::SinglePop => TypedMutationProfile::Pop,
        Route::SingleReplace => TypedMutationProfile::Replace,
        _ => return Err(OwnO0Error::RouteRejected(
            "original same-held one-kind mutation precondition requires SinglePop or SingleReplace"
                .into(),
        )),
    };
    with_selected_caller(proof, profile, |caller| {
        let candidate = LinkedMutation::new(caller)?;
        let result = (|| -> R<T> {
            let descriptors = Descriptors::new(
                candidate
                    .held
                    .initial_mutation_descriptor_dir()
                    .map_err(rejected)?,
                INPUT,
                "single mutation held preflight",
            )?;
            let evidence = capture(&candidate, &descriptors, proof, profile)?;
            let recheck = || {
                if capture(&candidate, &descriptors, proof, profile)? != evidence {
                    return Err(rejected("fresh same-held original model evidence differs"));
                }
                Ok(())
            };
            let data = OwnO0SingleMutationHeldPreflightData {
                proof,
                route,
                summary: &evidence.summary,
                replay: &recheck,
            };
            data.check_binding(proof, route)?;
            let result = f(&data);
            data.check_binding(proof, route)?;
            descriptors.finish()?;
            result
        })();
        candidate.check()?;
        let closed = candidate.held.readback_and_close()?;
        if closed.bytes != closed.readback {
            return Err("final mutation held readback differs".into());
        }
        Ok(result)
    })
    .map_err(OwnO0Error::RouteRejected)?
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::verify_sequence_module;
    use rable_mir::owned_sequence;
    const POP: &str =
        include_str!("../../../../../../../examples/closed-typed-sequence/pop-status.rb");
    const REPLACE: &str =
        include_str!("../../../../../../../examples/closed-typed-sequence/replace-sample.rb");
    fn proof(s: &str) -> VerifiedSequenceModule {
        verify_sequence_module(
            &owned_sequence::lower_module(&rable_syntax::parse(s).unwrap()).unwrap(),
        )
        .unwrap()
    }

    #[test]
    fn exact_initial_descriptor_tamper_and_detached_same_held_model_no_launch() {
        let p = proof(POP);
        let detached = proof(POP);
        with_selected_caller(&p, TypedMutationProfile::Pop, |caller| {
            let candidate = LinkedMutation::new(caller)?;
            let fixture = Descriptors::new(
                candidate.held.initial_mutation_descriptor_dir().unwrap(),
                INPUT,
                "single mutation held preflight",
            )
            .unwrap();
            let evidence = capture(&candidate, &fixture, &p, TypedMutationProfile::Pop).unwrap();
            assert!(capture(&candidate, &fixture, &detached, TypedMutationProfile::Pop).is_err());
            assert!(capture(&candidate, &fixture, &p, TypedMutationProfile::Replace).is_err());
            let input = &fixture.files[0];
            input.write_all_at(b"X", 0).unwrap();
            assert!(capture(&candidate, &fixture, &p, TypedMutationProfile::Pop).is_err());
            input.write_all_at(&INPUT[..1], 0).unwrap();
            let mut handle = input;
            handle.seek(SeekFrom::Start(1)).unwrap();
            assert!(capture(&candidate, &fixture, &p, TypedMutationProfile::Pop).is_err());
            handle.seek(SeekFrom::Start(0)).unwrap();
            fixture.files[1].write_all_at(b"X", 0).unwrap();
            assert!(fixture.check().is_err());
            fixture.files[1].set_len(0).unwrap();
            let path = fixture.directory.path().join("stdin");
            let alias = fixture.directory.path().join("alias");
            fs::hard_link(&path, &alias).unwrap();
            assert!(fixture.check().is_err());
            fs::remove_file(&alias).unwrap();
            // Same bytes and mode, wrong inode. Retain the actual open original.
            fs::rename(&path, &alias).unwrap();
            let mut replacement = OpenOptions::new()
                .create_new(true)
                .write(true)
                .mode(0o600)
                .open(&path)
                .unwrap();
            replacement.write_all(INPUT).unwrap();
            drop(replacement);
            assert!(fixture.check().is_err());
            fs::remove_file(&path).unwrap();
            fs::rename(&alias, &path).unwrap();
            assert!(
                capture(&candidate, &fixture, &p, TypedMutationProfile::Pop).unwrap() == evidence
            );
            fixture.finish().unwrap();
            candidate.check()?;
            let closed = candidate.held.readback_and_close()?;
            assert_eq!(closed.bytes, closed.readback);
            Ok(())
        })
        .unwrap();
    }

    #[test]
    fn exact_same_result_distinct_old_payload_and_held_source_no_launch() {
        let p = proof(REPLACE);
        let changed = REPLACE.replace("reading:-32768", "reading:-32767");
        assert_ne!(changed, REPLACE);
        let peer = proof(&changed);
        let collect = |p: &VerifiedSequenceModule| {
            with_selected_caller(p, TypedMutationProfile::Replace, |caller| {
                let candidate = LinkedMutation::new(caller)?;
                let fixture = Descriptors::new(
                    candidate.held.initial_mutation_descriptor_dir().unwrap(),
                    INPUT,
                    "single mutation held preflight",
                )
                .unwrap();
                let evidence =
                    capture(&candidate, &fixture, p, TypedMutationProfile::Replace).unwrap();
                fixture.finish().unwrap();
                candidate.check()?;
                let closed = candidate.held.readback_and_close()?;
                assert_eq!(closed.bytes, closed.readback);
                Ok((evidence, closed.bytes))
            })
            .unwrap()
        };
        let (original, a) = collect(&p);
        let (other, b) = collect(&peer);
        assert_eq!(original.summary.normal, 137);
        assert_eq!(other.summary.normal, 137);
        assert_ne!(a, b);
        assert_ne!(original.source_and_cpu, other.source_and_cpu);
        let old_payloads = |evidence: &Evidence| {
            use rable_semantics::{TypedMutationMarkerOutcome as O, TypedMutationSite as S};
            let normal = evidence
                .source_and_cpu
                .iter()
                .find(|(s, _)| s.len() == 1 && s[0] == A::Available)
                .unwrap()
                .1
                .as_ref()
                .unwrap();
            normal
                .boundaries
                .iter()
                .filter(|b| matches!(b.site.site, S::Exit { .. }) && b.site.outcome == O::Some)
                .flat_map(|b| {
                    b.copies
                        .iter()
                        .filter(|c| c.freshly_written.iter().all(|v| *v))
                        .map(|c| c.bytes.clone())
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(old_payloads(&original), vec![vec![0, 128, 1, 137]]);
        assert_eq!(old_payloads(&other), vec![vec![1, 128, 1, 137]]);
    }
}
