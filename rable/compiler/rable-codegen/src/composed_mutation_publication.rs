//! Closed model-only mixed composed mutation publication. Classify every
//! stored exit before selecting this route. One-frame behavior is unchanged;
//! ordinary multi-frame graphs retain their old path and one-kind multi-frame
//! mutation is unsupported. No generated process can follow this model gate.
use super::*;
use crate::{MixedMutationArtifactReport, composed_typed_compare::compare_mixed_all};
use rable_mir::owned_sequence::Exit;
use rable_semantics::ResourceFixtureAllocation as A;
use std::os::unix::fs::PermissionsExt;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Route {
    Ordinary,
    Mixed,
    UnsupportedOneKind,
}
fn classify(proof: &rable_logic::VerifiedSequenceModule) -> Result<Route, String> {
    if proof.module().functions.len() < 2 {
        return Err("composed mutation classification requires multiple functions".into());
    }
    let mut pop = false;
    let mut replace = false;
    for block in proof.module().functions.iter().flat_map(|f| &f.blocks) {
        match block.exit {
            Exit::TryPop { .. } => pop = true,
            Exit::TryReplace { .. } => replace = true,
            _ => (),
        }
    }
    Ok(match (pop, replace) {
        (false, false) => Route::Ordinary,
        (true, true) => Route::Mixed,
        _ => Route::UnsupportedOneKind,
    })
}
/// Classify a multi-function typed sequence without preparing a competing
/// profile. True selects the model-only composed mixed mutation gate; false
/// selects the existing nonmutating composed route. Unsupported mutation
/// graphs fail closed, never retry another profile.
pub fn composed_mixed_mutation_profile(
    verified: &rable_logic::VerifiedSequenceModule,
) -> Result<bool, String> {
    match classify(verified)?{
        Route::Ordinary=>Ok(false),
        Route::Mixed=>Ok(true),
        Route::UnsupportedOneKind=>Err("multi-function typed mutation requires both stored operation kinds; one-kind composed mutation is unsupported".into()),
    }
}

struct ModelMatched<'a, 'p, 'g> {
    candidate: &'a Retained<'p, 'g>,
    report: MixedMutationArtifactReport,
}
impl<'a, 'p, 'g> ModelMatched<'a, 'p, 'g> {
    fn check(candidate: &'a Retained<'p, 'g>) -> Result<Self, String> {
        if candidate.mode != RetainedMode::Model {
            return Err("composed publication requires fresh private model-only image".into());
        }
        candidate.check_bytes()?;
        let k = candidate.plan.max_growth_responses();
        let normal = vec![A::Available; k];
        let mut shorter_complete = 0;
        let mut shorter_incomplete = 0;
        let all = compare_mixed_all(candidate.plan, &candidate.descriptor, |schedule| {
            let observed = candidate.observe(schedule);
            if schedule.len() < k {
                if observed.is_ok() {
                    shorter_complete += 1
                } else {
                    shorter_incomplete += 1;
                }
            }
            observed
        })?;
        let masks = all
            .iter()
            .map(|f| {
                f.schedule
                    .iter()
                    .fold(0usize, |mask, r| 2 * mask + usize::from(*r == A::Available))
            })
            .collect::<BTreeSet<_>>();
        if k > 3
            || all.len() != 1usize << k
            || masks.len() != 1usize << k
            || all.iter().any(|f| f.schedule.len() != k || f.consumed > k)
            || shorter_complete + shorter_incomplete != (1usize << k) - 1
        {
            return Err("composed mutation publication history extent differs".into());
        }
        let expected = all
            .iter()
            .find(|f| f.schedule == normal)
            .ok_or("missing all-available modeled result")?
            .status;
        // Generic shape-independent negatives. No assumption of reachable
        // Some or particular source results in an arbitrary admitted graph.
        if candidate.observe(&vec![A::Available; k + 1]).is_ok() {
            return Err("excess composed mutation history accepted".into());
        }
        let mut altered = candidate.descriptor.clone();
        altered.composed.event_bound ^= 1;
        let mut called = false;
        if compare_mixed_all(candidate.plan, &altered, |_| {
            called = true;
            Err("altered descriptor callback".into())
        })
        .is_ok()
            || called
        {
            return Err("altered composed mutation descriptor accepted".into());
        }
        if compare_mixed_all(candidate.plan, &candidate.descriptor, |schedule| {
            let mut observed = candidate.observe(schedule)?;
            observed.ordinary.elf.exit_arg ^= 1;
            Ok(observed)
        })
        .is_ok()
        {
            return Err("forged composed mutation status accepted".into());
        }
        candidate.check_bytes()?;
        Ok(Self {
            candidate,
            report: MixedMutationArtifactReport {
                modeled_full_histories: all.len(),
                modeled_short_complete: shorter_complete,
                modeled_short_incomplete: shorter_incomplete,
                max_growth_responses: k,
                modeled_normal_status: expected,
            },
        })
    }
    fn publish(self, output: &Path) -> Result<MixedMutationArtifactReport, String> {
        self.candidate.check_bytes()?;
        self.candidate
            .file
            .set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(|e| e.to_string())?;
        self.candidate.check_mode(0o500)?;
        // Atomic publication of that identical original on the destination
        // filesystem. Never overwrites file or symlink (even dangling/late).
        // The output directory is assumed trusted against concurrent hostile
        // edits; this path is not a host sandbox.
        fs::hard_link(&self.candidate.path, output)
            .map_err(|e| format!("cannot publish {}: {e}", output.display()))?;
        Ok(self.report)
    }
}
fn candidate<'p, 'g>(
    plan: &'p PreparedComposedMutationMachineLayout<'g>,
    parent: &Path,
) -> Result<Retained<'p, 'g>, String> {
    let dir = tempfile::tempdir_in(parent).map_err(|e| e.to_string())?;
    Retained::link_original_in(plan, RetainedMode::Model, dir)
}
/// Emit the bounded verified composed mixed mutation graph, comparing all
/// complete and shorter allocation histories on one retained original.
/// This build does not execute the generated ELF.
pub fn build_composed_mixed_mutation_elf(
    proof: &rable_logic::VerifiedSequenceModule,
    output: &Path,
) -> Result<MixedMutationArtifactReport, String> {
    let output = crate::typed_sequence::destination(output)?;
    if !composed_mixed_mutation_profile(proof)? {
        return Err("composed mutation route requires both stored operation kinds".into());
    }
    let graph = rable_logic::prepare_composed_mutation_graph(proof)
        .map_err(|e| format!("composed mutation graph: {e:?}"))?;
    let plan = rable_logic::prepare_composed_mutation_machine_layout(&graph)
        .map_err(|e| format!("composed mutation machine preparation: {e:?}"))?;
    let candidate = candidate(
        &plan,
        output
            .parent()
            .ok_or("composed mutation destination lacks parent")?,
    )?;
    ModelMatched::check(&candidate)?.publish(&output)
}
#[cfg(test)]
fn proof(source: &str) -> rable_logic::VerifiedSequenceModule {
    let module =
        rable_mir::owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
    rable_logic::verify_sequence_module(&module).unwrap()
}

#[test]
fn candidate_composed_mutation_model_only_publication_without_launch() {
    let dir = tempfile::tempdir().unwrap();
    for (i, (source, status)) in [
        (SOURCE.to_owned(), 41),
        (
            SOURCE
                .replace("Sample", "Reading")
                .replace("Peer", "Witness")
                .replace("41", "37")
                .replace("173", "174"),
            37,
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let checked = proof(&source);
        assert_eq!(classify(&checked).unwrap(), Route::Mixed);
        let target = dir.path().join(format!("program-{i}"));
        let report = build_composed_mixed_mutation_elf(&checked, &target).unwrap();
        assert_eq!(
            report,
            MixedMutationArtifactReport {
                modeled_full_histories: 8,
                modeled_short_complete: 4,
                modeled_short_incomplete: 3,
                max_growth_responses: 3,
                modeled_normal_status: status
            }
        );
        let bytes = fs::read(&target).unwrap();
        assert_eq!(&bytes[..4], b"\x7fELF");
        assert_eq!(
            fs::symlink_metadata(&target).unwrap().permissions().mode() & 0o7777,
            0o500
        );
        assert!(build_composed_mixed_mutation_elf(&checked, &target).is_err());
        assert_eq!(fs::read(&target).unwrap(), bytes);
        let dangling = dir.path().join(format!("dangling-{i}"));
        std::os::unix::fs::symlink("missing", &dangling).unwrap();
        assert!(build_composed_mixed_mutation_elf(&checked, &dangling).is_err());
        assert!(fs::symlink_metadata(&dangling).unwrap().is_symlink());
    }
}

#[test]
fn candidate_composed_mutation_rejects_unsupported_and_late_occupants_no_launch() {
    let dir = tempfile::tempdir().unwrap();
    let ordinary = proof(include_str!(
        "../../rable-logic/tests/fixtures/typed_sample_take_return.rb"
    ));
    assert_eq!(classify(&ordinary).unwrap(), Route::Ordinary);
    // Proof-valid composition with Replace only, Pop path replaced by exact
    // element read. Old unsupported one-kind multi-frame behavior retained.
    let one_kind=SOURCE.replace("\r\n","\n").replace("match vec_try_pop(&mut returned){\n        Option::<Sample>::Some(item)=>{let code:u8=item.code;vec_drop(returned);vec_drop(peers);return code;},\n        Option::<Sample>::None=>{vec_drop(returned);vec_drop(peers);return 99;},\n    }","let remaining:Sample=vec_at(&returned,0);let code:u8=remaining.code;vec_drop(returned);vec_drop(peers);return code;");
    let one = proof(&one_kind);
    assert_eq!(classify(&one).unwrap(), Route::UnsupportedOneKind);
    let variable = SOURCE.replace(
        "match vec_try_replace(&mut buffer,0,next)",
        "let idx:u64=0;match vec_try_replace(&mut buffer,idx,next)",
    );
    let dynamic = proof(&variable);
    assert_eq!(classify(&dynamic).unwrap(), Route::Mixed);
    for (i, checked) in [&ordinary, &one, &dynamic].into_iter().enumerate() {
        let output = dir.path().join(format!("rejected-{i}"));
        assert!(build_composed_mixed_mutation_elf(checked, &output).is_err());
        assert!(!output.exists());
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
    let checked = proof(SOURCE);
    let graph = rable_logic::prepare_composed_mutation_graph(&checked).unwrap();
    let plan = rable_logic::prepare_composed_mutation_machine_layout(&graph).unwrap();

    let original = candidate(&plan, dir.path()).unwrap();
    let matched = ModelMatched::check(&original).unwrap();
    let target = dir.path().join("late-occupant");
    fs::write(&target, b"keep").unwrap();
    assert!(matched.publish(&target).is_err());
    assert_eq!(fs::read(&target).unwrap(), b"keep");

    let original = candidate(&plan, dir.path()).unwrap();
    let matched = ModelMatched::check(&original).unwrap();
    let replacement = original.directory.path().join("replacement");
    fs::write(&replacement, &original.bytes).unwrap();
    fs::set_permissions(&replacement, fs::Permissions::from_mode(0o400)).unwrap();
    fs::rename(&replacement, &original.path).unwrap();
    let target = dir.path().join("replaced-image");
    assert!(matched.publish(&target).is_err());
    assert!(!target.exists());
}
