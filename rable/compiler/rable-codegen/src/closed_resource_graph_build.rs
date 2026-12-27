//! Production gate for the narrow closed compositional byte-owner profile.
//! Exact verified graph, fixed runtime, exhaustively checked bounded model
//! histories, then model-only publication without a generated process.
use super::{PreparedGraphFixture, RetainedGraphImage, check, link_graph_candidate_in};
use rable_logic::{
    VerifiedResourceProgram, prepare_bounded_resource_graph, prepare_closed_resource_plan,
};
use std::{collections::BTreeSet, fs, path::Path};

/// Evidence for the exact published image. The modeled counts include every
/// full bounded allocator-response schedule, even schedules with unused
/// suffixes or identical return values. The all-available exit is modeled,
/// not a physical process observation or allocator trace.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClosedResourceArtifactReport {
    pub max_positive_reserve_sites: usize,
    pub modeled_histories: usize,
    pub modeled_exit_codes: Vec<u8>,
    pub modeled_events: usize,
    pub modeled_allocation_responses: usize,
    pub modeled_retired_owners: usize,
    pub modeled_return_acceptances: usize,
    pub modeled_all_available_exit: u8,
}

// Exact model-matched publication marker. No generated process route.
struct ModelMatched<'a, 'g, 'p, 'proof> {
    fixture: &'a PreparedGraphFixture<'g, 'p, 'proof>,
    image: &'a RetainedGraphImage,
    summary: ClosedResourceArtifactReport,
}

fn total(
    histories: &[check::CheckedHistory],
    count: impl Fn(&check::CheckedHistory) -> usize,
) -> Result<usize, String> {
    histories.iter().try_fold(0usize, |sum, history| {
        sum.checked_add(count(history))
            .ok_or_else(|| "closed resource modeled count overflow".into())
    })
}

impl<'a, 'g, 'p, 'proof> ModelMatched<'a, 'g, 'p, 'proof> {
    fn new(
        fixture: &'a PreparedGraphFixture<'g, 'p, 'proof>,
        image: &'a RetainedGraphImage,
    ) -> Result<Self, String> {
        image.check(&fixture.bytes)?;
        let histories = check::all_histories(fixture)?;
        image.check(&fixture.bytes)?;
        let width = fixture.graph.entry_bound().positive_reserve_sites;
        if width > 3 || histories.len() != 1usize << width {
            return Err("closed resource full modeled history coverage differs".into());
        }
        // Binary lexicographic enumeration ends with all Available. The
        // checked history result came from source, then agreed with the
        // independent role reference and actual decoded machine.
        let expected = histories
            .last()
            .ok_or("missing complete resource history")?
            .result;
        let summary = ClosedResourceArtifactReport {
            max_positive_reserve_sites: width,
            modeled_histories: histories.len(),
            modeled_exit_codes: histories
                .iter()
                .map(|h| h.result)
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect(),
            modeled_events: total(&histories, |h| h.events.len())?,
            modeled_allocation_responses: total(&histories, |h| h.consumed)?,
            modeled_retired_owners: total(&histories, |h| h.retired.len())?,
            modeled_return_acceptances: total(&histories, |h| h.accepted.len())?,
            modeled_all_available_exit: expected,
        };
        Ok(Self {
            fixture,
            image,
            summary,
        })
    }

    fn publish(self, output: &Path) -> Result<ClosedResourceArtifactReport, String> {
        self.image.change_mode(&self.fixture.bytes, 0o400, 0o500)?;
        fs::hard_link(&self.image.path, output)
            .map_err(|e| format!("cannot publish {}: {e}", output.display()))?;
        Ok(self.summary)
    }
}

/// Build a Linux x86-64 ELF for the exact verified, bounded closed
/// compositional `Vec<u8>` graph. The public caller cannot select a runtime,
/// allocation schedule, machine image, frame descriptor or host input.
/// The exact original ELF must pass every finite modeled history before
/// same-filesystem no-clobber publication. No generated process is executed
/// during compilation. This is not a general machine-code equivalence proof,
/// security audit, or claim about any physical allocation path.
pub fn build_closed_resource_elf(
    proof: &VerifiedResourceProgram,
    output: &Path,
) -> Result<ClosedResourceArtifactReport, String> {
    let name = output
        .file_name()
        .ok_or("closed resource output must name a file")?;
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let parent = fs::canonicalize(parent).map_err(|e| e.to_string())?;
    let output = parent.join(name);
    match fs::symlink_metadata(&output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    let plan = proof
        .execution_plan()
        .map_err(|why| format!("closed resource execution plan: {why:?}"))?;
    let prepared = prepare_closed_resource_plan(plan)
        .map_err(|why| format!("closed resource preparation: {why:?}"))?;
    let graph = prepare_bounded_resource_graph(&prepared)
        .map_err(|why| format!("closed resource graph admission: {why:?}"))?;
    let directory = tempfile::tempdir_in(&parent).map_err(|e| e.to_string())?;
    let (fixture, image) = link_graph_candidate_in(&graph, directory)?;
    ModelMatched::new(&fixture, &image)?.publish(&output)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::{MetadataExt, PermissionsExt};

    #[test]
    fn public_resource_model_marker_rejects_changed_held_image_and_no_clobber() {
        let source = include_str!("../../../examples/closed-resource/fresh-reader.rb");
        let program =
            rable_mir::resource_program::lower_source(&rable_syntax::parse(source).unwrap())
                .unwrap();
        let proof = rable_logic::verify_resource_program(&program).unwrap();
        let plan = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
        let graph = prepare_bounded_resource_graph(&plan).unwrap();
        let outer = tempfile::tempdir().unwrap();
        let output = outer.path().join("output");
        for variation in 0..5 {
            let private = tempfile::tempdir_in(outer.path()).unwrap();
            let (fixture, image) = link_graph_candidate_in(&graph, private).unwrap();
            let matched = ModelMatched::new(&fixture, &image).unwrap();
            assert_eq!(image.file.metadata().unwrap().mode() & 0o7777, 0o400);
            assert_eq!(matched.summary.modeled_all_available_exit, 173);
            match variation {
                0 => image
                    .file
                    .set_permissions(fs::Permissions::from_mode(0o500))
                    .unwrap(),
                1 => {
                    image
                        .file
                        .set_permissions(fs::Permissions::from_mode(0o600))
                        .unwrap();
                    let mut changed = fixture.bytes.clone();
                    changed[0] ^= 1;
                    fs::write(&image.path, changed).unwrap();
                    image
                        .file
                        .set_permissions(fs::Permissions::from_mode(0o400))
                        .unwrap();
                }
                2 => {
                    fs::rename(&image.path, image.path.with_extension("held")).unwrap();
                    fs::write(&image.path, &fixture.bytes).unwrap();
                    fs::set_permissions(&image.path, fs::Permissions::from_mode(0o400)).unwrap();
                }
                3 => {
                    let old = image.path.with_extension("held");
                    fs::rename(&image.path, &old).unwrap();
                    std::os::unix::fs::symlink(old, &image.path).unwrap();
                }
                4 => {
                    fs::write(&output, b"existing").unwrap();
                }
                _ => unreachable!(),
            }
            assert!(matched.publish(&output).is_err());
            if variation == 4 {
                assert_eq!(fs::read(&output).unwrap(), b"existing");
            } else {
                assert!(!output.exists());
            }
        }
    }
}
