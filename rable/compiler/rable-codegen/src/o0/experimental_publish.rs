//! Explicit publication of one immutable, already independently modeled
//! ordinary own O0 artifact. A different proof, route, or byte sequence
//! cannot be supplied at this boundary. No producer selection or launch.
use super::experimental::{OwnO0Artifact, OwnO0Error, OwnO0Route};
use rable_logic::VerifiedProgram;
use std::{
    fs::{self, OpenOptions},
    io::{Read, Seek, SeekFrom, Write},
    os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt},
    path::Path,
};

/// Publication errors are distinct from source admission or model failures.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OwnO0PublishError {
    BindingRejected(OwnO0Error),
    OutputRejected(String),
}

impl std::fmt::Display for OwnO0PublishError {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::BindingRejected(why) => write!(out, "own O0 publication: {why}"),
            Self::OutputRejected(why) => write!(out, "own O0 publication rejected: {why}"),
        }
    }
}

impl std::error::Error for OwnO0PublishError {}

/// Atomically install an explicitly selected ordinary artifact, without
/// replacing any existing path. The artifact can only be obtained through
/// the proof-bound own producer and its route-specific independent model.
/// Recheck that exact proof instance and route before creating a temporary
/// file, and then compare every staged byte before publishing.
///
/// This is a new non-default, Linux x86-64-only ordinary output boundary.
/// It neither admits a new source profile nor executes the generated image.
/// The caller cannot supply replacement ELF bytes, a linker, or a fallback.
/// The newly modeled WideDirectStack32 route publishes data read-only (0400).
pub fn publish_experimental_own_o0(
    artifact: &OwnO0Artifact<'_>,
    proof: &VerifiedProgram,
    route: OwnO0Route,
    output: &Path,
) -> Result<(), OwnO0PublishError> {
    // This newly admitted route has only independent model evidence.
    // Preserve the established executable contract for earlier routes.
    if route == OwnO0Route::WideDirectStack32 {
        return publish_experimental_own_o0_model_data(artifact, proof, route, output);
    }
    publish_checked(artifact.bytes(), output, || {
        artifact.check_binding(proof, route)
    })
}

/// Model-data publication has the same sealed proof, exact byte readback
/// and no-clobber contract, but never installs an executable permission.
/// The caller cannot select a mode or supply replacement image bytes.
pub(super) fn publish_experimental_own_o0_model_data(
    artifact: &OwnO0Artifact<'_>,
    proof: &VerifiedProgram,
    route: OwnO0Route,
    output: &Path,
) -> Result<(), OwnO0PublishError> {
    publish_checked_mode(
        artifact.bytes(),
        output,
        OrdinaryStagingMode::ModelData,
        || artifact.check_binding(proof, route),
    )
}

/// Atomically install an explicitly selected immutable composed typed
/// mutation artifact. Rebind the original prepared proof and exact route
/// before any staging I/O and again immediately before the no-clobber link.
/// No caller bytes, different mode, execution or fallback may enter.
#[cfg(feature = "own-o0-typed-mutation-model")]
pub fn publish_experimental_own_typed_mutation_linked(
    artifact: &super::typed_mutation_model::OwnO0TypedMutationLinkedArtifact<'_>,
    proof: &rable_logic::PreparedComposedMutationMachineLayout<'_>,
    route: super::experimental_effect::OwnO0EffectObjectRoute,
    output: &Path,
) -> Result<(), OwnO0PublishError> {
    publish_checked(artifact.bytes(), output, || {
        artifact.check_binding(proof, route)
    })
}
/// Explicit finite model-only publication for the original sealed bounded byte
/// resource graph, not the general resource profile or native readiness.
/// Recheck the same graph, retained runtime, independent readback and all
/// modeled histories before staging and immediately before atomic no-clobber
/// publication. The existing own O0 0755-with-umask policy is used, not a
/// promise of legacy resource mode parity. No generated process or fallback.
#[cfg(feature = "own-o0-resource-model")]
pub fn publish_experimental_own_byte_resource_linked(
    artifact: &crate::OwnO0ByteResourceLinkedArtifact<'_, '_, '_>,
    proof: &rable_logic::PreparedBoundedResourceGraph<'_, '_>,
    output: &Path,
) -> Result<(), OwnO0PublishError> {
    publish_checked(artifact.bytes(), output, || artifact.check_binding(proof))
}
/// Original resource profile with an explicitly chosen own O0 producer.
/// Preserve the original output preflight, sealed closed graph admission,
/// complete-history report and 0500/no-clobber publication contract. The
/// immutable artifact also replays all shorter histories, without launch.
#[cfg(feature = "own-o0-resource-model")]
pub fn build_own_resource_profile(
    proof: &rable_logic::VerifiedResourceProgram,
    output: &Path,
) -> Result<crate::ClosedResourceArtifactReport, String> {
    use crate::{ClosedResourceArtifactReport, OwnO0ByteResourceOutcome};
    use rable_logic::{prepare_bounded_resource_graph, prepare_closed_resource_plan};
    let output = profile_destination(output)?;
    let plan = proof
        .execution_plan()
        .map_err(|why| format!("closed resource execution plan: {why:?}"))?;
    let prepared = prepare_closed_resource_plan(plan)
        .map_err(|why| format!("closed resource preparation: {why:?}"))?;
    let graph = prepare_bounded_resource_graph(&prepared)
        .map_err(|why| format!("closed resource graph admission: {why:?}"))?;
    let artifact = crate::compile_experimental_own_byte_resource_linked(&graph)
        .map_err(|why| why.to_string())?;
    let report = artifact.report();
    let width = graph.entry_bound().positive_reserve_sites;
    let (full, _) = report.history_counts();
    if width > 3 || full != 1usize << width {
        return Err("closed resource full modeled history coverage differs".into());
    }
    let mut modeled_events = 0usize;
    let mut modeled_allocation_responses = 0usize;
    let mut modeled_retired_owners = 0usize;
    let mut modeled_return_acceptances = 0usize;
    let mut modeled_all_available_exit = None;
    for history in report
        .histories()
        .iter()
        .filter(|h| h.schedule().len() == width)
    {
        let OwnO0ByteResourceOutcome::Returned {
            result,
            consumed,
            events,
            retired,
            accepted_owners,
        } = history.outcome()
        else {
            return Err("missing complete resource history".into());
        };
        for (sum, add) in [
            (&mut modeled_events, events.len()),
            (&mut modeled_allocation_responses, *consumed),
            (&mut modeled_retired_owners, retired.len()),
            (&mut modeled_return_acceptances, accepted_owners.len()),
        ] {
            *sum = sum
                .checked_add(add)
                .ok_or("closed resource modeled count overflow")?;
        }
        if history
            .schedule()
            .iter()
            .all(|a| *a == rable_semantics::ResourceFixtureAllocation::Available)
            && modeled_all_available_exit.replace(*result).is_some()
        {
            return Err("duplicate all-available resource history".into());
        }
    }
    let summary = ClosedResourceArtifactReport {
        max_positive_reserve_sites: width,
        modeled_histories: full,
        modeled_exit_codes: report.checked_statuses().iter().copied().collect(),
        modeled_events,
        modeled_allocation_responses,
        modeled_retired_owners,
        modeled_return_acceptances,
        modeled_all_available_exit: modeled_all_available_exit
            .ok_or("missing complete resource history")?,
    };
    publish_checked_profile(artifact.bytes(), &output, || artifact.check_binding(&graph))
        .map_err(|why| why.to_string())?;
    Ok(summary)
}

/// Keep the resource profile's original destination checks before preparation.
#[cfg(feature = "own-o0-resource-model")]
fn profile_destination(output: &Path) -> Result<std::path::PathBuf, String> {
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
    Ok(output)
}

/// Distinct original scoped-profile publication authority. Construction
/// always starts with the freshly classified plan and invokes the genuine
/// linked producer exactly once. Public model-data cannot be supplied to it.
#[cfg(feature = "own-o0-scoped-profile")]
struct OriginalScopedPublication<'proof> {
    artifact: crate::OwnO0OriginalScopedLinkedModel<'proof>,
}
#[cfg(feature = "own-o0-scoped-profile")]
impl<'proof> OriginalScopedPublication<'proof> {
    fn new(proof: &'proof crate::OwnO0OriginalScopedPlan<'proof>) -> Result<Self, OwnO0Error> {
        Ok(Self {
            artifact: crate::compile_experimental_own_original_scoped_linked_model(proof)?,
        })
    }

    fn publish(
        self,
        proof: &crate::OwnO0OriginalScopedPlan<'_>,
        output: &Path,
    ) -> Result<crate::ScopedLoanArtifactReport, String> {
        let report = self.artifact.report();
        let k = proof.max_growth_responses();
        let (full, shorter) = report.history_counts();
        if k > 3 || (full, shorter) != (1usize << k, (1usize << k) - 1) {
            return Err("scoped-loan history coverage differs".into());
        }
        // Missing responses may appear only on original shorter inputs. The
        // immutable model seal and fresh replay check all actual source and
        // decoder evidence, including exact statuses and lender chronology.
        for row in report.histories() {
            if row.schedule().len() == k
                && matches!(
                    row.outcome(),
                    crate::OwnO0OriginalScopedOutcome::Missing { .. }
                )
            {
                return Err("full scoped-loan history incomplete".into());
            }
        }
        let summary = crate::ScopedLoanArtifactReport {
            modeled_histories: full,
            shorter_histories: shorter,
            max_growth_responses: k,
            modeled_normal_status: report.normal_status(),
        };
        publish_checked_profile(self.artifact.bytes(), output, || {
            self.artifact.check_binding(proof)
        })
        .map_err(|why| match why {
            OwnO0PublishError::BindingRejected(error) => error.to_string(),
            OwnO0PublishError::OutputRejected(error) => error,
        })?;
        Ok(summary)
    }
}

/// The exact original model-only scoped-loan profile with an explicit own
/// producer. Destination preflight, one source proof, all-stored helper arity
/// selection, complete and shorter linked histories; no fallback or native
/// execution. Only this sealed profile may install these bytes at mode 0500.
#[cfg(feature = "own-o0-scoped-profile")]
pub fn build_own_scoped_loan_profile(
    verified: &rable_logic::VerifiedSequenceModule,
    output: &Path,
) -> Result<crate::ScopedLoanArtifactReport, String> {
    let output = crate::scoped_loan_profile::destination(output)?;
    let graph = rable_logic::prepare_scoped_loan_byte_graph(verified)
        .map_err(|why| format!("scoped-loan byte graph: {why:?}"))?;
    let plan =
        crate::prepare_experimental_own_original_scoped_plan(&graph).map_err(|why| match why {
            OwnO0Error::RouteRejected(message) => message,
            other => other.to_string(),
        })?;
    OriginalScopedPublication::new(&plan)
        .map_err(|why| why.to_string())?
        .publish(&plan, &output)
}

/// Explicit finite model-only publication for a sealed typed Map8 artifact.
/// Recheck the same typed proof and route, caller/runtime correspondence,
/// complete/short/missing-response histories and independent image readback
/// before staging and immediately before atomic no-clobber publication.
/// The own 0755-with-umask policy is not legacy profile mode parity.
/// Neither a legacy Map nor Set route can publish through this wrapper.
#[cfg(feature = "own-o0-typed-heap-map-model")]
pub fn publish_experimental_own_typed_heap_map_linked(
    artifact: &crate::OwnO0TypedHeapMapLinkedArtifact<'_>,
    proof: &rable_logic::heap_map_proof::VerifiedTypedHeapMap,
    route: super::experimental_heap::OwnO0HeapObjectRoute,
    output: &Path,
) -> Result<(), OwnO0PublishError> {
    publish_checked(artifact.bytes(), output, || {
        artifact.check_binding(proof, route)
    })
}

/// Original bounded heap-map profile, explicitly selecting the own producer.
/// One original classified source proof owns either the typed Map8 or the
/// exact minimum-tier legacy graph; no alternate projection or retry.
/// Preserve destination preflight, exact finite report and mode 0500,
/// with a fresh independent replay before staging and immediately pre-link.
/// This does not execute the generated image.
#[cfg(feature = "own-o0-heap-map-profile")]
pub fn build_own_heap_map_profile(
    source: &str,
    output: &Path,
) -> Result<crate::HeapMapArtifactReport, String> {
    use crate::typed_profile_destination::destination;
    use crate::{HeapMapArtifactReport, OwnO0HeapObjectRoute as Route};
    use rable_mir::heap_map_graph::{HeapMapTier, MAX_POSITIVE_RESERVE_SITES};

    fn summary(
        typed: bool,
        tier: HeapMapTier,
        k: usize,
        counts: (usize, usize, usize),
        normal: u8,
        exits: &std::collections::BTreeSet<u8>,
    ) -> Result<HeapMapArtifactReport, String> {
        let (full, short_complete, short_incomplete) = counts;
        if k > tier.max_positive_reserve_sites()
            || full != 1usize << k
            || short_complete.checked_add(short_incomplete) != Some(full - 1)
            || !exits.contains(&normal)
        {
            return Err("heap map source-derived history bounds differ".into());
        }
        Ok(HeapMapArtifactReport {
            typed,
            max_table_slots: tier.max_slots(),
            max_positive_reserve_sites: k,
            modeled_full_histories: full,
            modeled_short_complete: short_complete,
            modeled_short_incomplete: short_incomplete,
            modeled_normal_status: normal,
            modeled_exit_codes: exits.iter().copied().collect(),
        })
    }

    let output = destination(output)?;
    let classified = crate::heap_map_compare::classify_source(source)?;
    if let Some(proof) = classified.typed() {
        // Original selected typed path repeats the destination preflight.
        let output = destination(&output)?;
        let graph = proof.graph();
        let k = graph.positive_reserve_sites();
        if graph.source() != source
            || graph.tier() != HeapMapTier::Slots8
            || k > MAX_POSITIVE_RESERVE_SITES
            || proof.histories().len() != (1usize << (k + 1)) - 1
            || proof.references().len() != proof.histories().len()
        {
            return Err("selected typed map source/tier/proof coverage differs".into());
        }
        // The existing typed binder additionally rechecks its exact typed
        // proof/reference. It cannot retry or select another dialect/tier.
        let artifact =
            crate::compile_experimental_own_typed_heap_map_linked(proof, Route::TypedMap)
                .map_err(|why| why.to_string())?;
        let report = artifact.report();
        let result = summary(
            true,
            report.tier(),
            report.reserve_bound(),
            report.history_counts(),
            report.normal_status(),
            report.checked_statuses(),
        )?;
        publish_checked_profile(artifact.bytes(), &output, || {
            artifact.check_binding(proof, Route::TypedMap)
        })
        .map_err(|why| why.to_string())?;
        return Ok(result);
    }
    super::legacy_heap_map_model::with_selected_legacy_artifact(
        source,
        classified,
        |proof, artifact| {
            let report = artifact.report();
            let result = summary(
                false,
                report.tier(),
                report.reserve_bound(),
                report.history_counts(),
                report.normal_status(),
                report.checked_statuses(),
            )?;
            publish_checked_profile(artifact.bytes(), &output, || {
                artifact.check_binding(proof, Route::LegacyMap)
            })
            .map_err(|why| why.to_string())?;
            Ok(result)
        },
    )
}

/// Explicit finite Text conversion/move/UTF8 model-only publication for its
/// original sealed proof, not Append or full legacy text-profile parity.
/// Replay every source/decoded history and exact runtime/caller/readback
/// before staging and immediately pre-link. The existing own O0 mode
/// 0755-with-umask policy is used, not native readiness or fallback.
#[cfg(feature = "own-o0-typed-text-model")]
pub fn publish_experimental_own_typed_text_linked(
    artifact: &super::typed_text_model::OwnO0TypedTextLinkedArtifact<'_>,
    proof: &rable_logic::PreparedComposedTextMachineLayout<'_>,
    output: &Path,
) -> Result<(), OwnO0PublishError> {
    publish_checked(artifact.bytes(), output, || artifact.check_binding(proof))
}

/// Explicit original text profile with an own O0 producer. One common
/// source classification, distinct sealed Text or Append proofs, no retry.
/// Publish the same independently validated immutable bytes at mode 0500,
/// with a fresh exact replay on each staging boundary. Never execute them.
#[cfg(feature = "own-o0-typed-append-model")]
pub fn build_own_text_profile(
    verified: &rable_logic::VerifiedSequenceModule,
    output: &Path,
) -> Result<crate::TextArtifactReport, String> {
    use crate::{OwnO0TypedAppendOutcome, OwnO0TypedTextOutcome, TextArtifactReport};
    use rable_logic::{prepare_composed_text_append_layout, prepare_composed_text_machine_layout};

    let (graph, append) = crate::composed_text_profile::prepare_text_profile(verified, output)?;
    // The old report counts only full schedules here, not all histories.
    fn report(
        k: usize,
        counts: (usize, usize),
        short_complete: usize,
        normal: u8,
    ) -> Result<TextArtifactReport, String> {
        if k > 3 || counts != (1usize << k, (1usize << k) - 1) || short_complete > counts.1 {
            return Err("text modeled history coverage differs".into());
        }
        Ok(TextArtifactReport {
            modeled_histories: counts.0,
            max_growth_responses: k,
            short_complete,
            short_exhausted: counts.1 - short_complete,
            modeled_normal_status: normal,
        })
    }

    if append {
        let proof = prepare_composed_text_append_layout(&graph)
            .map_err(|why| format!("text append machine layout: {why:?}"))?;
        if proof.capacity_limit() != 64
            || proof.max_growth_responses() > 3
            || prepare_composed_text_machine_layout(&graph).is_ok()
        {
            return Err("append build outside the distinct sealed TextAppend bounds".into());
        }
        let artifact = crate::compile_experimental_own_typed_append_linked(&proof)
            .map_err(|why| why.to_string())?;
        let evidence = artifact.report();
        let k = proof.max_growth_responses();
        let completed = evidence
            .histories()
            .iter()
            .filter(|h| {
                h.schedule().len() < k
                    && matches!(h.outcome(), OwnO0TypedAppendOutcome::Returned(_))
            })
            .count();
        let summary = report(
            k,
            evidence.history_counts(),
            completed,
            evidence.modeled_normal_status(),
        )?;
        publish_checked_profile(artifact.bytes(), output, || artifact.check_binding(&proof))
            .map_err(|why| why.to_string())?;
        return Ok(summary);
    }
    let proof = prepare_composed_text_machine_layout(&graph)
        .map_err(|why| format!("text machine layout: {why:?}"))?;
    let artifact =
        crate::compile_experimental_own_typed_text_linked(&proof).map_err(|why| why.to_string())?;
    let evidence = artifact.report();
    let k = proof.max_growth_responses();
    let completed = evidence
        .histories()
        .iter()
        .filter(|h| {
            h.schedule().len() < k && matches!(h.outcome(), OwnO0TypedTextOutcome::Returned(_))
        })
        .count();
    let summary = report(
        k,
        evidence.history_counts(),
        completed,
        evidence.modeled_normal_status(),
    )?;
    publish_checked_profile(artifact.bytes(), output, || artifact.check_binding(&proof))
        .map_err(|why| why.to_string())?;
    Ok(summary)
}

/// Explicit finite model-only publication for a sealed typed Set8 artifact.
/// Recheck the distinct Set proof and route, measured Set runtime/mode marker,
/// complete/short/missing-response histories (including read-only duplicates)
/// and independent image readback before staging and immediately pre-link.
/// The own 0755-with-umask policy is not legacy profile mode parity.
/// No Map proof, native readiness or fallback is admitted by this wrapper.
#[cfg(feature = "own-o0-typed-heap-set-model")]
pub fn publish_experimental_own_typed_heap_set_linked(
    artifact: &crate::OwnO0TypedHeapSetLinkedArtifact<'_>,
    proof: &rable_logic::heap_map_proof::VerifiedHeapSet,
    route: super::experimental_heap::OwnO0HeapObjectRoute,
    output: &Path,
) -> Result<(), OwnO0PublishError> {
    publish_checked(artifact.bytes(), output, || {
        artifact.check_binding(proof, route)
    })
}

/// Explicit original heap-set profile publication with the original 0500
/// file mode, never the ordinary own route's umask-dependent executable mode.
/// The exact distinct Set proof and immutable image are replayed at both
/// private publication boundaries; no legacy-token forgery or Map conversion.
#[cfg(feature = "own-o0-typed-heap-set-model")]
pub fn publish_own_heap_set_profile_linked(
    artifact: &crate::OwnO0TypedHeapSetLinkedArtifact<'_>,
    proof: &rable_logic::heap_map_proof::VerifiedHeapSet,
    output: &Path,
) -> Result<(), OwnO0PublishError> {
    use super::experimental_heap::OwnO0HeapObjectRoute;
    publish_checked_profile(artifact.bytes(), output, || {
        artifact.check_binding(proof, OwnO0HeapObjectRoute::TypedSet)
    })
}

// Keep this staging operation private to the typed publication wrappers in
// this module. Only immutable bytes from an existing proof-bound artifact
// and that same artifact's exact binding check may enter it. There is no
// public arbitrary-bytes writer and no proof-free publication path. The
// second binding is intentionally immediately before the atomic link.
fn publish_checked(
    bytes: &[u8],
    output: &Path,
    check_binding: impl Fn() -> Result<(), OwnO0Error>,
) -> Result<(), OwnO0PublishError> {
    publish_checked_mode(
        bytes,
        output,
        OrdinaryStagingMode::ExistingExecutable,
        check_binding,
    )
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum OrdinaryStagingMode {
    ExistingExecutable,
    ModelData,
}

fn publish_checked_mode(
    bytes: &[u8],
    output: &Path,
    staging: OrdinaryStagingMode,
    check_binding: impl Fn() -> Result<(), OwnO0Error>,
) -> Result<(), OwnO0PublishError> {
    use OwnO0PublishError::{BindingRejected, OutputRejected};
    check_binding().map_err(BindingRejected)?;
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    // Match the ordinary CLI's same-parent staging and atomic hard-link
    // policy, including dangling symlinks. No destination is opened for
    // writing and a failed link leaves an existing path untouched.
    let temporary = tempfile::Builder::new()
        .prefix(".rable-own-o0-")
        .tempdir_in(parent)
        .map_err(|why| OutputRejected(format!("{}: {why}", parent.display())))?;
    let path = temporary.path().join("program");
    let mut file = OpenOptions::new()
        .read(true)
        .write(true)
        .create_new(true)
        .mode(match staging {
            OrdinaryStagingMode::ExistingExecutable => 0o755,
            OrdinaryStagingMode::ModelData => 0o600,
        })
        .open(&path)
        .map_err(|why| OutputRejected(format!("creating staged ELF: {why}")))?;
    file.write_all(bytes)
        .and_then(|_| file.flush())
        .and_then(|_| file.seek(SeekFrom::Start(0)))
        .map_err(|why| OutputRejected(format!("staging ELF: {why}")))?;
    if staging == OrdinaryStagingMode::ModelData {
        // Strip every execute, write, and group/other permission before
        // readback and publication, independent of umask.
        file.set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|why| OutputRejected(format!("sealing staged model data: {why}")))?;
    }
    let mut readback = vec![0; bytes.len()];
    let mut trailing = [0];
    file.read_exact(&mut readback)
        .map_err(|why| OutputRejected(format!("reading staged ELF: {why}")))?;
    let extra = file
        .read(&mut trailing)
        .map_err(|why| OutputRejected(format!("checking staged ELF extent: {why}")))?;
    if readback.as_slice() != bytes || extra != 0 {
        return Err(OutputRejected(
            "staged ELF differs from exact modeled bytes".into(),
        ));
    }
    let held = file
        .metadata()
        .map_err(|why| OutputRejected(format!("checking staged ELF: {why}")))?;
    let named = fs::symlink_metadata(&path)
        .map_err(|why| OutputRejected(format!("checking staged ELF path: {why}")))?;
    let mode = held.mode();
    let mode_matches = match staging {
        OrdinaryStagingMode::ExistingExecutable => mode & 0o500 == 0o500 && mode & 0o7022 == 0,
        OrdinaryStagingMode::ModelData => mode & 0o7777 == 0o400,
    };
    if !held.is_file()
        || !named.is_file()
        || held.dev() != named.dev()
        || held.ino() != named.ino()
        || held.nlink() != 1
        || named.nlink() != 1
        || held.len() != bytes.len() as u64
        || named.len() != held.len()
        || named.mode() != mode
        || !mode_matches
    {
        return Err(OutputRejected(
            match staging {
                OrdinaryStagingMode::ExistingExecutable => {
                    "staged ELF extent, identity or executable mode differs"
                }
                OrdinaryStagingMode::ModelData => {
                    "staged ELF extent, identity or read-only model-data mode differs"
                }
            }
            .into(),
        ));
    }
    check_binding().map_err(BindingRejected)?;
    if staging == OrdinaryStagingMode::ModelData {
        // Keep the exact held inode and nonexecuting mode attached to the
        // staged name immediately before publication.
        let final_held = file
            .metadata()
            .map_err(|why| OutputRejected(why.to_string()))?;
        let final_named =
            fs::symlink_metadata(&path).map_err(|why| OutputRejected(why.to_string()))?;
        if !final_held.is_file()
            || !final_named.is_file()
            || final_held.dev() != held.dev()
            || final_held.ino() != held.ino()
            || final_named.dev() != held.dev()
            || final_named.ino() != held.ino()
            || final_held.len() != held.len()
            || final_named.len() != held.len()
            || final_held.nlink() != 1
            || final_named.nlink() != 1
            || final_held.mode() & 0o7777 != 0o400
            || final_named.mode() != final_held.mode()
        {
            return Err(OutputRejected(
                "read-only staged model data changed before publication".into(),
            ));
        }
    }
    // No fallible operation follows successful publication. Dropping the
    // private temporary directory only removes its own name for the inode.
    fs::hard_link(&path, output)
        .map_err(|why| OutputRejected(format!("cannot publish {}: {why}", output.display())))?;
    Ok(())
}

// Profile-only private publication. A specific sealed wrapper supplies the
// exact immutable bytes and binding check; no caller mode or bytes API.
// This keeps the original fixed 0500 publication policy independent of umask.
#[cfg(any(
    feature = "own-o0-resource-model",
    feature = "own-o0-typed-heap-set-model",
    feature = "own-o0-typed-append-model",
    feature = "own-o0-heap-map-profile",
    feature = "own-o0-scoped-profile"
))]
fn publish_checked_profile(
    bytes: &[u8],
    output: &Path,
    check_binding: impl Fn() -> Result<(), OwnO0Error>,
) -> Result<(), OwnO0PublishError> {
    use OwnO0PublishError::{BindingRejected, OutputRejected};
    use std::os::unix::fs::{FileExt, PermissionsExt};
    check_binding().map_err(BindingRejected)?;
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let temporary = tempfile::Builder::new()
        .prefix(".rable-own-o0-profile-")
        .permissions(fs::Permissions::from_mode(0o700))
        .tempdir_in(parent)
        .map_err(|why| OutputRejected(why.to_string()))?;
    // mkdir's requested mode is masked by umask. Restore the exact private
    // directory mode before opening it, as in the original scoped publisher.
    fs::set_permissions(temporary.path(), fs::Permissions::from_mode(0o700))
        .map_err(|why| OutputRejected(why.to_string()))?;
    let path = temporary.path().join("program");
    let directory =
        fs::File::open(temporary.path()).map_err(|why| OutputRejected(why.to_string()))?;
    let mut file = OpenOptions::new()
        .read(true)
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&path)
        .map_err(|why| OutputRejected(why.to_string()))?;
    file.write_all(bytes)
        .and_then(|_| file.flush())
        .map_err(|why| OutputRejected(why.to_string()))?;
    file.set_permissions(fs::Permissions::from_mode(0o400))
        .map_err(|why| OutputRejected(why.to_string()))?;
    let check = |mode: u32| -> Result<(), OwnO0PublishError> {
        let check_identity = || -> Result<(), OwnO0PublishError> {
            let held = file
                .metadata()
                .map_err(|why| OutputRejected(why.to_string()))?;
            let named =
                fs::symlink_metadata(&path).map_err(|why| OutputRejected(why.to_string()))?;
            let held_dir = directory
                .metadata()
                .map_err(|why| OutputRejected(why.to_string()))?;
            let named_dir = fs::symlink_metadata(temporary.path())
                .map_err(|why| OutputRejected(why.to_string()))?;
            if !held.is_file()
                || !named.is_file()
                || held.dev() != named.dev()
                || held.ino() != named.ino()
                || held.nlink() != 1
                || named.nlink() != 1
                || held.len() != bytes.len() as u64
                || named.len() != held.len()
                || held.mode() & 0o7777 != mode
                || named.mode() != held.mode()
                || !held_dir.is_dir()
                || !named_dir.is_dir()
                || held_dir.dev() != named_dir.dev()
                || held_dir.ino() != named_dir.ino()
                || held_dir.mode() & 0o7777 != 0o700
                || named_dir.mode() != held_dir.mode()
            {
                return Err(OutputRejected(
                    "retained profile image extent, identity or mode differs".into(),
                ));
            }
            Ok(())
        };
        check_identity()?;
        let mut readback = vec![0; bytes.len()];
        file.read_exact_at(&mut readback, 0)
            .map_err(|why| OutputRejected(why.to_string()))?;
        if readback.as_slice() != bytes {
            return Err(OutputRejected("retained profile image bytes differ".into()));
        }
        check_identity()
    };
    check(0o400)?;
    // Rebind all exact histories on this same sealed image before publication.
    check_binding().map_err(BindingRejected)?;
    check(0o400)?;
    file.set_permissions(fs::Permissions::from_mode(0o500))
        .map_err(|why| OutputRejected(why.to_string()))?;
    check(0o500)?;
    fs::hard_link(&path, output)
        .map_err(|why| OutputRejected(format!("cannot publish {}: {why}", output.display())))?;
    Ok(())
}

#[cfg(all(test, feature = "own-o0-scoped-profile"))]
#[test]
fn original_scoped_publication_requires_exact_plan_and_refuses_late_occupant() {
    use rable_logic::{prepare_scoped_loan_byte_graph, verify_sequence_module};
    const SOURCE: &str = r#"
#[verified] fn look(v:&Vec<u8>) effects [Alloc] ensures{true} {let n:u64=vec_len(v);return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==84}
{let values:Vec<u8>=vec_empty::<u8>();look(&values);vec_drop(values);return 84;}
"#;
    let module =
        rable_mir::owned_sequence::lower_module(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
    let verified = verify_sequence_module(&module).unwrap();
    let graph = prepare_scoped_loan_byte_graph(&verified).unwrap();
    let a = crate::prepare_experimental_own_original_scoped_plan(&graph).unwrap();
    let b = crate::prepare_experimental_own_original_scoped_plan(&graph).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("out");
    let sealed = OriginalScopedPublication::new(&a).unwrap();
    assert!(
        sealed
            .publish(&b, &output)
            .unwrap_err()
            .contains("detached original classified proof")
    );
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
    let sealed = OriginalScopedPublication::new(&a).unwrap();
    fs::write(&output, b"late-occupant").unwrap();
    assert!(
        sealed
            .publish(&a, &output)
            .unwrap_err()
            .contains("cannot publish")
    );
    assert_eq!(fs::read(&output).unwrap(), b"late-occupant");
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
}

#[cfg(all(test, feature = "own-o0-scoped-profile"))]
#[test]
fn original_scoped_profile_shared_publisher_normalizes_restrictive_child_umask() {
    use std::{cell::Cell, os::unix::fs::PermissionsExt, path::PathBuf, process::Command};
    const CHILD: &str = "RABLE_TEST_ORIGINAL_SCOPED_PUBLISH_UMASK_DIR";
    const SOURCE: &str = r#"
#[verified] fn look(v:&Vec<u8>) effects [Alloc] ensures{true} {let n:u64=vec_len(v);return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==84}
{let values:Vec<u8>=vec_empty::<u8>();look(&values);vec_drop(values);return 84;}
"#;
    if let Some(dir) = std::env::var_os(CHILD) {
        // This is a publish-helper regression only. The parent compiler test
        // has already independently replayed the actual original model. The
        // private callback here verifies that exact fixture's readback, not a
        // new source proof or native authority. No ELF is ever launched.
        let proc_status = fs::read_to_string("/proc/self/status").unwrap();
        assert_eq!(
            proc_status
                .lines()
                .find_map(|line| line.strip_prefix("Umask:"))
                .map(str::trim),
            Some("0100")
        );
        let dir = PathBuf::from(dir);
        let fixture = dir.join("modeled-image");
        let bytes = fs::read(&fixture).unwrap();
        let output = dir.join("program");
        let calls = Cell::new(0);
        let check = || {
            calls.set(calls.get() + 1);
            if fs::read(&fixture).ok().as_deref() != Some(bytes.as_slice()) {
                return Err(OwnO0Error::BindingRejected(
                    "test fixture readback differs".into(),
                ));
            }
            Ok(())
        };
        publish_checked_profile(&bytes, &output, check).unwrap();
        assert_eq!(calls.get(), 2);
        assert_eq!(fs::read(&output).unwrap(), bytes);
        assert_eq!(
            fs::symlink_metadata(&output).unwrap().permissions().mode() & 0o7777,
            0o500
        );
        assert!(
            matches!(publish_checked_profile(&bytes, &output, check), Err(OwnO0PublishError::OutputRejected(message)) if message.contains("cannot publish"))
        );
        assert_eq!(calls.get(), 4);
        assert_eq!(fs::read(&output).unwrap(), bytes);
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 2);
        return;
    }

    let module =
        rable_mir::owned_sequence::lower_module(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
    let verified = rable_logic::verify_sequence_module(&module).unwrap();
    let graph = rable_logic::prepare_scoped_loan_byte_graph(&verified).unwrap();
    let plan = crate::prepare_experimental_own_original_scoped_plan(&graph).unwrap();
    let sealed = OriginalScopedPublication::new(&plan).unwrap();
    sealed.artifact.check_binding(&plan).unwrap();
    let report = sealed.artifact.report();
    assert_eq!(report.history_counts(), (1, 0));
    assert_eq!(report.max_growth_responses(), 0);
    assert_eq!(report.normal_status(), 84);
    let bytes = sealed.artifact.bytes();
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("modeled-image"), bytes).unwrap();
    // The test runner's umask is never changed. Only this shell child masks
    // owner-execute on directory creation (0700 becomes 0600). It execs the
    // single named compiler test, not the generated ELF. Other upstream
    // linker/runtime tempdirs are deliberately outside the mask fixture.
    let test = concat!(
        module_path!(),
        "::original_scoped_profile_shared_publisher_normalizes_restrictive_child_umask"
    );
    let test = test.split_once("::").unwrap().1;
    let child = Command::new("/bin/sh")
        .args([
            "-c",
            "umask 0100 && exec \"$@\"",
            "scoped-publication-mode-test",
        ])
        .arg(std::env::current_exe().unwrap())
        .args(["--exact", test, "--test-threads=1"])
        .env(CHILD, dir.path())
        .output()
        .unwrap();
    assert!(
        child.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&child.stdout),
        String::from_utf8_lossy(&child.stderr)
    );
    assert!(String::from_utf8_lossy(&child.stdout).contains("1 passed; 0 failed"));
    let output = dir.path().join("program");
    assert_eq!(fs::read(&output).unwrap(), bytes);
    assert_eq!(
        fs::symlink_metadata(&output).unwrap().permissions().mode() & 0o7777,
        0o500
    );
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 2);
}
