//! Original typed-sequence dispatch with exact bound model-data producers.
//! A report is not native execution or publication.
use super::{
    experimental::OwnO0Error,
    experimental_effect::OwnO0EffectObjectRoute,
    single_vector_caller::{linked::Linked, mutation::model_rows},
    typed_mutation_model::{
        OwnO0TypedMutationOutcome, compile_experimental_own_typed_mutation_linked,
    },
    typed_vector_model::{OwnO0TypedVectorOutcome, compile_experimental_own_typed_vector_linked},
};
use crate::{composed_mutation_profile, typed_mutation_profile};
use rable_logic::{
    TypedMutationProfile, VerifiedSequenceModule, lower_byte_sequence_graph,
    prepare_composed_byte_graph, prepare_composed_mutation_graph,
    prepare_composed_mutation_machine_layout, prepare_composed_typed_machine_layout,
    prepare_native_sequence_layout, prepare_typed_machine_layout,
};
use rable_semantics::ResourceFixtureAllocation as A;
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OwnO0OriginalTypedSequenceRoute {
    SingleOrdinary,
    SinglePop,
    SingleReplace,
    SingleMixed,
    ComposedOrdinary,
    ComposedMixed,
}

type Route = OwnO0OriginalTypedSequenceRoute;

/// Select exactly one original route from the authenticated stored module.
/// Selection alone is not admission; one-kind composed mutation keeps the
/// original rejection before any graph, object or runtime preparation.
pub fn classify_experimental_own_original_typed_sequence(
    proof: &VerifiedSequenceModule,
) -> Result<Route, String> {
    match proof.module().functions.len() {
        1 => Ok(
            match typed_mutation_profile::typed_mutation_profile(proof)? {
                None => Route::SingleOrdinary,
                Some(TypedMutationProfile::Pop) => Route::SinglePop,
                Some(TypedMutationProfile::Replace) => Route::SingleReplace,
                Some(TypedMutationProfile::Mixed) => Route::SingleMixed,
            },
        ),
        2.. => {
            if composed_mutation_profile::composed_mixed_mutation_profile(proof)? {
                Ok(Route::ComposedMixed)
            } else {
                Ok(Route::ComposedOrdinary)
            }
        }
        // The original non-single dispatch falls into ordinary layout
        // preparation; do not claim a composed route or admit a zero frame.
        _ => Err("typed-sequence source requires a stored function".into()),
    }
}

/// Nonpublishable finite-model summary. At construction, the selected
/// original plan and its real retained linked image have
/// already passed same-image source/byte/model replay. No bytes, runtime,
/// file, executable token, or native status are retained in this summary.
pub struct OwnO0OriginalTypedSequenceModelReport<'p> {
    proof: &'p VerifiedSequenceModule,
    route: Route,
    max_growth: usize,
    full: usize,
    short_complete: usize,
    short_incomplete: usize,
    modeled_normal_status: u8,
    statuses: BTreeSet<u8>,
}
impl OwnO0OriginalTypedSequenceModelReport<'_> {
    pub fn route(&self) -> Route {
        self.route
    }
    /// Identity of the original proof and route; not a new replay (there are
    /// no linked bytes in this summary).
    pub fn check_proof_identity(
        &self,
        proof: &VerifiedSequenceModule,
        route: Route,
    ) -> Result<(), OwnO0Error> {
        if !std::ptr::eq(self.proof, proof) || self.route != route {
            return Err(OwnO0Error::BindingRejected(
                "original typed-sequence proof or selected route differs".into(),
            ));
        }
        Ok(())
    }
    pub fn max_growth_responses(&self) -> usize {
        self.max_growth
    }
    pub fn history_counts(&self) -> (usize, usize, usize) {
        (self.full, self.short_complete, self.short_incomplete)
    }
    pub fn modeled_normal_status(&self) -> u8 {
        self.modeled_normal_status
    }
    pub fn checked_full_statuses(&self) -> &BTreeSet<u8> {
        &self.statuses
    }
}

fn summarize<'p, 'h>(
    proof: &'p VerifiedSequenceModule,
    route: Route,
    k: usize,
    rows: impl IntoIterator<Item = (&'h [A], Option<u64>)>,
    original_statuses: &BTreeSet<u8>,
) -> Result<OwnO0OriginalTypedSequenceModelReport<'p>, OwnO0Error> {
    let bad =
        || OwnO0Error::BindingRejected("original typed-sequence history extent differs".into());
    if k > 3 {
        return Err(bad());
    }
    let mut full = 0;
    let mut short_complete = 0;
    let mut short_incomplete = 0;
    let mut normal = None;
    let mut masks = BTreeSet::new();
    let mut statuses = BTreeSet::new();
    for (schedule, returned) in rows {
        if schedule.len() > k {
            return Err(bad());
        }
        let mask = schedule.iter().fold(0usize, |n, &response| {
            2 * n + usize::from(response == A::Available)
        });
        if !masks.insert((schedule.len(), mask)) {
            return Err(bad());
        }
        if schedule.len() == k {
            full += 1;
            let status = u8::try_from(returned.ok_or_else(bad)?).map_err(|_| bad())?;
            statuses.insert(status);
            if schedule.iter().all(|&r| r == A::Available) && normal.replace(status).is_some() {
                return Err(bad());
            }
        } else if returned.is_some() {
            short_complete += 1;
        } else {
            short_incomplete += 1;
        }
    }
    if full != 1usize << k
        || short_complete + short_incomplete != (1usize << k) - 1
        || &statuses != original_statuses
    {
        return Err(bad());
    }
    Ok(OwnO0OriginalTypedSequenceModelReport {
        proof,
        route,
        max_growth: k,
        full,
        short_complete,
        short_incomplete,
        modeled_normal_status: normal.ok_or_else(bad)?,
        statuses,
    })
}

fn single_ordinary(
    proof: &VerifiedSequenceModule,
) -> Result<OwnO0OriginalTypedSequenceModelReport<'_>, OwnO0Error> {
    let typed = prepare_native_sequence_layout(proof)
        .map_err(|why| OwnO0Error::RouteRejected(format!("single typed layout: {why:?}")))?;
    let graph = lower_byte_sequence_graph(&typed)
        .map_err(|why| OwnO0Error::RouteRejected(format!("single typed byte graph: {why:?}")))?;
    let plan = prepare_typed_machine_layout(&graph).map_err(|why| {
        OwnO0Error::RouteRejected(format!("single typed machine preparation: {why:?}"))
    })?;
    let image = Linked::new(proof, &plan).map_err(OwnO0Error::BindingRejected)?;
    let rows = image.sealed_rows()?;
    let k = plan.max_growth_responses();
    summarize_single_ordinary(proof, k, &rows)
}

type SingleSummaryRows = [(Vec<A>, Option<(u8, usize)>)];

fn summarize_single_ordinary<'p>(
    proof: &'p VerifiedSequenceModule,
    k: usize,
    rows: &SingleSummaryRows,
) -> Result<OwnO0OriginalTypedSequenceModelReport<'p>, OwnO0Error> {
    let statuses = rows
        .iter()
        .filter(|(s, _)| s.len() == k)
        .filter_map(|(_, returned)| returned.map(|(status, _)| status))
        .collect();
    summarize(
        proof,
        Route::SingleOrdinary,
        k,
        rows.iter()
            .map(|(s, returned)| (s.as_slice(), returned.map(|(status, _)| u64::from(status)))),
        &statuses,
    )
}

fn single_mutation(
    proof: &VerifiedSequenceModule,
    route: Route,
    selected: TypedMutationProfile,
) -> Result<OwnO0OriginalTypedSequenceModelReport<'_>, OwnO0Error> {
    let report = model_rows(proof, selected)?;
    summarize_single_mutation(proof, route, &report)
}

fn summarize_single_mutation<'p>(
    proof: &'p VerifiedSequenceModule,
    route: Route,
    report: &super::single_vector_caller::mutation::MutationRows,
) -> Result<OwnO0OriginalTypedSequenceModelReport<'p>, OwnO0Error> {
    summarize(
        proof,
        route,
        report.growth,
        report
            .rows
            .iter()
            .map(|(schedule, status)| (schedule.as_slice(), *status)),
        &report.statuses,
    )
}

/// Authenticate one original classification before any producer. Ordinary
/// single, single Pop/Replace/Mixed, composed ordinary and composed mixed
/// have exact linked model binders; never prepare a composed source/graph
/// as a substitute for one frame.
/// This cannot replace the original controlled native observation gate.
pub fn validate_experimental_own_original_typed_sequence_model(
    proof: &VerifiedSequenceModule,
) -> Result<OwnO0OriginalTypedSequenceModelReport<'_>, OwnO0Error> {
    let route = classify_experimental_own_original_typed_sequence(proof)
        .map_err(OwnO0Error::RouteRejected)?;
    match route {
        Route::SingleOrdinary => single_ordinary(proof),
        Route::ComposedOrdinary => {
            let graph = prepare_composed_byte_graph(proof).map_err(|e| {
                OwnO0Error::RouteRejected(format!("composed typed byte graph: {e:?}"))
            })?;
            let plan = prepare_composed_typed_machine_layout(&graph).map_err(|e| {
                OwnO0Error::RouteRejected(format!("composed typed machine preparation: {e:?}"))
            })?;
            // This constructor performs the original independent
            // comparator, held readback and immutable same-byte replay.
            let artifact = compile_experimental_own_typed_vector_linked(
                &plan,
                OwnO0EffectObjectRoute::TypedVector,
            )?;
            let report = artifact.report();
            summarize(
                proof,
                route,
                plan.max_growth_responses(),
                report.histories().iter().map(|h| {
                    (
                        h.schedule(),
                        match h.outcome() {
                            OwnO0TypedVectorOutcome::Returned(actual) => Some(actual.elf.exit_arg),
                            OwnO0TypedVectorOutcome::Incomplete { .. } => None,
                        },
                    )
                }),
                report.checked_statuses(),
            )
        }
        Route::ComposedMixed => {
            let graph = prepare_composed_mutation_graph(proof).map_err(|e| {
                OwnO0Error::RouteRejected(format!("composed mutation graph: {e:?}"))
            })?;
            let plan = prepare_composed_mutation_machine_layout(&graph).map_err(|e| {
                OwnO0Error::RouteRejected(format!("composed mutation machine preparation: {e:?}"))
            })?;
            let artifact = compile_experimental_own_typed_mutation_linked(
                &plan,
                OwnO0EffectObjectRoute::TypedMutation,
            )?;
            let report = artifact.report();
            summarize(
                proof,
                route,
                plan.max_growth_responses(),
                report.histories().iter().map(|h| {
                    (
                        h.schedule(),
                        match h.outcome() {
                            OwnO0TypedMutationOutcome::Returned(actual) => {
                                Some(actual.ordinary.elf.exit_arg)
                            }
                            OwnO0TypedMutationOutcome::Incomplete { .. } => None,
                        },
                    )
                }),
                report.checked_statuses(),
            )
        }
        Route::SinglePop => single_mutation(proof, Route::SinglePop, TypedMutationProfile::Pop),
        Route::SingleReplace => {
            single_mutation(proof, Route::SingleReplace, TypedMutationProfile::Replace)
        }
        Route::SingleMixed => {
            single_mutation(proof, Route::SingleMixed, TypedMutationProfile::Mixed)
        }
    }
}

/// Opaque, model-only snapshot of one original single-frame model.
/// The exact original prepared plan and closed image are retained only for
/// the callback's lifetime. There is no raw byte, path, executable capability
/// or conversion accessor. Data capture requires a separate explicit feature.
#[cfg(feature = "own-o0-single-typed-sequence-artifact")]
pub struct OwnO0OriginalSingleTypedSequenceModelArtifact<'p, 'a> {
    report: OwnO0OriginalTypedSequenceModelReport<'p>,
    access: ClosedModelAccess<'a>,
}
#[cfg(feature = "own-o0-single-typed-sequence-artifact")]
impl<'p> OwnO0OriginalSingleTypedSequenceModelArtifact<'p, '_> {
    pub fn report(&self) -> &OwnO0OriginalTypedSequenceModelReport<'p> {
        &self.report
    }
    /// Recheck the original proof and route, then independently replay every
    /// completion and strict prefix on the already-closed immutable bytes.
    /// No new proof classification, code generation, runtime compilation,
    /// linker invocation, host process or publication occurs.
    pub fn check_binding(
        &self,
        proof: &VerifiedSequenceModule,
        route: Route,
    ) -> Result<(), OwnO0Error> {
        self.report.check_proof_identity(proof, route)?;
        (self.access.replay)()
    }
}

/// Construct exactly one selected original single-frame model and keep its
/// source-bound immutable data only inside a callback. The callback may
/// independently replay that same closed data repeatedly. Composed routes
/// have separate existing APIs and are rejected here before any producer.
///
/// The borrowed artifact itself cannot escape the callback:
/// ```compile_fail
/// use rable_codegen::with_experimental_own_original_single_typed_sequence_model_artifact;
/// use rable_logic::VerifiedSequenceModule;
/// fn escape(proof: &VerifiedSequenceModule) {
///     let _escaped = with_experimental_own_original_single_typed_sequence_model_artifact(
///         proof, |artifact| Ok(artifact));
/// }
/// ```
/// The opaque model has no raw image access:
/// ```compile_fail
/// use rable_codegen::with_experimental_own_original_single_typed_sequence_model_artifact;
/// use rable_logic::VerifiedSequenceModule;
/// fn raw(proof: &VerifiedSequenceModule) {
///     let _ = with_experimental_own_original_single_typed_sequence_model_artifact(
///         proof, |artifact| Ok(artifact.bytes()));
/// }
/// ```
#[cfg(feature = "own-o0-single-typed-sequence-artifact")]
pub fn with_experimental_own_original_single_typed_sequence_model_artifact<'p, T>(
    proof: &'p VerifiedSequenceModule,
    f: impl for<'a> FnOnce(
        &OwnO0OriginalSingleTypedSequenceModelArtifact<'p, 'a>,
    ) -> Result<T, OwnO0Error>,
) -> Result<T, OwnO0Error> {
    use super::single_vector_caller::mutation::with_model_artifact;
    let route = classify_experimental_own_original_typed_sequence(proof)
        .map_err(OwnO0Error::RouteRejected)?;
    match route {
        Route::SingleOrdinary => {
            let typed = prepare_native_sequence_layout(proof).map_err(|why| {
                OwnO0Error::RouteRejected(format!("single typed layout: {why:?}"))
            })?;
            let graph = lower_byte_sequence_graph(&typed).map_err(|why| {
                OwnO0Error::RouteRejected(format!("single typed byte graph: {why:?}"))
            })?;
            let plan = prepare_typed_machine_layout(&graph).map_err(|why| {
                OwnO0Error::RouteRejected(format!("single typed machine preparation: {why:?}"))
            })?;
            let k = plan.max_growth_responses();
            Linked::new(proof, &plan)
                .map_err(OwnO0Error::BindingRejected)?
                .with_closed_model(|rows, access| {
                    let report = summarize_single_ordinary(proof, k, rows)?;
                    f(&OwnO0OriginalSingleTypedSequenceModelArtifact { report, access })
                })
        }
        Route::SinglePop | Route::SingleReplace | Route::SingleMixed => {
            let selected = match route {
                Route::SinglePop => TypedMutationProfile::Pop,
                Route::SingleReplace => TypedMutationProfile::Replace,
                Route::SingleMixed => TypedMutationProfile::Mixed,
                _ => unreachable!(),
            };
            with_model_artifact(proof, selected, |rows, access| {
                let report = summarize_single_mutation(proof, route, &rows)?;
                f(&OwnO0OriginalSingleTypedSequenceModelArtifact { report, access })
            })
        }
        Route::ComposedOrdinary | Route::ComposedMixed => Err(OwnO0Error::RouteRejected(
            "original scoped artifact requires exactly one stored function".into(),
        )),
    }
}

#[cfg(feature = "own-o0-single-typed-sequence-nonexec")]
pub(super) mod nonexec;
#[cfg(feature = "own-o0-single-typed-sequence-nonexec")]
pub use nonexec::{OwnO0SingleTypedSequenceCaptureError, OwnO0SingleTypedSequenceOutputDirectory};

#[cfg(feature = "own-o0-single-typed-sequence-nonexec")]
type Capture<'a> = dyn Fn(
        &OwnO0SingleTypedSequenceOutputDirectory,
        &str,
    ) -> Result<(), OwnO0SingleTypedSequenceCaptureError>
    + 'a;

#[cfg(feature = "own-o0-single-typed-sequence-native-preflight")]
pub(super) mod native_preflight;
#[cfg(feature = "own-o0-single-typed-sequence-native-preflight")]
pub use native_preflight::OwnO0SingleTypedSequenceNativePreflightData;

#[cfg(feature = "own-o0-single-mixed-build-data")]
pub(super) mod mixed_build_data;
#[cfg(all(test, feature = "own-o0-single-mixed-build-data"))]
pub(crate) use mixed_build_data::check_mixed_witness_projection;
#[cfg(feature = "own-o0-single-mixed-build-data")]
pub use mixed_build_data::{OwnO0SingleMixedBuildData, OwnO0SingleMixedWitnessCounts};

#[cfg(feature = "own-o0-single-mixed-build")]
pub use super::typed_vector_retained::mixed_build_stage::{
    OwnO0SingleMixedBuildDirectory, OwnO0SingleMixedBuildError,
};
#[cfg(feature = "own-o0-single-mixed-build")]
pub use mixed_build_data::OwnO0SingleMixedBuildReport;

/// Separate explicit original SingleMixed model-only executable Build. It
/// accepts only the authenticated proof and a held private destination, not
/// closed artifact data, a preflight report, replacement ELF or native result.
/// No other typed sequence profile or fallback is selected, and the generated
/// ELF is never run by the compiler. This narrower destination policy is not
/// part of the existing legacy or default CLI.
#[cfg(feature = "own-o0-single-mixed-build")]
pub fn build_experimental_own_single_mixed_model_elf(
    proof: &VerifiedSequenceModule,
    root: &OwnO0SingleMixedBuildDirectory,
    leaf: &str,
) -> Result<OwnO0SingleMixedBuildReport, OwnO0SingleMixedBuildError> {
    use OwnO0SingleMixedBuildError::BindingRejected;
    let destination = root.destination(leaf)?;
    let route = classify_experimental_own_original_typed_sequence(proof)
        .map_err(|why| BindingRejected(OwnO0Error::RouteRejected(why)))?;
    if route != Route::SingleMixed {
        return Err(BindingRejected(OwnO0Error::RouteRejected(
            "original single Mixed model-only Build requires both stored operations in one frame"
                .into(),
        )));
    }
    super::single_vector_caller::mutation::build_mixed(proof, destination)
}

// Private scoped operations are constructed only by the two original
// retained-image families. No raw image or capture closure crosses the
// existing public callback artifact boundary.
#[cfg(feature = "own-o0-single-typed-sequence-artifact")]
pub(super) struct ClosedModelAccess<'a> {
    pub(super) replay: &'a dyn Fn() -> Result<(), OwnO0Error>,
    #[cfg(feature = "own-o0-single-typed-sequence-nonexec")]
    pub(super) capture: &'a Capture<'a>,
    #[cfg(feature = "own-o0-single-typed-sequence-native-preflight")]
    pub(super) native_preflight: &'a dyn Fn() -> Result<native_preflight::NormalData, OwnO0Error>,
    #[cfg(feature = "own-o0-single-mixed-build-data")]
    pub(super) mixed_build_data: Option<&'a mixed_build_data::Replay<'a>>,
}
