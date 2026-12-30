//! Original scoped-loan model-data observation and immutable same-image
//! replay. The distinct opt-in original model API retains the one classified
//! sealed plan and all source/reference/actual histories. No native-ready,
//! publication, path or fallback authority; the narrow direct-exclusive
//! API remains separate. Uses the actual source-selected caller and runtime.
#[cfg(feature = "own-o0-scoped-original-model")]
use super::{experimental::OwnO0Error, experimental_scoped::OwnO0ScopedObjectRoute};
use super::{
    typed_resource_abi::{TypedProfile, TypedResourceAbi},
    typed_scoped_descriptor::{SingleDescriptor, exhausted, pair, single},
    typed_text_loan_reloc::Candidate,
    typed_vector_retained::{FUEL, Retained},
    typed_vector_runtime_binding::{RuntimeCorrespondence, bind_fixed_runtime, bind_startup},
};
use crate::scoped_loan_compare::{
    StoredLoanArity, classify_stored_loan_arity, compare_complete, compare_pair,
    compare_reference_graph, compare_shorter_prefix,
};
use rable_logic::{
    ComposedByteCompletion, ComposedByteReport, PreparedScopedLoanByteGraph,
    PreparedScopedLoanMachineLayout, PreparedScopedPairMachineLayout, SequenceByteError,
    evaluate_scoped_loan_byte_graph, prepare_scoped_loan_machine_layout,
    prepare_scoped_pair_machine_layout,
};
#[cfg(test)]
use rable_logic::{VerifiedSequenceModule, prepare_scoped_loan_byte_graph, verify_sequence_module};
use rable_mir::owned_sequence::{MAX_WORK, Value};
use rable_semantics::{
    PairMachineObservation, PairMachinePlan, ResourceFixtureAllocation as A,
    ScopedMachineObservation, model_closed_scoped_pair_elf, model_closed_scoped_typed_elf,
    owned_sequence_reference::{Incomplete, ModuleCompletion, run_module},
    resource_reference::ReserveResponse as R,
};

type ResultOf<T> = Result<T, String>;

enum Plan<'a> {
    Single(PreparedScopedLoanMachineLayout<'a>),
    Pair(PreparedScopedPairMachineLayout<'a>),
}
impl<'a> Plan<'a> {
    fn new(graph: &'a PreparedScopedLoanByteGraph<'a>) -> ResultOf<Self> {
        let plan = match classify_stored_loan_arity(graph) {
            StoredLoanArity::Single => Self::Single(
                prepare_scoped_loan_machine_layout(graph)
                    .map_err(|why| format!("scoped-loan machine preparation: {why:?}"))?,
            ),
            StoredLoanArity::Pair => Self::Pair(
                prepare_scoped_pair_machine_layout(graph)
                    .map_err(|why| format!("scoped-loan pair machine preparation: {why:?}"))?,
            ),
            StoredLoanArity::Unsupported => return Err(
                "scoped-loan requires a homogeneous graph of direct one- or two-loan Unit helpers"
                    .into(),
            ),
        };
        let (cap, events) = match &plan {
            Self::Single(p) => (p.capacity_limit(), p.event_bound()),
            Self::Pair(p) => (p.capacity_limit(), p.event_bound()),
        };
        if cap != 64 || graph.max_growth_responses() > 3 || events > 4096 {
            return Err("scoped-loan machine bounds differ".into());
        }
        Ok(plan)
    }
    fn profile(&self) -> TypedProfile<'_> {
        match self {
            Self::Single(p) => TypedProfile::Loan(p),
            Self::Pair(p) => TypedProfile::Pair(p),
        }
    }
    fn graph(&self) -> &PreparedScopedLoanByteGraph<'_> {
        match self {
            Self::Single(p) => p.graph(),
            Self::Pair(p) => p.graph(),
        }
    }
    fn arity(&self) -> StoredLoanArity {
        match self {
            Self::Single(_) => StoredLoanArity::Single,
            Self::Pair(_) => StoredLoanArity::Pair,
        }
    }
}
enum Descriptor {
    Single(Box<SingleDescriptor>),
    Pair(Box<PairMachinePlan>),
}

/// Original model observation. An incomplete history carries the exact
/// source/reference prefix and decoder diagnosis, not partial decoded
/// borrower/restoration evidence.
#[derive(Debug, Eq, PartialEq)]
pub enum OwnO0OriginalScopedOutcome {
    Single(Box<ScopedMachineObservation>),
    Pair(Box<PairMachineObservation>),
    // Source/reference prefix and precise exhaustion classification only.
    // The existing decoder does NOT export a partial machine owner trace.
    Missing { consumed: usize, diagnostic: String },
}
use OwnO0OriginalScopedOutcome as Outcome;

/// The exact supplied allocation schedule, independent source/reference
/// chronology and complete actual decoded Single or Pair evidence.
#[derive(Debug, Eq, PartialEq)]
pub struct OwnO0OriginalScopedHistory {
    schedule: Vec<A>,
    source: ComposedByteReport,
    outcome: Outcome,
}
use OwnO0OriginalScopedHistory as History;

#[cfg(feature = "own-o0-scoped-original-model")]
impl OwnO0OriginalScopedHistory {
    pub fn schedule(&self) -> &[A] {
        &self.schedule
    }
    pub fn source_history(&self) -> &ComposedByteReport {
        &self.source
    }
    pub fn outcome(&self) -> &OwnO0OriginalScopedOutcome {
        &self.outcome
    }
}
#[derive(Debug, Eq, PartialEq)]
struct Report {
    arity: StoredLoanArity,
    full: usize,
    shorter: usize,
    normal: u8,
    runtime: RuntimeCorrespondence,
    rows: Vec<History>,
}

fn bind(
    candidate: &Candidate<'_, '_>,
    runtime: &[u8],
    image: &[u8],
) -> ResultOf<RuntimeCorrespondence> {
    candidate.validate_fixed_runtime(runtime)?;
    candidate.bind_linked_image(image)?;
    bind_startup(image)?;
    bind_fixed_runtime(runtime, image)
}

fn observe(
    plan: &Plan<'_>,
    candidate: &Candidate<'_, '_>,
    runtime: &[u8],
    image: &[u8],
    check: impl Fn() -> ResultOf<()>,
) -> ResultOf<Report> {
    // The descriptor validates exact candidate profile/proof identity and
    // captures actual ET_REL call/marker offsets, not source-only fake edges.
    let descriptor = match plan {
        Plan::Single(p) => Descriptor::Single(Box::new(single(candidate, p)?)),
        Plan::Pair(p) => Descriptor::Pair(Box::new(pair(candidate, p)?)),
    };
    check()?;
    let facts = bind(candidate, runtime, image)?;
    let graph = plan.graph();
    let k = graph.max_growth_responses();
    let mut rows = Vec::new();
    let mut full = 0;
    let mut shorter = 0;
    let mut normal = None;
    for len in 0..=k {
        for mask in 0..(1usize << len) {
            let logical = (0..len)
                .map(|i| {
                    if mask & (1 << i) == 0 {
                        R::Denied
                    } else {
                        R::Available
                    }
                })
                .collect::<Vec<_>>();
            let schedule = logical
                .iter()
                .map(|r| match r {
                    R::Denied => A::Denied,
                    R::Available => A::Available,
                })
                .collect::<Vec<_>>();
            let source = evaluate_scoped_loan_byte_graph(graph, &logical);
            let reference = run_module(graph.verified_module().module(), &logical, MAX_WORK as u64)
                .map_err(|why| format!("scoped-loan independent reference: {why:?}"))?;
            compare_reference_graph(graph, &source, &reference)?;
            if len < k {
                compare_shorter_prefix(graph, &logical, &source, k)?;
                shorter += 1;
            } else {
                full += 1;
            }
            check()?;
            // Observe the actual machine bytes for every original schedule.
            // A prior rejection never retries the other arity.
            let actual = match (plan, &descriptor) {
                (Plan::Single(p), Descriptor::Single(d)) => model_closed_scoped_typed_elf(
                    image, FUEL, &d.plan, &d.helpers, &d.edges, &schedule,
                )
                .and_then(|o| {
                    if let ComposedByteCompletion::Returned(status) = source.completion {
                        compare_complete(p, &d.plan, &source, &o, status)?;
                        if !o.loans.is_empty() {
                            let mut wrong = o.clone();
                            wrong.loans[0].binding.owner ^= 1;
                            if compare_complete(p, &d.plan, &source, &wrong, status).is_ok() {
                                return Err("altered single decoded owner accepted".into());
                            }
                        }
                    }
                    Ok(Outcome::Single(Box::new(o)))
                }),
                (Plan::Pair(p), Descriptor::Pair(d)) => {
                    model_closed_scoped_pair_elf(image, FUEL, d, &schedule).and_then(|o| {
                        if let ComposedByteCompletion::Returned(status) = source.completion {
                            compare_pair(p, d, &source, &o, status)?;
                            if !o.packets.is_empty() {
                                let mut wrong = o.clone();
                                wrong.packets[0].binding.identities.swap(0, 1);
                                if compare_pair(p, d, &source, &wrong, status).is_ok() {
                                    return Err(
                                        "altered pair ordered lender packet accepted".into()
                                    );
                                }
                            }
                            if !o.hidden_returns.is_empty() {
                                let mut wrong = o.clone();
                                wrong.hidden_returns[0].identities.swap(0, 1);
                                if compare_pair(p, d, &source, &wrong, status).is_ok() {
                                    return Err("altered pair hidden return order accepted".into());
                                }
                            }
                        }
                        Ok(Outcome::Pair(Box::new(o)))
                    })
                }
                _ => return Err("scoped-loan descriptor variant differs".into()),
            };
            check()?;
            let outcome = match source.completion {
                ComposedByteCompletion::Returned(status) => {
                    if source
                        .responses_consumed
                        .checked_add(source.unused_responses)
                        != Some(len)
                        || !source.live.is_empty()
                        || !reference.live.is_empty()
                        || reference.completion
                            != ModuleCompletion::Returned(Some(Value::U8(status)))
                    {
                        return Err("scoped-loan independent completion differs".into());
                    }
                    if len == k && mask == (1usize << k) - 1 && normal.replace(status).is_some() {
                        return Err("duplicate normal scoped-loan status".into());
                    }
                    actual?
                }
                ComposedByteCompletion::Stopped {
                    error: SequenceByteError::MissingResponse,
                    ..
                } => {
                    if len == k
                        || source.responses_consumed != len
                        || source.unused_responses != 0
                        || reference.completion
                            != ModuleCompletion::Incomplete(Incomplete::MissingReserveResponse)
                    {
                        return Err("scoped-loan unexpected incomplete source history".into());
                    }
                    match actual {
                        Err(diagnostic) if exhausted(&diagnostic) => Outcome::Missing {
                            consumed: len,
                            diagnostic,
                        },
                        _ => return Err("scoped-loan wrong bounded exhaustion".into()),
                    }
                }
                _ => return Err("scoped-loan nonordinary source completion".into()),
            };
            rows.push(History {
                schedule,
                source,
                outcome,
            });
        }
    }
    check()?;
    if bind(candidate, runtime, image)? != facts
        || full != 1usize << k
        || shorter != (1usize << k) - 1
        || rows.len() != full + shorter
    {
        return Err("scoped-loan runtime or history coverage differs".into());
    }
    Ok(Report {
        arity: plan.arity(),
        full,
        shorter,
        normal: normal.ok_or("no scoped-loan normal result")?,
        runtime: facts,
        rows,
    })
}

/// The original classified source graph and selected machine layout are
/// retained by this sealed plan. A separately prepared plan, even over
/// the same graph, is not the same proof identity. No caller-supplied route.
#[cfg(feature = "own-o0-scoped-original-model")]
pub struct OwnO0OriginalScopedPlan<'a> {
    plan: Plan<'a>,
}

#[cfg(feature = "own-o0-scoped-original-model")]
impl OwnO0OriginalScopedPlan<'_> {
    pub fn route(&self) -> OwnO0ScopedObjectRoute {
        match &self.plan {
            Plan::Single(_) => OwnO0ScopedObjectRoute::ScopedLoan,
            Plan::Pair(_) => OwnO0ScopedObjectRoute::ScopedPair,
        }
    }

    pub fn max_growth_responses(&self) -> usize {
        self.plan.graph().max_growth_responses()
    }
}

#[cfg(feature = "own-o0-scoped-original-model")]
impl std::fmt::Debug for OwnO0OriginalScopedPlan<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0OriginalScopedPlan")
            .field("route", &self.route())
            .field("max_growth_responses", &self.max_growth_responses())
            .finish_non_exhaustive()
    }
}

/// Exactly one original all-stored-signature classification followed by
/// exactly the selected sealed machine preparation. No alternate route,
/// fallback, detached layout or broader admission.
#[cfg(feature = "own-o0-scoped-original-model")]
pub fn prepare_experimental_own_original_scoped_plan<'a>(
    graph: &'a PreparedScopedLoanByteGraph<'a>,
) -> Result<OwnO0OriginalScopedPlan<'a>, OwnO0Error> {
    Ok(OwnO0OriginalScopedPlan {
        plan: Plan::new(graph).map_err(OwnO0Error::RouteRejected)?,
    })
}

#[cfg(feature = "own-o0-scoped-original-model")]
fn model_binding(reason: &str) -> OwnO0Error {
    OwnO0Error::BindingRejected(format!("own O0 original scoped-loan model: {reason}"))
}

/// Compact seal for report coverage and runtime correspondence. Full
/// actual history is held only once and re-observed independently on replay.
#[cfg(feature = "own-o0-scoped-original-model")]
#[derive(Debug, Eq, PartialEq)]
struct ReportSeal {
    arity: StoredLoanArity,
    full: usize,
    shorter: usize,
    normal: u8,
    runtime: RuntimeCorrespondence,
    rows: usize,
}
#[cfg(feature = "own-o0-scoped-original-model")]
impl ReportSeal {
    fn from_report(report: &Report) -> Self {
        Self {
            arity: report.arity,
            full: report.full,
            shorter: report.shorter,
            normal: report.normal,
            runtime: report.runtime,
            rows: report.rows.len(),
        }
    }
}

/// Original scoped-loan finite model evidence. The report retains the
/// exact sealed classified proof identity and each actual full/prefix
/// history, but offers no image, path, executable or publication authority.
#[cfg(feature = "own-o0-scoped-original-model")]
#[derive(Debug)]
pub struct OwnO0OriginalScopedModelReport<'proof> {
    proof: &'proof OwnO0OriginalScopedPlan<'proof>,
    report: Report,
}
#[cfg(feature = "own-o0-scoped-original-model")]
impl OwnO0OriginalScopedModelReport<'_> {
    pub fn route(&self) -> OwnO0ScopedObjectRoute {
        self.proof.route()
    }

    /// Original profile counts: complete input schedules, and all shorter
    /// schedules (both completed and incomplete), NOT the number of returns.
    pub fn history_counts(&self) -> (usize, usize) {
        (self.report.full, self.report.shorter)
    }

    pub fn normal_status(&self) -> u8 {
        self.report.normal
    }

    pub fn max_growth_responses(&self) -> usize {
        self.proof.max_growth_responses()
    }

    pub fn histories(&self) -> &[OwnO0OriginalScopedHistory] {
        &self.report.rows
    }

    /// Exact trusted plain runtime correspondence: functions, PC32,
    /// ABS32, ABS32S, STATE bytes, unwind relocation inventory.
    pub fn runtime_correspondence_counts(&self) -> (usize, usize, usize, usize, u64, usize) {
        let runtime = self.report.runtime;
        (
            runtime.functions,
            runtime.relative,
            runtime.absolute,
            runtime.signed_absolute,
            runtime.state_bytes,
            runtime.unwind_relocations,
        )
    }

    pub fn check_binding(&self, proof: &OwnO0OriginalScopedPlan<'_>) -> Result<(), OwnO0Error> {
        if !std::ptr::eq(self.proof, proof)
            || self.report.arity != proof.plan.arity()
            || self.report.full != 1usize << proof.max_growth_responses()
            || self.report.shorter != self.report.full - 1
            || self.report.rows.len() != self.report.full + self.report.shorter
        {
            return Err(model_binding(
                "detached original classified proof or finite coverage differs",
            ));
        }
        Ok(())
    }
}

/// Construct the single genuine caller and link the original trusted plain
/// runtime exactly once. The caller proof, held readonly file and runtime are
/// passed together; no caller bytes or external linker/path appear in the API.
#[cfg(feature = "own-o0-scoped-original-model")]
fn with_new_linked_candidate<T>(
    proof: &OwnO0OriginalScopedPlan<'_>,
    finish: impl FnOnce(&Candidate<'_, '_>, Vec<u8>, Retained) -> Result<T, OwnO0Error>,
) -> Result<T, OwnO0Error> {
    let abi = TypedResourceAbi::new(proof.plan.profile()).map_err(OwnO0Error::RouteRejected)?;
    let candidate = Candidate::build(&abi).map_err(OwnO0Error::RouteRejected)?;
    candidate.check(&abi).map_err(OwnO0Error::BindingRejected)?;
    let runtime = crate::buffer_link::compile_buffer_runtime(false, false)
        .map_err(OwnO0Error::BindingRejected)?;
    candidate
        .validate_fixed_runtime(&runtime)
        .map_err(OwnO0Error::BindingRejected)?;
    let held = Retained::link(candidate.object(), &runtime).map_err(OwnO0Error::BindingRejected)?;
    finish(&candidate, runtime, held)
}

/// Original report-only route, separate from the direct-exclusive a1fb
/// API. Independently validate the one held original image and checked
/// readback/cleanup, then discard its bytes.
#[cfg(feature = "own-o0-scoped-original-model")]
pub fn validate_experimental_own_original_scoped_model<'proof>(
    proof: &'proof OwnO0OriginalScopedPlan<'proof>,
) -> Result<OwnO0OriginalScopedModelReport<'proof>, OwnO0Error> {
    with_new_linked_candidate(proof, |candidate, runtime, held| {
        let report = observe(&proof.plan, candidate, &runtime, &held.bytes, || {
            held.check()
        })
        .map_err(OwnO0Error::ModelRejected)?;
        let (bytes, readback) = held
            .readback_and_close_scoped()
            .map_err(OwnO0Error::BindingRejected)?;
        if bytes != readback {
            return Err(model_binding("original scoped image readback differs"));
        }
        let bound = OwnO0OriginalScopedModelReport { proof, report };
        bound.check_binding(proof)?;
        Ok(bound)
    })
}

/// Immutable, read-only original scoped-loan model data. The type is not
/// accepted by any publisher or native API. All source, runtime and image
/// evidence is sealed/private and the original source plan remains borrowed.
#[cfg(feature = "own-o0-scoped-original-model")]
pub struct OwnO0OriginalScopedLinkedModel<'proof> {
    proof: &'proof OwnO0OriginalScopedPlan<'proof>,
    original_proof: &'proof OwnO0OriginalScopedPlan<'proof>,
    caller: Box<[u8]>,
    runtime: Box<[u8]>,
    original_runtime: Box<[u8]>,
    bytes: Box<[u8]>,
    readback: Box<[u8]>,
    report: OwnO0OriginalScopedModelReport<'proof>,
    seal: ReportSeal,
}
#[cfg(feature = "own-o0-scoped-original-model")]
impl std::fmt::Debug for OwnO0OriginalScopedLinkedModel<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0OriginalScopedLinkedModel")
            .field("byte_len", &self.bytes.len())
            .field("route", &self.route())
            .field("history_counts", &self.report.history_counts())
            .finish_non_exhaustive()
    }
}

#[cfg(feature = "own-o0-scoped-original-model")]
impl<'proof> OwnO0OriginalScopedLinkedModel<'proof> {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn report(&self) -> &OwnO0OriginalScopedModelReport<'proof> {
        &self.report
    }

    pub fn route(&self) -> OwnO0ScopedObjectRoute {
        self.proof.route()
    }

    /// Fresh independent observation of all original complete and shorter
    /// schedules on the exact retained image. Reconstruct the genuine caller
    /// from the SAME selected proof, verify its exact bytes and independently
    /// bind the startup/runtime. No classification, plan preparation, relink,
    /// private inode, external machine bytes or new execution authority.
    pub fn check_binding(&self, proof: &OwnO0OriginalScopedPlan<'_>) -> Result<(), OwnO0Error> {
        self.report.check_binding(proof)?;
        if !std::ptr::eq(self.proof, proof)
            || !std::ptr::eq(self.original_proof, proof)
            || self.bytes.is_empty()
            || self.bytes != self.readback
            || self.runtime != self.original_runtime
            || ReportSeal::from_report(&self.report.report) != self.seal
        {
            return Err(model_binding(
                "retained classified proof, image, runtime or report seal differs",
            ));
        }
        let abi =
            TypedResourceAbi::new(proof.plan.profile()).map_err(OwnO0Error::BindingRejected)?;
        let candidate = Candidate::build(&abi).map_err(OwnO0Error::BindingRejected)?;
        candidate.check(&abi).map_err(OwnO0Error::BindingRejected)?;
        if candidate.object() != &*self.caller {
            return Err(model_binding("retained original scoped caller differs"));
        }
        let replay = observe(&proof.plan, &candidate, &self.runtime, &self.bytes, || {
            if self.bytes != self.readback {
                return Err("retained original scoped image readback differs".into());
            }
            Ok(())
        })
        .map_err(OwnO0Error::BindingRejected)?;
        if replay != self.report.report || ReportSeal::from_report(&replay) != self.seal {
            return Err(model_binding(
                "independent original scoped histories differ from retained report",
            ));
        }
        Ok(())
    }
}

/// Produce immutable model-data after two independent observations of the
/// exact SAME held file, then final checked readback/cleanup and another
/// replay on the in-memory bytes. There is only one prepared original plan
/// and one link. This is not a native-ready or publication artifact.
#[cfg(feature = "own-o0-scoped-original-model")]
pub fn compile_experimental_own_original_scoped_linked_model<'proof>(
    proof: &'proof OwnO0OriginalScopedPlan<'proof>,
) -> Result<OwnO0OriginalScopedLinkedModel<'proof>, OwnO0Error> {
    with_new_linked_candidate(proof, |candidate, runtime, held| {
        let report = observe(&proof.plan, candidate, &runtime, &held.bytes, || {
            held.check()
        })
        .map_err(OwnO0Error::ModelRejected)?;
        let replay = observe(&proof.plan, candidate, &runtime, &held.bytes, || {
            held.check()
        })
        .map_err(OwnO0Error::BindingRejected)?;
        if report != replay {
            return Err(model_binding(
                "same held original scoped image replay differs",
            ));
        }
        drop(replay);
        let seal = ReportSeal::from_report(&report);
        let (bytes, readback) = held
            .readback_and_close_scoped()
            .map_err(OwnO0Error::BindingRejected)?;
        let runtime = runtime.into_boxed_slice();
        let data = OwnO0OriginalScopedLinkedModel {
            proof,
            original_proof: proof,
            caller: candidate.object().to_vec().into_boxed_slice(),
            original_runtime: runtime.clone(),
            runtime,
            bytes: bytes.into_boxed_slice(),
            readback: readback.into_boxed_slice(),
            report: OwnO0OriginalScopedModelReport { proof, report },
            seal,
        };
        data.check_binding(proof)?;
        Ok(data)
    })
}
// Challenge actual linked bytes independently of the readback equality:
// changing both copies must not bypass the source/caller, startup or
// measured plain runtime binder.
#[cfg(test)]
fn reject_mutated_linked_bytes(
    candidate: &Candidate<'_, '_>,
    runtime: &[u8],
    bytes: &[u8],
) -> ResultOf<()> {
    use object_reader::{Object, ObjectSection, ObjectSymbol, SymbolKind, read::elf::ElfFile64};
    let offset = |raw: &[u8], name: &str| {
        let elf = ElfFile64::<object_reader::Endianness>::parse(raw).unwrap();
        let symbol = elf
            .symbols()
            .find(|symbol| symbol.name() == Ok(name))
            .unwrap();
        let section = elf
            .section_by_index(symbol.section_index().unwrap())
            .unwrap();
        usize::try_from(section.file_range().unwrap().0 + symbol.address() - section.address())
            .unwrap()
    };
    let state = {
        let elf = ElfFile64::<object_reader::Endianness>::parse(runtime).unwrap();
        elf.symbols()
            .find(|symbol| symbol.kind() == SymbolKind::Data && symbol.is_definition())
            .unwrap()
            .name()
            .unwrap()
            .to_owned()
    };
    let mut wrong = bytes.to_vec();
    for at in [
        offset(bytes, "rable_main"),
        offset(bytes, "_start") + 1,
        offset(bytes, "rable_buffer_write"),
        offset(bytes, &state) + 512,
    ] {
        wrong[at] ^= 1;
        if bind(candidate, runtime, &wrong).is_ok() {
            return Err(
                "paired mutated original linked caller/startup/runtime bytes accepted".into(),
            );
        }
        wrong[at] ^= 1;
    }
    Ok(())
}

#[cfg(test)]
fn retained_observation(verified: &VerifiedSequenceModule) -> ResultOf<Report> {
    let graph = prepare_scoped_loan_byte_graph(verified)
        .map_err(|why| format!("scoped-loan byte graph: {why:?}"))?;
    let plan = Plan::new(&graph)?;
    let abi = TypedResourceAbi::new(plan.profile())?;
    let candidate = Candidate::build(&abi)?;
    candidate.check(&abi)?;
    let runtime = crate::buffer_link::compile_buffer_runtime(false, false)?;
    candidate.validate_fixed_runtime(&runtime)?;
    let held = Retained::link(candidate.object(), &runtime)?;
    let first = observe(&plan, &candidate, &runtime, &held.bytes, || held.check())?;
    let (bytes, readback) = held.readback_and_close_scoped()?;
    reject_mutated_linked_bytes(&candidate, &runtime, &bytes)?;
    // Private model-only replay after checked cleanup, no second link.
    let replay = observe(&plan, &candidate, &runtime, &bytes, || {
        if bytes != readback {
            return Err("retained exact image readback differs".into());
        }
        Ok(())
    })?;
    if first != replay {
        return Err("original same-image scoped-loan replay differs".into());
    }
    Ok(first)
}

#[cfg(test)]
fn proof(source: &str) -> VerifiedSequenceModule {
    let module =
        rable_mir::owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
    verify_sequence_module(&module).unwrap()
}

#[cfg(test)]
const SHARED: &str = r#"
#[verified] fn look(v:&Vec<u8>) effects [Alloc] ensures{true} {let n:u64=vec_len(v);return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==84}
{let values:Vec<u8>=vec_empty::<u8>();look(&values);vec_drop(values);return 84;}
"#;
#[cfg(test)]
const SHARED_PAIR: &str = r#"
#[verified] fn look(a:&Vec<u8>,b:&Vec<i16>) effects [Alloc] ensures{true}
{let n:u64=vec_len(a);let m:u64=vec_len(b);return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==82}
{let a:Vec<u8>=vec_empty::<u8>();let b:Vec<i16>=vec_empty::<i16>();look(&a,&b);vec_drop(a);vec_drop(b);return 82;}
"#;
#[cfg(test)]
const REPEAT_REVERSE: &str = r#"
#[verified] fn append(a:&mut Vec<i16>,b:&Vec<u8>) effects [Alloc] ensures{true}
{let n:u64=vec_len(b);let room:bool=vec_try_reserve(a,1);if room{let pushed:bool=vec_try_push(a,-319);}else{}return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==175}
{let mut a:Vec<i16>=vec_empty::<i16>();let b:Vec<u8>=vec_empty::<u8>();append(&mut a,&b);
let mut c:Vec<i16>=vec_empty::<i16>();let d:Vec<u8>=vec_empty::<u8>();append(&mut c,&d);
vec_drop(a);vec_drop(b);vec_drop(c);vec_drop(d);return 175;}
"#;
#[cfg(test)]
const EXCLUSIVE_PAIR: &str = r#"
#[verified] fn append(a:&mut Vec<i16>,b:&mut Vec<u8>) effects [Alloc] ensures{true}
{let room:bool=vec_try_reserve(a,1);if room{let pushed:bool=vec_try_push(a,-319);}else{}
let room2:bool=vec_try_reserve(b,1);if room2{let pushed2:bool=vec_try_push(b,121);}else{}return;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==151}
{let mut a:Vec<i16>=vec_empty::<i16>();let mut b:Vec<u8>=vec_empty::<u8>();append(&mut a,&mut b);
vec_drop(a);vec_drop(b);return 151;}
"#;

#[cfg(test)]
fn assert_report(source: &str, arity: StoredLoanArity, k: usize, normal: u8) -> Report {
    let verified = proof(source);
    let r = retained_observation(&verified).unwrap();
    assert_eq!(r.arity, arity);
    assert_eq!(
        (r.full, r.shorter, r.normal),
        (1usize << k, (1usize << k) - 1, normal)
    );
    assert_eq!(
        r.runtime,
        RuntimeCorrespondence {
            functions: 8,
            relative: 131,
            absolute: 16,
            signed_absolute: 18,
            state_bytes: 520,
            unwind_relocations: 8
        }
    );
    r
}

#[test]
fn original_single_shared_nested_and_shorter_histories_same_image_no_launch() {
    let shared = assert_report(SHARED, StoredLoanArity::Single, 0, 84);
    let Outcome::Single(o) = &shared.rows[0].outcome else {
        panic!("shared loan absent")
    };
    assert_eq!(o.loans.len(), 2);
    assert_eq!(o.loans[0].binding, o.loans[1].binding);
    let nested = crate::typed_sequence_kernel::SCOPED_MODEL_SOURCE
        .replace("-32768", "-32761")
        .replace("32767", "32763")
        .replace("42", "45");
    let r = assert_report(&nested, StoredLoanArity::Single, 3, 45);
    assert!(
        r.rows
            .iter()
            .any(|row| row.schedule.len() < 3 && matches!(row.outcome, Outcome::Single(_)))
    );
    assert!(
        r.rows
            .iter()
            .any(|row| matches!(row.outcome, Outcome::Missing { .. }))
    );
    let Outcome::Single(o) = &r.rows.last().unwrap().outcome else {
        panic!("nested loan absent")
    };
    assert!(o.loans.len() >= 6);
}

#[test]
fn original_pair_shared_reverse_exclusive_and_shorter_histories_same_image_no_launch() {
    let mixed = include_str!("../../tests/fixtures/o0_typed_pair.rb")
        .replace("-123", "-121")
        .replace("42", "46");
    for (source, k, normal) in [
        (SHARED_PAIR, 0, 82),
        (REPEAT_REVERSE, 2, 175),
        (EXCLUSIVE_PAIR, 2, 151),
        (&mixed, 2, 46),
    ] {
        let r = assert_report(source, StoredLoanArity::Pair, k, normal);
        let Outcome::Pair(o) = &r.rows.last().unwrap().outcome else {
            panic!("pair loan absent")
        };
        assert_eq!(o.packets.len(), 2 * o.hidden_returns.len());
        assert!(!o.hidden_returns.is_empty());
        for packet in &o.packets {
            assert_ne!(packet.binding.identities[0], packet.binding.identities[1]);
        }
    }
}

#[test]
fn original_observer_preserves_narrow_a1fb_direct_exclusive_artifact_no_launch() {
    use super::{
        experimental_scoped::OwnO0ScopedObjectRoute,
        typed_scoped_model::{OwnO0ScopedLoanOutcome, compile_experimental_own_scoped_loan_linked},
    };
    let source = include_str!("../../../../examples/closed-typed-sequence/scoped-loan-status.rb")
        .replace("-321", "-317")
        .replace("173", "159");
    let verified = proof(&source);
    let graph = prepare_scoped_loan_byte_graph(&verified).unwrap();
    let plan = prepare_scoped_loan_machine_layout(&graph).unwrap();
    let detached = prepare_scoped_loan_machine_layout(&graph).unwrap();
    let route = OwnO0ScopedObjectRoute::ScopedLoan;
    let narrow = compile_experimental_own_scoped_loan_linked(&plan, route).unwrap();
    assert!(narrow.check_binding(&detached, route).is_err());
    let original = retained_observation(&verified).unwrap();
    assert_eq!(
        (original.full, original.shorter, original.normal),
        (2, 1, 159)
    );
    assert_eq!(narrow.report().history_counts(), (2, 1));
    assert_eq!(original.rows.len(), narrow.report().histories().len());
    for (row, old) in original.rows.iter().zip(narrow.report().histories()) {
        assert_eq!(row.schedule.as_slice(), old.schedule());
        assert_eq!(&row.source, old.source_history());
        match (&row.outcome, old.outcome()) {
            (Outcome::Single(actual), OwnO0ScopedLoanOutcome::Returned(expected)) => {
                assert_eq!(actual, expected)
            }
            (
                Outcome::Missing {
                    consumed,
                    diagnostic,
                },
                OwnO0ScopedLoanOutcome::Incomplete {
                    consumed: old_count,
                    diagnostic: old_diagnostic,
                },
            ) => {
                assert_eq!((consumed, diagnostic), (old_count, old_diagnostic));
            }
            _ => panic!("narrow a1fb and original observer evidence differ"),
        }
    }
}
#[test]
fn original_mixed_stored_arity_alias_and_detached_descriptor_refuse_no_link() {
    let mixed = SHARED_PAIR
        .replace("#[verified] fn main", "#[verified] fn one(v:&Vec<u8>) effects [Alloc] ensures{true} {let n:u64=vec_len(v);return;}\n#[verified] fn main")
        .replace("look(&a,&b);", "look(&a,&b);one(&a);");
    // Dormant stored helper signatures participate as well. A classifier
    // driven by only the executed call history would incorrectly select Pair.
    let dormant = mixed.replace("one(&a);", "");
    for source in [&mixed, &dormant] {
        let verified = proof(source);
        let graph = prepare_scoped_loan_byte_graph(&verified).unwrap();
        assert_eq!(
            classify_stored_loan_arity(&graph),
            StoredLoanArity::Unsupported
        );
        assert!(matches!(Plan::new(&graph), Err(why) if why.contains("homogeneous graph")));
    }
    let alias = SHARED_PAIR
        .replace("Vec<i16>", "Vec<u8>")
        .replace("vec_empty::<i16>()", "vec_empty::<u8>()")
        .replace("look(&a,&b)", "look(&a,&a)");
    assert!(
        rable_mir::owned_sequence::lower_module(&rable_syntax::parse(&alias).unwrap()).is_err()
    );
    let verified = proof(SHARED_PAIR);
    let graph = prepare_scoped_loan_byte_graph(&verified).unwrap();
    let original = prepare_scoped_pair_machine_layout(&graph).unwrap();
    let detached = prepare_scoped_pair_machine_layout(&graph).unwrap();
    let abi = TypedResourceAbi::new(TypedProfile::Pair(&original)).unwrap();
    let candidate = Candidate::build(&abi).unwrap();
    assert!(pair(&candidate, &detached).is_err());
    assert!(prepare_scoped_loan_machine_layout(&graph).is_err());
}

#[cfg(all(test, feature = "own-o0-scoped-original-model"))]
#[test]
fn original_scoped_linked_model_rejects_paired_proof_report_runtime_and_image_mutations_no_launch()
{
    use object_reader::{Object, ObjectSection, ObjectSymbol, SymbolKind, read::elf::ElfFile64};
    let verified = proof(EXCLUSIVE_PAIR);
    let graph = prepare_scoped_loan_byte_graph(&verified).unwrap();
    let plan = prepare_experimental_own_original_scoped_plan(&graph).unwrap();
    let detached = prepare_experimental_own_original_scoped_plan(&graph).unwrap();
    let mut model = compile_experimental_own_original_scoped_linked_model(&plan).unwrap();
    let offset = |raw: &[u8], name: &str| {
        let elf = ElfFile64::<object_reader::Endianness>::parse(raw).unwrap();
        let symbol = elf
            .symbols()
            .find(|symbol| symbol.name() == Ok(name))
            .unwrap();
        let section = elf
            .section_by_index(symbol.section_index().unwrap())
            .unwrap();
        usize::try_from(section.file_range().unwrap().0 + symbol.address() - section.address())
            .unwrap()
    };
    let state = {
        let elf = ElfFile64::<object_reader::Endianness>::parse(&*model.runtime).unwrap();
        elf.symbols()
            .find(|symbol| symbol.kind() == SymbolKind::Data && symbol.is_definition())
            .unwrap()
            .name()
            .unwrap()
            .to_owned()
    };
    let reject = |model: &OwnO0OriginalScopedLinkedModel<'_>| {
        assert!(matches!(
            model.check_binding(&plan),
            Err(OwnO0Error::BindingRejected(_))
        ));
    };
    assert!(model.check_binding(&detached).is_err());
    // Even paired detached public-facing proof identities do not substitute
    // the retained original proof instance.
    model.proof = &detached;
    model.report.proof = &detached;
    reject(&model);
    assert!(model.check_binding(&detached).is_err());
    model.proof = &plan;
    model.report.proof = &plan;
    let original_caller = offset(&model.caller, "rable_main");
    let caller = offset(model.bytes(), "rable_main");
    model.caller[original_caller] ^= 1;
    model.bytes[caller] ^= 1;
    model.readback[caller] ^= 1;
    reject(&model);
    model.caller[original_caller] ^= 1;
    model.bytes[caller] ^= 1;
    model.readback[caller] ^= 1;
    let writer = offset(&model.runtime, "rable_buffer_write");
    model.runtime[writer] ^= 1;
    model.original_runtime[writer] ^= 1;
    reject(&model);
    model.runtime[writer] ^= 1;
    model.original_runtime[writer] ^= 1;
    // Paired image/readback mutations cannot bypass independent link and
    // runtime correspondence by agreeing with each other.
    for at in [
        caller,
        offset(model.bytes(), "_start") + 1,
        offset(model.bytes(), "rable_buffer_write"),
        offset(model.bytes(), &state) + 512,
    ] {
        model.bytes[at] ^= 1;
        model.readback[at] ^= 1;
        reject(&model);
        model.bytes[at] ^= 1;
        model.readback[at] ^= 1;
    }
    // A compact seal agrees with the altered summary, but real replay
    // on identical bytes still rejects the paired value alteration.
    model.report.report.normal ^= 1;
    model.seal.normal ^= 1;
    reject(&model);
    model.report.report.normal ^= 1;
    model.seal.normal ^= 1;
    let mutate_return = |report: &mut Report| {
        let row = report
            .rows
            .iter_mut()
            .find(|h| h.schedule == [A::Available, A::Available])
            .unwrap();
        let Outcome::Pair(observed) = &mut row.outcome else {
            panic!("missing completed pair")
        };
        observed.packets[0].binding.identities.swap(0, 1);
        observed.hidden_returns[0].identities.swap(0, 1);
        assert_eq!(observed.machine.elf.exit, 151);
    };
    mutate_return(&mut model.report.report);
    reject(&model);
    mutate_return(&mut model.report.report);
    let mutate_pending = |report: &mut Report| {
        let row = report
            .rows
            .iter_mut()
            .find(|h| h.schedule.is_empty())
            .unwrap();
        let Outcome::Missing {
            consumed,
            diagnostic,
        } = &mut row.outcome
        else {
            panic!("missing exact pending response")
        };
        *consumed ^= 1;
        if diagnostic.ends_with(" changed") {
            diagnostic.truncate(diagnostic.len() - " changed".len());
        } else {
            diagnostic.push_str(" changed");
        }
    };
    mutate_pending(&mut model.report.report);
    reject(&model);
    mutate_pending(&mut model.report.report);
    model.check_binding(&plan).unwrap();
}
