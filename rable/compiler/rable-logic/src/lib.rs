//! Conservative proof admission for typed Rable MIR. See `PROOFS.md`.
pub mod bulk_prefix_rule;
mod bulk_stream_loop;
pub mod canonical_pure;
pub mod declared_read_paths;
mod file_validator;
pub mod heap_map_proof;
pub use file_validator::{
    FileBindingStage, FileValidatorProofError, VerifiedFileValidator, verify_file_validator,
};
pub mod file_fold;
mod file_prefix;
pub mod file_prefix_composite;
pub mod file_prefix_composite_reference;
pub mod file_prefix_rule;
pub use file_prefix::{
    FilePrefixBindingStage, FilePrefixProofError, VerifiedFilePrefix, verify_file_prefix,
};
pub mod file_validator_rule;
pub use bulk_stream_loop::{
    BulkStreamProofError, VerifiedBulkStreamLoop, verify_bounded_bulk_stream,
};
mod byte_buffer;
mod byte_utf8;
pub use byte_buffer::{
    ByteBufferError, FileObservationMismatch, ObservationMismatch, ProofFileNormalObservation,
    ProofFileOpenObservation, ProofFileOpenOutcome, ProofFileReadObservation, ProofFileReadOutcome,
    ProofNormalObservation, ProofReadOutcome, ProofValue, ProofWriteObservation,
    VerifiedByteBuffer, VerifiedFileBuffer, verify_byte_buffer, verify_byte_buffer_file,
    verify_byte_buffer_multi,
};
mod finite_byte_image;
pub use finite_byte_image::{FiniteByteImageError, check_finite_byte_image};
mod finite_byte_stdio;
pub use finite_byte_stdio::{FiniteByteStdioError, check_finite_byte_stdio};
mod finite_byte_relation;
pub use finite_byte_relation::{
    FiniteByteRelationError, FiniteByteRelationReport, check_finite_byte_relation,
};
mod line_abi;
mod line_exit;
pub use line_exit::{LineExitError, LineExitProof, prove_line_exit};
mod line_output_abi;
mod line_output_fields;
mod line_report_status;
pub use line_output_abi::{LineOutputAbiError, LineOutputAbiProof, prepare_line_output_abi};
pub use line_report_status::{
    LineReportStatusError, LineReportStatusProof, REPORT_WRITE_FAILED, prove_line_report_status,
};
mod pure_byte_io;
mod pure_line_io;
mod pure_line_output;
pub mod pure_prefix_continuation;
mod pure_stream_reference;
mod pure_stream_transition;
pub use line_abi::{LineAbiError, LineAbiObservation, LineAbiProof, prepare_line_abi};
pub use line_output_fields::{
    LineOutputFieldError, LineOutputFieldProof, LineOutputFieldReferenceError,
    prove_line_output_fields,
};
pub use pure_byte_io::{
    PathError as PureByteIoPathError, PureByteIoError, VerifiedPureByteIo, verify_pure_byte_io,
};
pub use pure_line_io::{
    LineIoProof, LineIoReferenceError, LineIoReferenceResult, verify_pure_line_io,
};
pub use pure_line_output::{
    LineOutputError, LineOutputObservation, LineOutputProof, LineOutputReferenceError,
    LineOutputValue, LineOutputWriteObservation, verify_pure_line_output,
};
pub use pure_stream_reference::{CopyStreamState, StreamScalar, StreamTransitionReferenceError};
pub use pure_stream_transition::{
    PrivateStreamAbi, StreamTransitionError, VerifiedStreamTransition,
    verify_pure_stream_transition,
};
mod calls;
mod composed_byte_sequence;
mod composed_typed_machine_layout;
pub use composed_typed_machine_layout::{
    ComposedMachineAbi, ComposedMachineCall, ComposedMachineFrame, ComposedMachineLayoutError,
    ComposedMachineMarker, ComposedMachinePhase, ComposedMachineSite, ComposedMutationSite,
    PreparedComposedMutationMachineLayout, PreparedComposedTypedMachineLayout,
    prepare_composed_mutation_machine_layout, prepare_composed_typed_machine_layout,
};
mod composed_text_machine_layout;
pub use composed_text_machine_layout::{
    PreparedComposedTextAppendLayout, PreparedComposedTextMachineLayout, TextMachineAbi,
    TextMachineCall, TextMachineConversion, TextMachineFrame, TextMachineLayoutError,
    TextMachineMarker, TextMachinePhase, TextMachineRole, TextMachineSite, TextMachineSlot,
    TextMachineValidation, prepare_composed_text_append_layout,
    prepare_composed_text_machine_layout,
};
mod engine;
pub use composed_byte_sequence::{
    ComposedByteBlock, ComposedByteCompletion, ComposedByteEvent, ComposedByteExit,
    ComposedByteFrame, ComposedByteInstruction, ComposedByteOwner, ComposedBytePreparationError,
    ComposedByteReport, ComposedByteReturn, ComposedByteStep, PreparedComposedByteGraph,
    PreparedComposedMutationGraph, PreparedComposedTextGraph, PreparedScopedLoanByteGraph,
    ScopedByteArgument, ScopedByteCallArg, evaluate_composed_byte_graph,
    evaluate_composed_mutation_graph, evaluate_composed_text_graph,
    evaluate_scoped_loan_byte_graph, prepare_composed_byte_graph, prepare_composed_mutation_graph,
    prepare_composed_text_graph, prepare_scoped_loan_byte_graph,
};
mod native_sequence_graph;
pub use native_sequence_graph::{
    ByteMutationBlock,
    // Retain the prior model-only names; these are not native admission types.
    ByteMutationBlock as ByteReplaceBlock,
    ByteMutationEvent,
    ByteMutationEvent as ByteReplaceEvent,
    ByteMutationExit,
    ByteMutationExit as ByteReplaceExit,
    ByteMutationPreparationError,
    ByteMutationPreparationError as ByteReplacePreparationError,
    ByteMutationReport,
    ByteMutationReport as ByteReplaceReport,
    ByteMutationStep,
    ByteMutationStep as ByteReplaceStep,
    ByteSequenceBlock,
    ByteSequenceCompletion,
    ByteSequenceEvent,
    ByteSequenceExit,
    ByteSequenceInstruction,
    ByteSequenceOperand,
    ByteSequenceReport,
    ByteSequenceStep,
    PackedSequenceCopy,
    PreparedByteMixedGraph,
    PreparedBytePopGraph,
    PreparedByteReplaceGraph,
    PreparedByteSequenceGraph,
    evaluate_byte_mixed_graph,
    evaluate_byte_pop_graph,
    evaluate_byte_replace_graph,
    evaluate_byte_sequence_graph,
    lower_byte_sequence_graph,
    prepare_byte_mixed_graph,
    prepare_byte_pop_graph,
    prepare_byte_replace_graph,
};
mod native_sequence_layout;
pub use native_sequence_layout::{
    NativeSequenceLayout, NativeSequenceLayoutError, NativeSequenceLeaf, PreparedNativeSequence,
    prepare_native_sequence_layout,
};
mod composed_text_append;
mod composed_text_append_machine;
pub use composed_text_append_machine::{
    PreparedComposedTextAppendSites, TextAppendMachineCoverage, TextAppendMachineSite,
    TextAppendRole, prepare_composed_text_append_sites,
};
mod native_sequence_transactions;
pub use composed_text_append::{ComposedTextAppend, TextAppendOutcome, model_composed_text_append};
pub use native_sequence_transactions::{
    SequenceByteError, SequenceByteReserve, SequenceByteSnapshot, SequenceByteTransactions,
    TypedByteOwnerSnapshot,
};
mod typed_mutation_machine_layout;
pub use typed_mutation_machine_layout::{
    PreparedTypedMutationMachineLayout, TypedMutationCallGuard, TypedMutationCallSite,
    TypedMutationExitKind, TypedMutationExitOperation, TypedMutationExitSite,
    TypedMutationLayoutError, TypedMutationMachineSite, TypedMutationMarker,
    TypedMutationMarkerOutcome, TypedMutationPrimitive, TypedMutationProfile,
    prepare_typed_mixed_machine_layout, prepare_typed_pop_machine_layout,
    prepare_typed_replace_machine_layout,
};
mod typed_machine_layout;
pub use typed_machine_layout::{
    PreparedTypedMachineLayout, TypedMachineLayoutError, TypedMachineRole, TypedMachineSlot,
    prepare_typed_machine_layout,
};
pub mod owned;
mod owned_sequence;
pub use owned_sequence::{
    CanonicalSequenceHistory, CanonicalTypedSequenceError, LoanBinding, LoanPlace,
    OwnedSequenceProofError, SequenceGrowthDecision, SequenceGrowthOutcome, SequenceModuleArgument,
    SequenceModuleEvent, SequenceModuleObservation, SequenceModuleProofError, SequenceModuleResult,
    SequenceModuleSite, SequenceNormalObservation, SequenceOwnerSnapshot, SequenceSite,
    TextConversionKind, VerifiedCanonicalTypedSequence, VerifiedOwnedSequence,
    VerifiedSequenceModule, verify_canonical_typed_sequence, verify_owned_sequence,
    verify_sequence_module,
};
pub mod portable;
pub mod read_prefix_rule;
mod replay;
mod solver;
mod stream_loop;
pub use stream_loop::{StreamProofError, VerifiedStreamLoop, verify_bounded_stream};
mod closed_resource_plan;
pub use closed_resource_plan::{
    ClosedResourcePlanError, ClosedResourcePrimitive, PreparedClosedResourcePlan,
    prepare_closed_resource_plan,
};
mod bounded_resource_graph;
pub use bounded_resource_graph::{
    BoundedResourceGraphError, PreparedBoundedResourceGraph, ResourceObservationBound,
    prepare_bounded_resource_graph,
};
mod resource_execution;
pub use resource_execution::{
    ResourceExecutionProofError, VerifiedResourceExecutionPlan, bind_resource_execution_plan,
};
mod resource_proof;
mod term;
pub use resource_proof::{ResourceProofError, VerifiedResourceProgram, verify_resource_program};
pub mod canonical_resource;
pub mod vec_contract;
pub use portable::{check_portable, generate_portable};
use rable_mir::{BlockId, CheckId, Program};
use std::collections::BTreeSet;
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Proved,
    Refuted,
    Unknown,
}
#[derive(Clone, Debug)]
pub struct Finding {
    pub function: String,
    pub obligation: String,
    pub verdict: Verdict,
    pub counterexample: Vec<(String, String)>,
}
#[derive(Clone, Debug)]
pub struct VerifiedProgram {
    program: Program,
    proved_checks: Vec<(String, CheckId)>,
    // Distinct from check proofs; only the full successful traversal may
    // establish a block is unreachable in this exact bound Program.
    unreachable_blocks: Vec<(String, BlockId)>,
    // Set by the whole-program typed scanner, including dead MIR.
    // The independent linear profile excludes finite-word operations.
    uses_finite_words: bool,
}
impl VerifiedProgram {
    pub fn program(&self) -> &Program {
        &self.program
    }
    pub fn check_proved(&self, function: &str, check: CheckId) -> bool {
        self.proved_checks
            .iter()
            .any(|(f, c)| f == function && *c == check)
    }
    /// Whether this exact block was excluded by a successful complete proof
    /// traversal. This does not grant proofs to checks inside dead blocks.
    /// Invalid function or block identity is never treated as unreachable.
    pub fn block_unreachable(&self, function: &str, block: BlockId) -> bool {
        self.unreachable_blocks
            .iter()
            .any(|(f, b)| f == function && *b == block)
    }
}
#[derive(Clone, Debug)]
pub struct Report {
    pub verified: Option<VerifiedProgram>,
    pub findings: Vec<Finding>,
}
/// Classification of a query, not a proof verdict. SAT can mean ordinary
/// path feasibility, or a candidate counterexample requiring replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QueryOutcome {
    Unsat,
    Sat,
    Unknown,
}

/// A record of a real solver interaction; not an independently checkable
/// proof certificate and incapable of admitting code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QueryRecord {
    pub id: usize,
    pub function: String,
    pub obligation: String,
    pub smtlib: String,
    pub outcome: QueryOutcome,
    pub detail: Option<String>,
}

const TRACE_LIMIT: usize = 64 * 1024 * 1024;
const TRACE_RECORD_LIMIT: usize = 8192;

#[derive(Default)]
struct Trace {
    records: Vec<QueryRecord>,
    used: usize,
}

impl Trace {
    fn has_room(&self, n: usize) -> bool {
        self.records.len() < TRACE_RECORD_LIMIT
            && self
                .used
                .checked_add(n)
                .is_some_and(|sum| sum <= TRACE_LIMIT)
    }
}

/// Verify without retaining solver queries.
pub fn verify(program: &Program) -> Report {
    verify_impl(program, None, None)
}

/// Verify and retain the actual SMT-LIB queries, in order. If recording would
/// exceed the trace's resource budget, verification terminates that operation
/// with Unknown, and the partial trace records all completed queries.
pub fn verify_with_trace(program: &Program) -> (Report, Vec<QueryRecord>) {
    let mut trace = Trace::default();
    let report = verify_impl(program, Some(&mut trace), None);
    (report, trace.records)
}

fn verify_impl(
    program: &Program,
    mut trace: Option<&mut Trace>,
    mut portable: Option<&mut portable::Oracle<'_>>,
) -> Report {
    let mut findings = vec![];
    let mut checks = vec![];
    let mut unreachable_blocks = vec![];
    let graph = match calls::Graph::build(program) {
        Ok(g) => g,
        Err(finding) => {
            return Report {
                verified: None,
                findings: vec![finding],
            };
        }
    };
    if graph.uses_finite_words
        && let Some(oracle) = portable.as_deref_mut()
    {
        let reason = "finite-word operations are outside the portable linear certificate profile"
            .to_string();
        oracle.fail(linear::LinearError::Unsupported(reason.clone()));
        return Report {
            verified: None,
            findings: vec![Finding {
                function: String::new(),
                obligation: reason,
                verdict: Verdict::Unknown,
                counterexample: vec![],
            }],
        };
    }
    let mut admitted = BTreeSet::new();
    for f in &graph.order {
        if let Some(dep) = graph
            .dependencies(&f.name)
            .iter()
            .find(|name| !admitted.contains(*name))
        {
            findings.push(Finding {
                function: f.name.clone(),
                obligation: format!("callee {dep} was not admitted"),
                verdict: Verdict::Unknown,
                counterexample: vec![],
            });
            continue;
        }
        let (fs, ids, unreachable) = engine::function(
            program,
            f,
            &graph,
            &admitted,
            trace.as_deref_mut(),
            portable.as_deref_mut(),
        );
        if fs.iter().all(|finding| finding.verdict == Verdict::Proved) {
            admitted.insert(f.name.as_str());
            checks.extend(ids.into_iter().map(|id| (f.name.clone(), id)));
            unreachable_blocks.extend(unreachable.into_iter().map(|block| (f.name.clone(), block)));
        }
        findings.extend(fs);
    }
    let verified = findings
        .iter()
        .all(|x| x.verdict == Verdict::Proved)
        .then(|| VerifiedProgram {
            program: program.clone(),
            proved_checks: checks,
            unreachable_blocks,
            uses_finite_words: graph.uses_finite_words,
        });
    Report { verified, findings }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn trace_budget_exhaustion_cannot_issue_token() {
        let p = rable_mir::lower(&rable_syntax::parse("fn f()->i64 {return 1;}").unwrap()).unwrap();
        let mut trace = Trace {
            used: TRACE_LIMIT,
            records: vec![],
        };
        let r = verify_impl(&p, Some(&mut trace), None);
        assert!(r.verified.is_none());
        assert_eq!(r.findings[0].verdict, Verdict::Unknown);
        assert!(r.findings[0].obligation.contains("partial"));
        assert!(trace.records.is_empty());
        assert!(verify(&p).verified.is_some());
    }
}

/// Compatibility facade for the independent Tessera proof assistant.
pub use tessera::{document, kernel, surface};

/// Solver-independent linear contradiction certificates.
pub mod linear;

/// Exact script and witness for one completed UNSAT query.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QueryCertificate {
    pub query_id: usize,
    pub function: String,
    pub obligation: String,
    pub query: String,
    pub certificate: linear::Certificate,
}

/// Private capability to use an ordinarily admitted program whose actual
/// UNSAT queries also passed the independent linear certificate checker.
/// The trusted VC generator and its syntactic simplifications are unchanged.
#[derive(Clone, Debug)]
pub struct CertifiedProgram {
    verified: VerifiedProgram,
    certificates: Vec<QueryCertificate>,
    total_queries: usize,
}
impl CertifiedProgram {
    pub fn verified(&self) -> &VerifiedProgram {
        &self.verified
    }
    pub fn certificates(&self) -> &[QueryCertificate] {
        &self.certificates
    }
    pub fn total_queries(&self) -> usize {
        self.total_queries
    }
}

/// Verify with the ordinary proof pipeline, then check every actual UNSAT
/// script using an independent linear contradiction certificate. The private
/// capability is returned only after all checks pass. SAT feasibility queries
/// are not claimed to be contradictions. Unsupported queries fail closed.
pub fn certify_linear(program: &Program) -> linear::LResult<CertifiedProgram> {
    let (report, trace) = verify_with_trace(program);
    let verified = report.verified.ok_or_else(|| {
        let reason = report
            .findings
            .iter()
            .find(|f| f.verdict != Verdict::Proved)
            .map(|f| format!("{}: {:?}: {}", f.function, f.verdict, f.obligation))
            .unwrap_or_else(|| "ordinary verification did not admit the program".into());
        linear::LinearError::NotCertified(reason)
    })?;
    // A bitwise operation may need only linear domain guards if no
    // postcondition observes its value. Do not accidentally advertise
    // that as an independent certificate for the finite-word profile.
    if verified.uses_finite_words {
        return Err(linear::LinearError::Unsupported(
            "finite-word operations are outside the independent linear certificate profile".into(),
        ));
    }
    let total_queries = trace.len();
    let mut certificates = Vec::new();
    // Bound aggregate retained certificate data as well as each individual
    // query. Partial certification never produces a native-build capability.
    const MAX_CERTIFIED_QUERIES: usize = 512;
    const MAX_RETAINED_MULTIPLIERS: usize = 1_000_000;
    let mut retained_multipliers = 0usize;
    for query in trace {
        match query.outcome {
            QueryOutcome::Unsat => {
                if certificates.len() >= MAX_CERTIFIED_QUERIES {
                    return Err(linear::LinearError::ResourceLimit(
                        "program certificate query count".into(),
                    ));
                }
                let annotate = |err: linear::LinearError| {
                    let context = |message: String| {
                        format!(
                            "query #{} {} ({}): {message}",
                            query.id, query.function, query.obligation
                        )
                    };
                    match err {
                        linear::LinearError::Unsupported(message) => {
                            linear::LinearError::Unsupported(context(message))
                        }
                        linear::LinearError::ResourceLimit(message) => {
                            linear::LinearError::ResourceLimit(context(message))
                        }
                        linear::LinearError::NotCertified(message) => {
                            linear::LinearError::NotCertified(context(message))
                        }
                        linear::LinearError::InvalidCertificate(message) => {
                            linear::LinearError::InvalidCertificate(context(message))
                        }
                    }
                };
                let certificate = linear::certify_query(&query.smtlib).map_err(annotate)?;
                let count = certificate
                    .branches
                    .iter()
                    .try_fold(0usize, |n, b| n.checked_add(b.multipliers.len()))
                    .ok_or_else(|| {
                        linear::LinearError::ResourceLimit("certificate multiplier count".into())
                    })?;
                retained_multipliers = retained_multipliers
                    .checked_add(count)
                    .filter(|n| *n <= MAX_RETAINED_MULTIPLIERS)
                    .ok_or_else(|| {
                        linear::LinearError::ResourceLimit("program certificate storage".into())
                    })?;
                certificates.push(QueryCertificate {
                    query_id: query.id,
                    function: query.function,
                    obligation: query.obligation,
                    query: query.smtlib,
                    certificate,
                });
            }
            QueryOutcome::Sat => {}
            QueryOutcome::Unknown => {
                return Err(linear::LinearError::NotCertified(
                    "ordinary verification retained an unknown solver result".into(),
                ));
            }
        }
    }
    Ok(CertifiedProgram {
        verified,
        certificates,
        total_queries,
    })
}

mod scoped_loan_machine_layout;
pub use scoped_loan_machine_layout::{
    PreparedScopedLoanMachineLayout, PreparedScopedPairMachineLayout, ScopedLoanMachineAbi,
    ScopedLoanMachineCall, ScopedLoanMachineFrame, ScopedLoanMachineLayoutError,
    ScopedLoanMachineMarker, ScopedLoanMachinePhase, ScopedLoanMachineRole, ScopedLoanMachineSite,
    ScopedLoanMachineSlot, ScopedPairCall, ScopedPairFormal, ScopedPairLoan, ScopedPairMachineAbi,
    ScopedPairMachineFrame, prepare_scoped_loan_machine_layout, prepare_scoped_pair_machine_layout,
};
