//! Opt-in finite proof for closed copy-call sequence modules. This
//! validates reachable calls from main, not arbitrary helper inputs.
//! No backend consumes the module proof token.
use super::{project, report_json};
use rable_logic::{
    OwnedSequenceProofError, SequenceModuleEvent, SequenceModuleProofError, SequenceModuleSite,
    VerifiedSequenceModule, verify_sequence_module,
};
use rable_mir::owned_sequence::SequenceModule;
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::Path;

#[derive(Debug)]
struct ProofFailure {
    error: SequenceModuleProofError,
    function: Option<String>,
}

impl ProofFailure {
    fn new(error: SequenceModuleProofError, module: &SequenceModule) -> Self {
        let function = match &error {
            SequenceModuleProofError::Structural(diagnostic) => diagnostic.function,
            SequenceModuleProofError::Transition { site, .. }
            | SequenceModuleProofError::UnexpectedReturn { site, .. }
            | SequenceModuleProofError::InvalidState(site) => Some(site.function),
            _ => None,
        }
        .and_then(|id| module.functions.get(id))
        .map(|function| function.name.clone());
        Self { error, function }
    }

    fn site(&self) -> Option<SequenceModuleSite> {
        match &self.error {
            SequenceModuleProofError::Transition { site, .. }
            | SequenceModuleProofError::UnexpectedReturn { site, .. }
            | SequenceModuleProofError::InvalidState(site) => Some(*site),
            _ => None,
        }
    }

    fn status(&self) -> &'static str {
        match self.error {
            SequenceModuleProofError::UnexpectedReturn { .. }
            | SequenceModuleProofError::Transition {
                error: OwnedSequenceProofError::OutOfBounds { .. },
                ..
            } => "refuted",
            SequenceModuleProofError::ResourceLimit
            | SequenceModuleProofError::Transition {
                error:
                    OwnedSequenceProofError::ResourceLimit
                    | OwnedSequenceProofError::OutsideProfile { .. },
                ..
            } => "unknown",
            _ => "error",
        }
    }

    fn describe(&self) -> String {
        match &self.function {
            Some(name) => format!("sequence module proof in {name}: {:?}", self.error),
            None => format!("sequence module proof: {:?}", self.error),
        }
    }
}

#[derive(Debug)]
enum Failure {
    Source(report_json::FrontEndFailure),
    Proof(Box<ProofFailure>),
}

type Verification = Result<VerifiedSequenceModule, Failure>;

const DESCRIPTION: &str = "Every modeled ordinary path from closed main meets the actual reachable helper and main return relations, with initialized typed ownership and cleanup. Uncalled declarations have static checks only. Helper contracts are not proved for arbitrary inputs. Executable admission is not implemented.";

fn checked(path: &Path) -> Verification {
    let module = project::load_sequence_module(path).map_err(Failure::Source)?;
    verify_sequence_module(&module)
        .map_err(|error| Failure::Proof(Box::new(ProofFailure::new(error, &module))))
}

/// Count actual reachable completed functions from the proof observation
/// relation. Static declaration admission alone is not a dynamic proof.
fn reached(proof: &VerifiedSequenceModule) -> BTreeSet<usize> {
    proof
        .observations()
        .iter()
        .flat_map(|row| &row.events)
        .filter_map(|event| match event {
            SequenceModuleEvent::Return { site, .. } => Some(site.function),
            _ => None,
        })
        .collect()
}

fn unreachable_names<'a>(
    proof: &'a VerifiedSequenceModule,
    reached: &BTreeSet<usize>,
) -> Vec<&'a str> {
    proof
        .module()
        .functions
        .iter()
        .enumerate()
        .filter(|(id, _)| !reached.contains(id))
        .map(|(_, function)| function.name.as_str())
        .collect()
}

fn location(out: &mut String, site: SequenceModuleSite) {
    let _ = write!(
        out,
        "{{\"function_id\":{},\"activation\":{},\"block\":{},\"op\":",
        site.function, site.activation, site.site.block
    );
    match site.site.op {
        Some(op) => {
            let _ = write!(out, "{op}");
        }
        None => out.push_str("null"),
    }
    out.push('}');
}

fn json_report(path: &Path, result: &Verification) -> String {
    let verified = result.is_ok();
    let status = match result {
        Ok(_) => "verified",
        Err(Failure::Source(_)) => "error",
        Err(Failure::Proof(failure)) => failure.status(),
    };
    let mut out = String::from(
        "{\"schema_version\":1,\"profile\":\"closed-copy-call-sequence-proof-only\",\"proof_scope\":\"closed-main-reachable-calls\",\"file\":",
    );
    report_json::quoted(&mut out, &path.to_string_lossy());
    out.push_str(",\"status\":");
    report_json::quoted(&mut out, status);
    let _ = write!(
        out,
        ",\"admitted\":false,\"proof_verified\":{verified},\"execution_supported\":false"
    );
    match result {
        Ok(proof) => {
            let reached = reached(proof);
            let unreachable = unreachable_names(proof, &reached);
            let _ = write!(
                out,
                ",\"normal_paths\":{},\"observed_return_count\":{},\"proof_work\":{},\"declaration_count\":{},\"reachable_function_count\":{},\"unreached_function_count\":{},\"peak_owners\":{},\"peak_cells\":{},\"peak_locals\":{},\"call_depth\":{},\"unreached_functions\":[",
                proof.normal_paths(),
                proof.observed_returns().len(),
                proof.proof_work(),
                proof.module().functions.len(),
                reached.len(),
                unreachable.len(),
                proof.bounds().peak_owners,
                proof.bounds().peak_cells,
                proof.bounds().peak_locals,
                proof.bounds().call_depth,
            );
            for (i, name) in unreachable.iter().enumerate() {
                if i > 0 { out.push(','); }
                report_json::quoted(&mut out, name);
            }
            out.push(']');
        }
        Err(_) => out.push_str(",\"normal_paths\":null,\"observed_return_count\":null,\"proof_work\":null,\"declaration_count\":null,\"reachable_function_count\":null,\"unreached_function_count\":null,\"peak_owners\":null,\"peak_cells\":null,\"peak_locals\":null,\"call_depth\":null,\"unreached_functions\":null"),
    }
    let source_failure = match result {
        Err(Failure::Source(error)) => Some(error),
        _ => None,
    };
    out.push_str(",\"diagnostics\":[");
    report_json::diagnostics(&mut out, source_failure);
    out.push_str("],\"findings\":[");
    if source_failure.is_none() {
        let failure = match result {
            Err(Failure::Proof(failure)) => Some(failure.as_ref()),
            _ => None,
        };
        out.push_str("{\"id\":1,\"function\":");
        report_json::quoted(
            &mut out,
            failure
                .and_then(|f| f.function.as_deref())
                .unwrap_or("sequence-module"),
        );
        out.push_str(",\"obligation\":");
        match failure {
            Some(failure) => report_json::quoted(&mut out, &failure.describe()),
            None => report_json::quoted(&mut out, DESCRIPTION),
        }
        out.push_str(",\"status\":");
        report_json::quoted(&mut out, if verified { "proved" } else { status });
        out.push_str(",\"site\":");
        match failure.and_then(ProofFailure::site) {
            Some(site) => location(&mut out, site),
            None => out.push_str("null"),
        }
        // Diagnostic includes actual typed arguments/result and locations
        // where available, not an independently replayable full schedule.
        out.push_str(",\"counterexample\":[]}");
    }
    out.push_str("]}");
    out
}

pub(super) fn verify(path: &Path, json: bool) -> Result<u8, String> {
    let result = checked(path);
    if json {
        println!("{}", json_report(path, &result));
        return Ok(if result.is_ok() { 0 } else { 1 });
    }
    match result {
        Ok(proof) => {
            let reached = reached(&proof);
            println!("{}: verified: {DESCRIPTION}", path.display());
            println!(
                "{} complete modeled normal paths, {} distinct main returns; {}/{} declarations reached; relative peak {} owners / {} logical cells. No executable emitted.",
                proof.normal_paths(),
                proof.observed_returns().len(),
                reached.len(),
                proof.module().functions.len(),
                proof.bounds().peak_owners,
                proof.bounds().peak_cells
            );
            let unreachable = unreachable_names(&proof, &reached);
            if !unreachable.is_empty() {
                println!("Static checks only: {}", unreachable.join(", "));
            }
            Ok(0)
        }
        Err(Failure::Source(error)) => Err(error.human(path)),
        Err(Failure::Proof(failure)) => Err(format!(
            "{}: {}: {}",
            path.display(),
            failure.status(),
            failure.describe()
        )),
    }
}
