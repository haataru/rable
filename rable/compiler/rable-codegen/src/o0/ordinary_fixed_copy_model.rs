//! Explicit bounded FixedCopy verification data, separate from the existing
//! publication-capable ordinary producer. Exact original source classification
//! precedes either producer; no fallback, generated process, or output API.
use super::{
    experimental::{OwnO0Artifact, OwnO0Error, OwnO0Route, compile_experimental_own_o0},
    selected_copy_emit::ordinary::ModelCandidate,
};
use rable_logic::VerifiedProgram;
use rable_semantics::{CopyMachineObservation, OrdinaryCopyObservation, OrdinaryStackWord};

#[derive(Debug)]
enum ModelData<'p> {
    Closed(Box<OwnO0Artifact<'p>>),
    Aggregate(Box<ModelCandidate<'p>>),
}
/// Immutable, independently checked FixedCopy model data. The original
/// publication-capable artifact is deliberately not exposed, even for the
/// closed branch. This distinct type cannot enter the generic publisher.
///
/// ```compile_fail
/// use rable_codegen::{OwnO0FixedCopyModel, OwnO0Route, publish_experimental_own_o0};
/// fn cannot_publish(model: &OwnO0FixedCopyModel<'_>, proof: &rable_logic::VerifiedProgram) {
///     let _ = publish_experimental_own_o0(model, proof, OwnO0Route::FixedCopy, std::path::Path::new(""));
/// }
/// ```
#[derive(Debug)]
pub struct OwnO0FixedCopyModel<'p> {
    proof: &'p VerifiedProgram,
    data: ModelData<'p>,
}
impl OwnO0FixedCopyModel<'_> {
    pub fn route(&self) -> OwnO0Route {
        OwnO0Route::FixedCopy
    }
    pub fn bytes(&self) -> &[u8] {
        match &self.data {
            ModelData::Closed(a) => a.bytes(),
            ModelData::Aggregate(a) => a.bytes(),
        }
    }
    pub fn full_return_word(&self) -> u64 {
        match &self.data {
            ModelData::Closed(a) => a.full_return_word(),
            ModelData::Aggregate(a) => a.observation().elf.exit_arg,
        }
    }
    pub fn modeled_exit_status(&self) -> u8 {
        match &self.data {
            ModelData::Closed(a) => a.modeled_exit_status(),
            ModelData::Aggregate(a) => a.observation().elf.exit,
        }
    }
    pub fn copy_observation(&self) -> Option<&CopyMachineObservation> {
        match &self.data {
            ModelData::Closed(a) => a.copy_observation(),
            ModelData::Aggregate(_) => None,
        }
    }
    /// Real independent ordinary call/hidden-result chronology, not native-ready evidence.
    pub fn ordinary_aggregate_observation(&self) -> Option<&OrdinaryCopyObservation> {
        match &self.data {
            ModelData::Closed(_) => None,
            ModelData::Aggregate(a) => Some(a.observation()),
        }
    }
    /// Actual matched stack traffic (empty for register-only aggregate; None for closed).
    pub fn ordinary_aggregate_stack_words(&self) -> Option<&[OrdinaryStackWord]> {
        match &self.data {
            ModelData::Closed(_) => None,
            ModelData::Aggregate(a) => Some(a.stack_words()),
        }
    }
    pub fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), OwnO0Error> {
        if !std::ptr::eq(self.proof, proof) {
            return Err(OwnO0Error::BindingRejected(
                "original FixedCopy model proof differs".into(),
            ));
        }
        match &self.data {
            ModelData::Closed(a) => a.check_binding(proof, OwnO0Route::FixedCopy),
            ModelData::Aggregate(a) => a.check_binding(proof).map_err(OwnO0Error::BindingRejected),
        }
    }
}

// This is an original-source claim, not a proof or a machine admission.
// A claimed aggregate is never retried through the ordinary no-call producer.
fn original_aggregate_call_claim(proof: &VerifiedProgram) -> Result<bool, String> {
    use rable_mir::{Statement, Ty};
    use std::collections::{BTreeMap, BTreeSet};
    let functions = &proof.program().functions;
    if functions.len() <= 1 {
        return Ok(false);
    }
    if functions.len() > 64 {
        return Err("ordinary FixedCopy original function bound exceeds 64".into());
    }
    let ids = functions
        .iter()
        .enumerate()
        .map(|(id, f)| (f.name.as_str(), id))
        .collect::<BTreeMap<_, _>>();
    if ids.len() != functions.len() {
        return Err("ordinary FixedCopy duplicate original function".into());
    }
    let Some(&root) = ids.get("main") else {
        return Ok(false);
    };
    let mut pending = vec![root];
    let mut seen = BTreeSet::new();
    let mut sites = 0usize;
    let mut aggregate = false;
    while let Some(id) = pending.pop() {
        if !seen.insert(id) {
            continue;
        }
        let source = &functions[id];
        for (block, body) in source.blocks.iter().enumerate() {
            if proof.block_unreachable(&source.name, block) {
                continue;
            }
            for call in &body.statements {
                if let Statement::Call { function, .. } = call {
                    sites += 1;
                    if sites > 4096 {
                        return Err("ordinary FixedCopy original call-site bound exceeded".into());
                    }
                    let &child = ids
                        .get(function.as_str())
                        .ok_or("ordinary FixedCopy exact original target absent")?;
                    let target = &functions[child];
                    aggregate |= matches!(target.ret, Ty::Array(..) | Ty::Record { .. });
                    for &formal in &target.params {
                        let local = target
                            .locals
                            .get(formal)
                            .ok_or("ordinary FixedCopy original formal absent")?;
                        aggregate |= matches!(local.ty, Ty::Array(..) | Ty::Record { .. });
                    }
                    pending.push(child);
                }
            }
        }
    }
    Ok(aggregate)
}

/// Inspect the existing FixedCopy source route as immutable model data only.
/// Claimed original aggregate calls have exactly one bounded ordinary producer.
/// Other sources retain the original no-call FixedCopy producer and proof gate.
/// Neither branch returns a publication-capable artifact; no path is accepted.
pub fn model_experimental_own_o0_fixed_copy(
    proof: &VerifiedProgram,
) -> Result<OwnO0FixedCopyModel<'_>, OwnO0Error> {
    let data = if original_aggregate_call_claim(proof).map_err(OwnO0Error::RouteRejected)? {
        ModelData::Aggregate(Box::new(ModelCandidate::build(proof)?))
    } else {
        ModelData::Closed(Box::new(compile_experimental_own_o0(
            proof,
            OwnO0Route::FixedCopy,
        )?))
    };
    let model = OwnO0FixedCopyModel { proof, data };
    model.check_binding(proof)?;
    Ok(model)
}
