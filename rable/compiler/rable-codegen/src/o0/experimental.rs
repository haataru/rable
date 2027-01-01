//! Non-default ordinary library entry for explicitly admitted closed graphs.
//! Uses the original shared proof-bound own producers and independent
//! source/actual x86 validators. No legacy producer or fallback.
use super::{
    Artifact,
    advanced_artifact::{DynamicCandidate, WideCandidate},
    build_candidate,
    copy_artifact::CopyCandidate,
    copy_validate,
    direct::{DirectArtifact, build_direct_candidate},
    direct_validate, fixed_shared_array,
    loop_artifact::{LoopArtifact, build_loop_candidate},
    loop_validate, sum_copy, validate, wide_validate,
    width::{WidthArtifact, build_width_candidate},
    width_validate,
};
use rable_logic::VerifiedProgram;
use rable_semantics::{
    CopyMachineObservation, ElfObservation, FixedSharedArrayObservation, O0LoopObservation,
    O0MachineObservation,
};

/// Explicit already-model-checked ordinary producer. The caller must
/// select one route; the feature never retries another route or backend.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OwnO0Route {
    /// Original closed U64/Bool main.
    ClosedScalar,
    /// Closed acyclic scalar main across all eight widths and Bool.
    ClosedWidth,
    /// Original closed, acyclic U64/Bool direct-call graph.
    ClosedScalarDirect,
    /// Closed, acyclic direct-call graph across all eight widths and Bool.
    WideDirect,
    /// Original ordinary scalar call graph with up to 32 ordered SysV words.
    /// Explicitly distinct from the original six-register-only route.
    WideDirectStack32,
    /// Original single-main ranked scalar loops with exact edge chronology.
    RankedScalarLoop,
    /// Original closed acyclic canonical Copy arrays and nominal records.
    FixedCopy,
    /// Closed acyclic Copy with finite checked i64/u64 index selection.
    DynamicCopy,
    /// Original closed acyclic nominal unit enum tags and scalar-payload
    /// sum Copy, exact nominal tag equality, disjoint inactive-zero lanes
    /// and guarded active payload access.
    NominalSumCopy,
    /// Original closed straight-line caller of one total read-only fixed
    /// shared-array formal with constant index and exact ascending owner.
    FixedSharedArray,
}

/// Experimental error stages. A rejected route, unknown model result,
/// or mismatched binding does not authorize an output or fallback.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OwnO0Error {
    RouteRejected(String),
    ModelRejected(String),
    BindingRejected(String),
}
impl std::fmt::Display for OwnO0Error {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::RouteRejected(why) => write!(out, "own O0 route rejected: {why}"),
            Self::ModelRejected(why) => write!(out, "own O0 model rejected or inconclusive: {why}"),
            Self::BindingRejected(why) => write!(out, "own O0 binding rejected: {why}"),
        }
    }
}
impl std::error::Error for OwnO0Error {}

#[derive(Debug)]
enum Candidate {
    Scalar(Artifact, ElfObservation),
    Width(WidthArtifact, ElfObservation),
    Direct(DirectArtifact, O0MachineObservation),
    Wide(WideCandidate, O0MachineObservation),
    WideStack32(WideCandidate, O0MachineObservation),
    Loop(LoopArtifact, O0LoopObservation),
    Copy(CopyCandidate, CopyMachineObservation),
    Dynamic(DynamicCandidate, CopyMachineObservation),
    Sum(Box<sum_copy::Candidate>, CopyMachineObservation),
    SharedArray(
        Box<fixed_shared_array::Candidate>,
        FixedSharedArrayObservation,
    ),
}

/// Immutable experimental result. It retains the original sealed
/// verification token, source-bound emission and independent observation.
/// Bytes are read-only model evidence; construction does not write or
/// execute the image or certify arbitrary inputs. The separate explicit
/// publication API rechecks this immutable artifact and its original proof.
#[derive(Debug)]
pub struct OwnO0Artifact<'proof> {
    proof: &'proof VerifiedProgram,
    candidate: Candidate,
}
impl OwnO0Artifact<'_> {
    pub fn route(&self) -> OwnO0Route {
        match self.candidate {
            Candidate::Scalar(..) => OwnO0Route::ClosedScalar,
            Candidate::Width(..) => OwnO0Route::ClosedWidth,
            Candidate::Direct(..) => OwnO0Route::ClosedScalarDirect,
            Candidate::Wide(..) => OwnO0Route::WideDirect,
            Candidate::WideStack32(..) => OwnO0Route::WideDirectStack32,
            Candidate::Loop(..) => OwnO0Route::RankedScalarLoop,
            Candidate::Copy(..) => OwnO0Route::FixedCopy,
            Candidate::Dynamic(..) => OwnO0Route::DynamicCopy,
            Candidate::Sum(..) => OwnO0Route::NominalSumCopy,
            Candidate::SharedArray(..) => OwnO0Route::FixedSharedArray,
        }
    }

    pub fn bytes(&self) -> &[u8] {
        match &self.candidate {
            Candidate::Scalar(artifact, _) => artifact.bytes(),
            Candidate::Width(artifact, _) => artifact.bytes(),
            Candidate::Direct(artifact, _) => artifact.bytes(),
            Candidate::Wide(artifact, _) | Candidate::WideStack32(artifact, _) => artifact.bytes(),
            Candidate::Loop(artifact, _) => artifact.bytes(),
            Candidate::Copy(artifact, _) => artifact.bytes(),
            Candidate::Dynamic(artifact, _) => artifact.bytes(),
            Candidate::Sum(artifact, _) => artifact.bytes(),
            Candidate::SharedArray(artifact, _) => artifact.bytes(),
        }
    }

    fn observation(&self) -> &ElfObservation {
        match &self.candidate {
            Candidate::Scalar(_, observed) | Candidate::Width(_, observed) => observed,
            Candidate::Direct(_, observed)
            | Candidate::Wide(_, observed)
            | Candidate::WideStack32(_, observed) => &observed.elf,
            Candidate::Loop(_, observed) => &observed.elf,
            Candidate::Copy(_, observed)
            | Candidate::Dynamic(_, observed)
            | Candidate::Sum(_, observed) => &observed.elf,
            Candidate::SharedArray(_, observed) => &observed.elf,
        }
    }

    /// The full source/model-matched return word, not just Linux's low byte.
    pub fn full_return_word(&self) -> u64 {
        self.observation().exit_arg
    }

    pub fn modeled_exit_status(&self) -> u8 {
        self.observation().exit
    }

    /// Actual independent modeled direct call, argument and destination
    /// observations, retained only for an explicitly selected direct route.
    pub fn direct_observation(&self) -> Option<&O0MachineObservation> {
        match &self.candidate {
            Candidate::Direct(_, observed)
            | Candidate::Wide(_, observed)
            | Candidate::WideStack32(_, observed) => Some(observed),
            _ => None,
        }
    }

    /// Actual independent modeled loop edge chronology, retained only for
    /// the explicit ranked-loop route.
    pub fn loop_observation(&self) -> Option<&O0LoopObservation> {
        match &self.candidate {
            Candidate::Loop(_, observed) => Some(observed),
            _ => None,
        }
    }

    /// Actual matched chronological Copy and nominal sum stages (full
    /// before/RHS/after lanes). Exact dynamic index selection is retained
    /// only for DynamicCopy.
    pub fn copy_observation(&self) -> Option<&CopyMachineObservation> {
        match &self.candidate {
            Candidate::Copy(_, observed)
            | Candidate::Dynamic(_, observed)
            | Candidate::Sum(_, observed) => Some(observed),
            _ => None,
        }
    }

    /// Actual independent fixed shared-array owner/call/relative read chronology.
    pub fn shared_array_observation(&self) -> Option<&FixedSharedArrayObservation> {
        match &self.candidate {
            Candidate::SharedArray(_, observed) => Some(observed),
            _ => None,
        }
    }

    /// Rebind to the exact original proof token and chosen explicit route.
    /// No detached proof, even another proof of identical source, can
    /// replace the retained proof identity.
    pub fn check_binding(
        &self,
        proof: &VerifiedProgram,
        route: OwnO0Route,
    ) -> Result<(), OwnO0Error> {
        if !std::ptr::eq(self.proof, proof) || route != self.route() {
            return Err(OwnO0Error::BindingRejected(
                "original proof or route differs".into(),
            ));
        }
        let checked = match &self.candidate {
            Candidate::Scalar(artifact, _) => artifact.check_binding(proof),
            Candidate::Width(artifact, _) => artifact.check_binding(proof),
            Candidate::Direct(artifact, _) => artifact.check_binding(proof),
            Candidate::Wide(artifact, _) => artifact.check_binding(proof),
            Candidate::WideStack32(artifact, _) => artifact.check_stack32_binding(proof),
            Candidate::Loop(artifact, _) => artifact.check_binding(proof),
            Candidate::Copy(artifact, _) => artifact.check_binding(proof),
            Candidate::Dynamic(artifact, _) => artifact.check_binding(proof),
            Candidate::Sum(artifact, _) => artifact.check_binding(proof),
            Candidate::SharedArray(artifact, _) => artifact.check_binding(proof),
        };
        checked.map_err(OwnO0Error::BindingRejected)
    }
}

/// Produce immutable bytes via the explicitly selected closed verified
/// route and independently compare the actual machine execution to MIR.
/// Only compiled in the normal library with own-o0-experimental enabled;
/// the existing default routes remain unchanged.
pub fn compile_experimental_own_o0(
    proof: &VerifiedProgram,
    route: OwnO0Route,
) -> Result<OwnO0Artifact<'_>, OwnO0Error> {
    let candidate = match route {
        OwnO0Route::ClosedScalar => {
            let artifact = build_candidate(proof).map_err(OwnO0Error::RouteRejected)?;
            let observed =
                validate::observe(proof, &artifact).map_err(OwnO0Error::ModelRejected)?;
            Candidate::Scalar(artifact, observed)
        }
        OwnO0Route::ClosedWidth => {
            let artifact = build_width_candidate(proof).map_err(OwnO0Error::RouteRejected)?;
            let observed =
                width_validate::validate_emission(proof, artifact.bytes(), artifact.emission())
                    .map_err(OwnO0Error::ModelRejected)?;
            Candidate::Width(artifact, observed)
        }
        OwnO0Route::ClosedScalarDirect => {
            let artifact = build_direct_candidate(proof).map_err(OwnO0Error::RouteRejected)?;
            let observed =
                direct_validate::validate(proof, &artifact).map_err(OwnO0Error::ModelRejected)?;
            Candidate::Direct(artifact, observed)
        }
        OwnO0Route::WideDirect => {
            let artifact = WideCandidate::build(proof).map_err(OwnO0Error::RouteRejected)?;
            let observed =
                wide_validate::validate_emission(proof, artifact.bytes(), artifact.emission())
                    .map_err(OwnO0Error::ModelRejected)?;
            Candidate::Wide(artifact, observed)
        }
        OwnO0Route::WideDirectStack32 => {
            let artifact =
                WideCandidate::build_stack32(proof).map_err(OwnO0Error::RouteRejected)?;
            let observed = wide_validate::validate_closed_stack32_emission(
                proof,
                artifact.bytes(),
                artifact.emission(),
            )
            .map_err(OwnO0Error::ModelRejected)?;
            Candidate::WideStack32(artifact, observed)
        }
        OwnO0Route::RankedScalarLoop => {
            let artifact = build_loop_candidate(proof).map_err(OwnO0Error::RouteRejected)?;
            let observed =
                loop_validate::observe_emission(proof, artifact.bytes(), artifact.emission())
                    .map_err(OwnO0Error::ModelRejected)?;
            Candidate::Loop(artifact, observed)
        }
        OwnO0Route::FixedCopy => {
            let artifact = CopyCandidate::build(proof).map_err(OwnO0Error::RouteRejected)?;
            let observed =
                copy_validate::observe_emission(proof, artifact.bytes(), artifact.emission())
                    .map_err(OwnO0Error::ModelRejected)?;
            Candidate::Copy(artifact, observed)
        }
        OwnO0Route::DynamicCopy => {
            let artifact = DynamicCandidate::build(proof).map_err(OwnO0Error::RouteRejected)?;
            let observed = copy_validate::dynamic::observe_emission(
                proof,
                artifact.bytes(),
                artifact.emission(),
            )
            .map_err(OwnO0Error::ModelRejected)?;
            Candidate::Dynamic(artifact, observed)
        }
        OwnO0Route::NominalSumCopy => {
            let artifact = sum_copy::Candidate::build(proof).map_err(OwnO0Error::RouteRejected)?;
            let observed = artifact.observe(proof).map_err(OwnO0Error::ModelRejected)?;
            Candidate::Sum(Box::new(artifact), observed)
        }
        OwnO0Route::FixedSharedArray => {
            let artifact =
                fixed_shared_array::Candidate::build(proof).map_err(OwnO0Error::RouteRejected)?;
            let observed = artifact.observe(proof).map_err(OwnO0Error::ModelRejected)?;
            Candidate::SharedArray(Box::new(artifact), observed)
        }
    };
    let result = OwnO0Artifact { proof, candidate };
    result.check_binding(proof, route)?;
    Ok(result)
}
