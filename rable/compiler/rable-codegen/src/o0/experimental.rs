//! Non-default ordinary library entry, intentionally closed scalar only.
//! This consumes the same verified proof and actual independent x86
//! validators as the private tests. No legacy producer or fallback.
use super::{
    Artifact, build_candidate, validate,
    width::{WidthArtifact, build_width_candidate},
    width_validate,
};
use rable_logic::VerifiedProgram;
use rable_semantics::ElfObservation;

/// Explicit already-model-checked ordinary producer. The caller must
/// select one route; the feature never retries another route or backend.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OwnO0Route {
    /// Original closed U64/Bool main.
    ClosedScalar,
    /// Closed acyclic scalar main across all eight widths and Bool.
    ClosedWidth,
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
    Scalar(Artifact),
    Width(WidthArtifact),
}

/// Immutable experimental result. It retains the original sealed
/// verification token, source-bound emission and independent observation.
/// Bytes are read-only model evidence; this API does not write or execute
/// the image, certify arbitrary inputs, or authorize publication.
#[derive(Debug)]
pub struct OwnO0Artifact<'proof> {
    proof: &'proof VerifiedProgram,
    candidate: Candidate,
    observed: ElfObservation,
}
impl OwnO0Artifact<'_> {
    pub fn route(&self) -> OwnO0Route {
        match self.candidate {
            Candidate::Scalar(_) => OwnO0Route::ClosedScalar,
            Candidate::Width(_) => OwnO0Route::ClosedWidth,
        }
    }

    pub fn bytes(&self) -> &[u8] {
        match &self.candidate {
            Candidate::Scalar(artifact) => artifact.bytes(),
            Candidate::Width(artifact) => artifact.bytes(),
        }
    }

    /// The full source/model-matched return word, not just Linux's low byte.
    pub fn full_return_word(&self) -> u64 {
        self.observed.exit_arg
    }

    pub fn modeled_exit_status(&self) -> u8 {
        self.observed.exit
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
            Candidate::Scalar(artifact) => artifact.check_binding(proof),
            Candidate::Width(artifact) => artifact.check_binding(proof),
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
    let (candidate, observed) = match route {
        OwnO0Route::ClosedScalar => {
            let artifact = build_candidate(proof).map_err(OwnO0Error::RouteRejected)?;
            let observed =
                validate::observe(proof, &artifact).map_err(OwnO0Error::ModelRejected)?;
            (Candidate::Scalar(artifact), observed)
        }
        OwnO0Route::ClosedWidth => {
            let artifact = build_width_candidate(proof).map_err(OwnO0Error::RouteRejected)?;
            let observed =
                width_validate::validate_emission(proof, artifact.bytes(), artifact.emission())
                    .map_err(OwnO0Error::ModelRejected)?;
            (Candidate::Width(artifact), observed)
        }
    };
    let result = OwnO0Artifact {
        proof,
        candidate,
        observed,
    };
    result.check_binding(proof, route)?;
    Ok(result)
}
