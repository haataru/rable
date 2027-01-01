//! Non-default, certificate-specific ordinary executable builds. Keep the
//! original admission route separate from the machine lowering route.
//! No caller-supplied VerifiedProgram, raw ELF, producer discovery or retry.
use super::{
    experimental::{OwnO0Error, OwnO0Route, compile_experimental_own_o0},
    experimental_publish::{OwnO0PublishError, publish_experimental_own_o0},
};
use rable_logic::{
    CertifiedProgram, VerifiedProgram, certify_linear, check_portable,
    portable::{PortableProof, QueryEvidence},
};
use rable_mir::Program;
use std::path::Path;

/// What was independently checked by the selected source admission route.
/// Linear certification checks actual UNSAT scripts, not SAT witnesses.
/// Portable replay, in contrast, checks the complete supplied query history
/// (SAT witnesses and UNSAT certificates) without a solver.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OwnO0BuildEvidence {
    Portable {
        sat: usize,
        unsat: usize,
    },
    Linear {
        total_queries: usize,
        unsat_certificates: usize,
    },
}

/// Observed result of an already published data artifact; not proof or an
/// authority for a subsequent publication. Full result is independently
/// modeled from the generated image, not observed by launching it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OwnO0ReplayBuildReport {
    pub evidence: OwnO0BuildEvidence,
    pub route: OwnO0Route,
    pub full_return_word: u64,
    pub modeled_exit_status: u8,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OwnO0ReplayBuildError {
    PortableReplayRejected(String),
    LinearCertificationRejected(String),
    CompileRejected(OwnO0Error),
    PublishRejected(OwnO0PublishError),
}
impl std::fmt::Display for OwnO0ReplayBuildError {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::PortableReplayRejected(why) => {
                write!(out, "own O0 portable replay rejected: {why}")
            }
            Self::LinearCertificationRejected(why) => {
                write!(out, "own O0 linear certification rejected: {why}")
            }
            Self::CompileRejected(why) => write!(out, "{why}"),
            Self::PublishRejected(why) => write!(out, "{why}"),
        }
    }
}
impl std::error::Error for OwnO0ReplayBuildError {}

// These values cannot be constructed by a caller from an ordinarily verified
// source. The verified token and evidence are retained together until the
// exact route's emitted image has been checked and published.
enum Admission {
    Portable {
        replayed: VerifiedProgram,
        sat: usize,
        unsat: usize,
    },
    Linear(CertifiedProgram),
}
impl Admission {
    fn portable(
        program: &Program,
        portable: &PortableProof,
    ) -> Result<Self, OwnO0ReplayBuildError> {
        let replayed = check_portable(program, portable)
            .map_err(|why| OwnO0ReplayBuildError::PortableReplayRejected(why.to_string()))?;
        if replayed.program() != program {
            return Err(OwnO0ReplayBuildError::PortableReplayRejected(
                "original MIR differs".into(),
            ));
        }
        let sat = portable
            .queries
            .iter()
            .filter(|q| matches!(q.evidence, QueryEvidence::Sat(_)))
            .count();
        Ok(Self::Portable {
            replayed,
            sat,
            unsat: portable.queries.len() - sat,
        })
    }

    fn linear(program: &Program) -> Result<Self, OwnO0ReplayBuildError> {
        let certified = certify_linear(program)
            .map_err(|why| OwnO0ReplayBuildError::LinearCertificationRejected(why.to_string()))?;
        if certified.verified().program() != program {
            return Err(OwnO0ReplayBuildError::LinearCertificationRejected(
                "original MIR differs".into(),
            ));
        }
        Ok(Self::Linear(certified))
    }

    fn build(
        &self,
        route: OwnO0Route,
        output: &Path,
    ) -> Result<OwnO0ReplayBuildReport, OwnO0ReplayBuildError> {
        let (proof, evidence) = match self {
            Self::Portable {
                replayed,
                sat,
                unsat,
            } => (
                replayed,
                OwnO0BuildEvidence::Portable {
                    sat: *sat,
                    unsat: *unsat,
                },
            ),
            Self::Linear(certified) => (
                certified.verified(),
                OwnO0BuildEvidence::Linear {
                    total_queries: certified.total_queries(),
                    unsat_certificates: certified.certificates().len(),
                },
            ),
        };
        // The first replay-bound executable contract covers these three
        // scalar producers only. Do not silently extend the admitted route
        // set when the general experimental enum acquires more variants.
        if !matches!(
            route,
            OwnO0Route::ClosedScalar | OwnO0Route::ClosedWidth | OwnO0Route::ClosedScalarDirect
        ) {
            return Err(OwnO0ReplayBuildError::CompileRejected(
                OwnO0Error::RouteRejected("outside replay-bound scalar executable scope".into()),
            ));
        }
        let artifact = compile_experimental_own_o0(proof, route)
            .map_err(OwnO0ReplayBuildError::CompileRejected)?;
        let report = OwnO0ReplayBuildReport {
            evidence,
            route: artifact.route(),
            full_return_word: artifact.full_return_word(),
            modeled_exit_status: artifact.modeled_exit_status(),
        };
        // Same immutable token borrowed from this admission. Existing
        // publisher rebinds route/proof, checks staged bytes and atomically
        // links without replacing an existing destination.
        publish_experimental_own_o0(&artifact, proof, route, output)
            .map_err(OwnO0ReplayBuildError::PublishRejected)?;
        Ok(report)
    }
}

/// Independently replay the supplied portable evidence against the exact
/// original typed MIR. On success only, lower through the explicitly chosen
/// own O0 route, independently model the image, and publish it no-clobber.
/// No new solver query, legacy emitter, host execution or fallback occurs.
/// The initial scope is ClosedScalar, ClosedWidth and ClosedScalarDirect.
/// Available only on the existing experimental Linux x86-64 feature.
///
/// An ordinary verified token is not portable evidence:
/// ```compile_fail
/// use rable_codegen::{build_experimental_own_o0_portable, OwnO0Route};
/// use rable_logic::VerifiedProgram;
/// use std::path::Path;
/// fn attempt(v: &VerifiedProgram) {
///     build_experimental_own_o0_portable(v.program(), v, OwnO0Route::ClosedScalar, Path::new("x"));
/// }
/// ```
pub fn build_experimental_own_o0_portable(
    program: &Program,
    portable: &PortableProof,
    route: OwnO0Route,
    output: &Path,
) -> Result<OwnO0ReplayBuildReport, OwnO0ReplayBuildError> {
    Admission::portable(program, portable)?.build(route, output)
}

/// Certify the original typed MIR with the existing independent linear
/// certificate pipeline, then build only through the specified own O0 route.
/// This pipeline does use the solver to generate the original UNSAT queries;
/// unsupported linear evidence fails closed, not ordinary verification or
/// a different native producer. Publication has the experimental no-clobber
/// contract. Neither this nor the portable API changes the default CLI.
///
/// An ordinary verified token is not a linear certificate:
/// ```compile_fail
/// use rable_codegen::{build_experimental_own_o0_linear, OwnO0Route};
/// use rable_logic::VerifiedProgram;
/// use std::path::Path;
/// fn attempt(v: &VerifiedProgram) {
///     build_experimental_own_o0_linear(v, OwnO0Route::ClosedScalar, Path::new("x"));
/// }
/// ```
pub fn build_experimental_own_o0_linear(
    program: &Program,
    route: OwnO0Route,
    output: &Path,
) -> Result<OwnO0ReplayBuildReport, OwnO0ReplayBuildError> {
    Admission::linear(program)?.build(route, output)
}
