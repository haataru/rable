//! Separate private scalar-width O0 artifact gate. The original scalar and
//! direct-call routes remain unchanged. No public admission or host launch.
#[cfg(test)]
use super::width_validate;
use super::{
    Text, elf, payload,
    width_emit::{WidthEmission, emit_width},
};
use rable_logic::VerifiedProgram;
use rable_mir::Program;
#[cfg(test)]
use rable_semantics::ElfObservation;

/// Retain the exact source proof's immutable MIR, machine text and metadata.
/// Caller-provided bytes or plans cannot enter this construction boundary.
#[derive(Debug)]
pub(super) struct WidthArtifact {
    program: Program,
    emission: WidthEmission,
    bytes: Vec<u8>,
}

pub(super) fn same_emission(left: &WidthEmission, right: &WidthEmission) -> bool {
    left.bytes == right.bytes
        && left.frame_bytes == right.frame_bytes
        && left.block_offsets == right.block_offsets
        && left.check_sites == right.check_sites
        && left.guards == right.guards
        && left.trap_offset == right.trap_offset
        && left.result == right.result
}

impl WidthArtifact {
    pub(super) fn program(&self) -> &Program {
        &self.program
    }

    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub(super) fn emission(&self) -> &WidthEmission {
        &self.emission
    }

    pub(super) fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), String> {
        if self.program() != proof.program() {
            return Err("width O0 artifact retains a different verified MIR".into());
        }
        // Deterministic reconstruction is an integrity check, not an
        // independent semantics oracle. The validator below is separate.
        let expected = emit_width(proof)?;
        if !same_emission(&expected, self.emission()) {
            return Err("width O0 artifact differs from original emission or metadata".into());
        }
        let text = Text::new(self.emission.bytes.clone(), 0)?;
        elf::validate(self.bytes(), &payload(&text)?, 0)
    }
}

pub(super) fn build_width_candidate(proof: &VerifiedProgram) -> Result<WidthArtifact, String> {
    let emission = emit_width(proof)?;
    let text = Text::new(emission.bytes.clone(), 0)?;
    let candidate = WidthArtifact {
        program: proof.program().clone(),
        emission,
        bytes: super::image(&text)?,
    };
    candidate.check_binding(proof)?;
    Ok(candidate)
}

/// Independent actual decoded model comparison covers only the closed source
/// and initial state. This is data-only evidence, never authority to run.
#[cfg(test)]
struct WidthValidated {
    artifact: WidthArtifact,
    observation: ElfObservation,
}

#[cfg(test)]
fn build_width_validated(proof: &VerifiedProgram) -> Result<WidthValidated, String> {
    let artifact = build_width_candidate(proof)?;
    let observation =
        width_validate::validate_emission(proof, artifact.bytes(), artifact.emission())?;
    artifact.check_binding(proof)?;
    Ok(WidthValidated {
        artifact,
        observation,
    })
}

#[test]
fn private_width_artifact_exact_binding_and_independent_model_no_launch() {
    fn proof(source: &str) -> VerifiedProgram {
        let parsed = rable_syntax::parse(source).unwrap();
        let mir = rable_mir::lower(&parsed).unwrap();
        rable_logic::verify(&mir).verified.unwrap()
    }
    let original =
        proof("#[verified] #[total] fn main()->i8 ensures{result==-1}{let a:i8=0;return ~a;}");
    let other = proof("#[verified] #[total] fn main()->u8 ensures{result==255}{return 255;}");
    let accepted = build_width_validated(&original).unwrap();
    assert_eq!(accepted.observation.exit_arg, u64::MAX);
    assert_eq!(accepted.observation.exit, 255);
    assert!(accepted.artifact.check_binding(&original).is_ok());
    assert!(accepted.artifact.check_binding(&other).is_err());
    let unsigned = build_width_validated(&other).unwrap();
    assert_eq!(unsigned.observation.exit_arg, 255);
    assert_eq!(unsigned.observation.exit, 255);
    assert_ne!(accepted.artifact.bytes(), unsigned.artifact.bytes());

    let mut altered = build_width_candidate(&original).unwrap();
    altered.emission.frame_bytes ^= 16;
    assert!(altered.check_binding(&original).is_err());
    let mut altered = build_width_candidate(&original).unwrap();
    let last = altered.bytes.last_mut().unwrap();
    *last ^= 1;
    assert!(altered.check_binding(&original).is_err());
    let mut altered = build_width_candidate(&original).unwrap();
    altered.emission.block_offsets[0] ^= 1;
    assert!(altered.check_binding(&original).is_err());
}
