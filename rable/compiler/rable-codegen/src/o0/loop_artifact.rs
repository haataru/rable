//! Private immutable ranked-loop O0 candidate, separate from the acyclic
//! width and direct-call gates. No generated process or public admission.
#[cfg(test)]
use super::loop_validate;
use super::{
    Text, elf, payload,
    width::same_emission,
    width_emit::{LoopEmission, emit_loop_width},
};
use rable_logic::VerifiedProgram;
use rable_mir::Program;
#[cfg(test)]
use rable_semantics::ElfObservation;

#[derive(Debug)]
pub(super) struct LoopArtifact {
    program: Program,
    emission: LoopEmission,
    bytes: Vec<u8>,
}

impl LoopArtifact {
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub(super) fn emission(&self) -> &LoopEmission {
        &self.emission
    }

    pub(super) fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), String> {
        if self.program != *proof.program() {
            return Err("loop O0 artifact retains a different verified MIR".into());
        }
        // Re-emitting the exact original is a binding check, not an
        // independent machine proof and never a bound on trip count.
        let expected = emit_loop_width(proof)?;
        if !same_emission(&expected.width, &self.emission.width)
            || expected.edges != self.emission.edges
            || expected.headers != self.emission.headers
        {
            return Err("loop O0 artifact differs from original text or edge metadata".into());
        }
        let text = Text::new(self.emission.width.bytes.clone(), 0)?;
        elf::validate(self.bytes(), &payload(&text)?, 0)
    }
}

pub(super) fn build_loop_candidate(proof: &VerifiedProgram) -> Result<LoopArtifact, String> {
    let emission = emit_loop_width(proof)?;
    let text = Text::new(emission.width.bytes.clone(), 0)?;
    let candidate = LoopArtifact {
        program: proof.program().clone(),
        emission,
        bytes: super::image(&text)?,
    };
    candidate.check_binding(proof)?;
    Ok(candidate)
}

/// This sealed result retains the same immutable data candidate after an
/// independent original-source and decoded edge chronology comparison.
/// No observed loop count grants general execution authority.
#[cfg(test)]
struct LoopValidated {
    artifact: LoopArtifact,
    observation: ElfObservation,
}

#[cfg(test)]
fn build_loop_validated(proof: &VerifiedProgram) -> Result<LoopValidated, String> {
    let artifact = build_loop_candidate(proof)?;
    let observation =
        loop_validate::validate_emission(proof, artifact.bytes(), artifact.emission())?;
    artifact.check_binding(proof)?;
    Ok(LoopValidated {
        artifact,
        observation,
    })
}

#[test]
fn private_loop_artifact_exact_retained_binding_no_launch() {
    fn proof(source: &str) -> VerifiedProgram {
        let parsed = rable_syntax::parse(source).unwrap();
        let mir = rable_mir::lower(&parsed).unwrap();
        rable_logic::verify(&mir).verified.unwrap()
    }
    let original = proof(
        "#[verified] #[total] fn main()->u64 ensures{result==3}{let mut x:u64=0;while x<3 invariant{x<=3} decreases{3-x}{x=x+1;}return x;}",
    );
    let plain = proof("#[verified] #[total] fn main()->u64 ensures{result==3}{return 3;}");
    let accepted = build_loop_validated(&original).unwrap();
    assert_eq!(
        (accepted.observation.exit_arg, accepted.observation.exit),
        (3, 3)
    );
    let accepted = accepted.artifact;
    assert_eq!(accepted.emission().headers.len(), 1);
    assert!(!accepted.emission().headers[0].backedges.is_empty());
    assert!(accepted.check_binding(&original).is_ok());
    assert!(accepted.check_binding(&plain).is_err());
    assert!(build_loop_candidate(&plain).is_err());
    assert!(super::width::build_width_candidate(&original).is_err());
    assert!(super::width::build_width_candidate(&plain).is_ok());

    let mut altered = build_loop_candidate(&original).unwrap();
    altered.emission.headers[0].backedges.clear();
    assert!(altered.check_binding(&original).is_err());
    let mut altered = build_loop_candidate(&original).unwrap();
    altered.emission.edges[0].offset ^= 1;
    assert!(altered.check_binding(&original).is_err());
    let mut altered = build_loop_candidate(&original).unwrap();
    *altered.bytes.last_mut().unwrap() ^= 1;
    assert!(altered.check_binding(&original).is_err());
}
