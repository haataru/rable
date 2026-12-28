//! Private immutable fixed Copy candidate. Preserve all original typed stage
//! and lane metadata until the independent source/decoded comparison passes.
#[cfg(test)]
use super::copy_validate;
use super::{
    Text,
    copy_emit::{CopyEmission, emit_copy},
    elf, payload,
    width::same_emission,
};
use rable_logic::VerifiedProgram;
use rable_mir::Program;
#[cfg(test)]
use rable_semantics::ElfObservation;

#[derive(Debug)]
pub(super) struct CopyCandidate {
    original: Program,
    emission: CopyEmission,
    bytes: Vec<u8>,
}
impl CopyCandidate {
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(super) fn emission(&self) -> &CopyEmission {
        &self.emission
    }
    pub(super) fn build(proof: &VerifiedProgram) -> Result<Self, String> {
        let emission = emit_copy(proof)?;
        let bytes = super::image(&Text::new(emission.core.bytes.clone(), 0)?)?;
        let candidate = Self {
            original: proof.program().clone(),
            emission,
            bytes,
        };
        candidate.check_binding(proof)?;
        Ok(candidate)
    }
    pub(super) fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), String> {
        if self.original != *proof.program() {
            return Err("private Copy original proof differs".into());
        }
        let exact = emit_copy(proof)?;
        if !same_emission(&exact.core, &self.emission.core)
            || exact.local_words != self.emission.local_words
            || exact.stage_words != self.emission.stage_words
            || exact.scalar_words != self.emission.scalar_words
            || exact.stages != self.emission.stages
        {
            return Err("private Copy original emission/stage identity differs".into());
        }
        let text = Text::new(self.emission.core.bytes.clone(), 0)?;
        elf::validate(&self.bytes, &payload(&text)?, 0)
    }
}

/// The full original source and independent actual stage/commit lane trace
/// have matched for this exact deterministic candidate. No public admission,
/// file creation or host execution authority is conferred by this evidence.
#[derive(Debug)]
#[cfg(test)]
pub(super) struct CopyValidated {
    candidate: CopyCandidate,
    observation: ElfObservation,
}
#[cfg(test)]
impl CopyValidated {
    pub(super) fn build(proof: &VerifiedProgram) -> Result<Self, String> {
        let candidate = CopyCandidate::build(proof)?;
        let observation =
            copy_validate::validate_emission(proof, candidate.bytes(), candidate.emission())?;
        candidate.check_binding(proof)?;
        Ok(Self {
            candidate,
            observation,
        })
    }
    pub(super) fn bytes(&self) -> &[u8] {
        &self.candidate.bytes
    }
    pub(super) fn observation(&self) -> &ElfObservation {
        &self.observation
    }
    pub(super) fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), String> {
        self.candidate.check_binding(proof)
    }
}

#[test]
fn private_copy_artifact_keeps_full_original_stage_binding_no_launch() {
    fn proof(source: &str) -> VerifiedProgram {
        let parsed = rable_syntax::parse(source).unwrap();
        let mir = rable_mir::lower(&parsed).unwrap();
        rable_logic::verify(&mir).verified.unwrap()
    }
    let p = proof(
        "#[verified] #[total] fn main()->u64 ensures{result==42}{let mut a:[u64;2]=[7,42];a=a;return a[1];}",
    );
    let other = proof("#[verified] #[total] fn main()->u64 ensures{result==42}{return 42;}");
    let matched = CopyValidated::build(&p).unwrap();
    assert_eq!(matched.observation().exit_arg, 42);
    assert_eq!(&matched.bytes()[..4], b"\x7fELF");
    assert!(matched.check_binding(&p).is_ok());
    assert!(matched.check_binding(&other).is_err());
    let mut altered = CopyCandidate::build(&p).unwrap();
    altered.emission.stages[0].commit_start ^= 1;
    assert!(altered.check_binding(&p).is_err());
    let mut altered = CopyCandidate::build(&p).unwrap();
    altered.emission.stage_words ^= 1;
    assert!(altered.check_binding(&p).is_err());
    let mut altered = CopyCandidate::build(&p).unwrap();
    *altered.bytes.last_mut().unwrap() ^= 1;
    assert!(altered.check_binding(&p).is_err());
}
