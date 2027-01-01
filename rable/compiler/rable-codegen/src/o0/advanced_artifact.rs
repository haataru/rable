//! Private immutable dynamic Copy and wide-direct scalar evidence gates.
//! Each keeps exact source-derived metadata through independent comparison;
//! neither authorizes file publication, host execution or public admission.
use super::{
    Text, elf, payload,
    wide_direct::{WideDirectEmission, emit_wide_direct, emit_wide_direct_stack32},
};
use super::{
    copy_emit::dynamic::{DynamicEmission, emit_dynamic_copy},
    width::same_emission,
};
#[cfg(test)]
use super::{copy_validate::dynamic as dynamic_validate, wide_validate};
use rable_logic::VerifiedProgram;
use rable_mir::Program;
#[cfg(test)]
use rable_semantics::{ElfObservation, O0MachineObservation};

#[derive(Debug)]
pub(super) struct DynamicCandidate {
    original: Program,
    emission: DynamicEmission,
    bytes: Vec<u8>,
}
impl DynamicCandidate {
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(super) fn emission(&self) -> &DynamicEmission {
        &self.emission
    }
    pub(super) fn build(proof: &VerifiedProgram) -> Result<Self, String> {
        let emission = emit_dynamic_copy(proof)?;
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
            return Err("private dynamic Copy original proof differs".into());
        }
        let exact = emit_dynamic_copy(proof)?;
        if !same_emission(&exact.core, &self.emission.core)
            || exact.local_words != self.emission.local_words
            || exact.stage_words != self.emission.stage_words
            || exact.scalar_words != self.emission.scalar_words
            || exact.static_stages != self.emission.static_stages
            || exact.dynamic_stages != self.emission.dynamic_stages
        {
            return Err("private dynamic Copy original dispatch/stage identity differs".into());
        }
        let text = Text::new(self.emission.core.bytes.clone(), 0)?;
        elf::validate(&self.bytes, &payload(&text)?, 0)
    }
}

#[derive(Debug)]
#[cfg(test)]
pub(super) struct DynamicValidated {
    candidate: DynamicCandidate,
    observed: ElfObservation,
}
#[cfg(test)]
impl DynamicValidated {
    pub(super) fn build(proof: &VerifiedProgram) -> Result<Self, String> {
        let candidate = DynamicCandidate::build(proof)?;
        let observed =
            dynamic_validate::validate_emission(proof, candidate.bytes(), candidate.emission())?;
        candidate.check_binding(proof)?;
        Ok(Self {
            candidate,
            observed,
        })
    }
    pub(super) fn bytes(&self) -> &[u8] {
        &self.candidate.bytes
    }
    pub(super) fn observation(&self) -> &ElfObservation {
        &self.observed
    }
    pub(super) fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), String> {
        self.candidate.check_binding(proof)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum WideMode {
    Register6,
    Stack32,
}
impl WideMode {
    fn emit(self, proof: &VerifiedProgram) -> Result<WideDirectEmission, String> {
        match self {
            Self::Register6 => emit_wide_direct(proof),
            Self::Stack32 => emit_wide_direct_stack32(proof),
        }
    }
}

#[derive(Debug)]
pub(super) struct WideCandidate {
    mode: WideMode,
    original: Program,
    emission: WideDirectEmission,
    bytes: Vec<u8>,
}
impl WideCandidate {
    pub(super) fn build(proof: &VerifiedProgram) -> Result<Self, String> {
        Self::build_mode(proof, WideMode::Register6)
    }
    pub(super) fn build_stack32(proof: &VerifiedProgram) -> Result<Self, String> {
        Self::build_mode(proof, WideMode::Stack32)
    }
    fn build_mode(proof: &VerifiedProgram, mode: WideMode) -> Result<Self, String> {
        let emission = mode.emit(proof)?;
        let bytes = super::image(&Text::new(emission.bytes.clone(), 0)?)?;
        let candidate = Self {
            mode,
            original: proof.program().clone(),
            emission,
            bytes,
        };
        candidate.check_binding_mode(proof, mode)?;
        Ok(candidate)
    }
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(super) fn emission(&self) -> &WideDirectEmission {
        &self.emission
    }
    pub(super) fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), String> {
        self.check_binding_mode(proof, WideMode::Register6)
    }
    pub(super) fn check_stack32_binding(&self, proof: &VerifiedProgram) -> Result<(), String> {
        self.check_binding_mode(proof, WideMode::Stack32)
    }
    fn check_binding_mode(&self, proof: &VerifiedProgram, mode: WideMode) -> Result<(), String> {
        if self.original != *proof.program() || self.mode != mode {
            return Err("private wide direct original proof or explicit transport differs".into());
        }
        let exact = mode.emit(proof)?;
        if exact != self.emission {
            return Err("private wide direct original function/check/call metadata differs".into());
        }
        let text = Text::new(self.emission.bytes.clone(), 0)?;
        elf::validate(&self.bytes, &payload(&text)?, 0)
    }
}

#[derive(Debug)]
#[cfg(test)]
pub(super) struct WideValidated {
    candidate: WideCandidate,
    observed: O0MachineObservation,
}
#[cfg(test)]
impl WideValidated {
    pub(super) fn build(proof: &VerifiedProgram) -> Result<Self, String> {
        let candidate = WideCandidate::build(proof)?;
        let observed =
            wide_validate::validate_emission(proof, candidate.bytes(), candidate.emission())?;
        candidate.check_binding(proof)?;
        Ok(Self {
            candidate,
            observed,
        })
    }
    pub(super) fn bytes(&self) -> &[u8] {
        &self.candidate.bytes
    }
    pub(super) fn observation(&self) -> &O0MachineObservation {
        &self.observed
    }
    pub(super) fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), String> {
        self.candidate.check_binding(proof)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn proof(source: &str) -> VerifiedProgram {
        let parsed = rable_syntax::parse(source).unwrap();
        let mir = rable_mir::lower(&parsed).unwrap();
        rable_logic::verify(&mir).verified.unwrap()
    }
    #[test]
    fn retained_dynamic_copy_binding_seals_original_index_and_dispatch() {
        let p = proof(
            "#[verified] #[total] fn main()->u16 ensures{result==42}{let mut a:[u16;3]=[7,9,42];let i:u64=1;let j:u64=2;a[i]=a[j];return a[i];}",
        );
        let other = proof("#[verified] #[total] fn main()->u16 ensures{result==42}{return 42;}");
        let model = DynamicValidated::build(&p).unwrap();
        assert_eq!(model.observation().exit_arg, 42);
        assert_eq!(&model.bytes()[..4], b"\x7fELF");
        assert!(model.check_binding(&p).is_ok());
        assert!(model.check_binding(&other).is_err());
        let mut tamper = DynamicCandidate::build(&p).unwrap();
        tamper.emission.dynamic_stages[0].access.index_local ^= 1;
        assert!(tamper.check_binding(&p).is_err());
        let mut tamper = DynamicCandidate::build(&p).unwrap();
        *tamper.bytes.last_mut().unwrap() ^= 1;
        assert!(tamper.check_binding(&p).is_err());
    }
    #[test]
    fn retained_wide_direct_binding_seals_canonical_full_call_trace() {
        let p = proof(
            "#[verified] #[total] fn identity(x:i8, yes:bool, other:u16)->i8 ensures{result==x}{return x;} #[verified] #[total] fn main()->i8 ensures{result==-1}{let x:i8=-1;let u:u16=65535;return identity(x,true,u);}",
        );
        let other = proof("#[verified] #[total] fn main()->u8 ensures{result==255}{return 255;}");
        let model = WideValidated::build(&p).unwrap();
        assert_eq!(model.observation().elf.exit_arg, u64::MAX);
        assert_eq!(model.observation().max_depth, 2);
        assert_eq!(&model.bytes()[..4], b"\x7fELF");
        assert!(model.check_binding(&p).is_ok());
        assert!(model.check_binding(&other).is_err());
        let mut tamper = WideCandidate::build(&p).unwrap();
        tamper.emission.calls[0].offset ^= 1;
        assert!(tamper.check_binding(&p).is_err());
        let mut tamper = WideCandidate::build(&p).unwrap();
        tamper.emission.functions[0].frame_bytes ^= 16;
        assert!(tamper.check_binding(&p).is_err());
    }
}
