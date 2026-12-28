//! Private verified-backend migration seam. Only explicitly selected,
//! independently model-checked executable scopes are represented here.
//! No auto-profile selection, route retry, file/path or host execution API.
use super::{
    Artifact, build_candidate,
    direct::{DirectArtifact, build_direct_candidate},
    direct_validate,
    loop_artifact::{LoopArtifact, build_loop_candidate},
    loop_validate, validate,
    width::{WidthArtifact, build_width_candidate},
    width_validate,
};
use rable_logic::VerifiedProgram;
use rable_semantics::{ElfObservation, O0MachineObservation};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum VerifiedExecutableRoute {
    ClosedScalar,
    ClosedWidth,
    ClosedScalarDirect,
    RankedScalarLoop,
}

// Keep the original route-specific artifact and evidence together. A common
// byte buffer alone would lose the direct ABI witness or typed loop/width
// source metadata, making exact binding impossible to repeat.
#[derive(Debug)]
enum ModelledExecutable {
    ClosedScalar {
        artifact: Artifact,
        observed: ElfObservation,
    },
    ClosedWidth {
        artifact: WidthArtifact,
        observed: ElfObservation,
    },
    ClosedScalarDirect {
        artifact: DirectArtifact,
        observed: O0MachineObservation,
    },
    RankedScalarLoop {
        artifact: LoopArtifact,
        observed: ElfObservation,
    },
}

impl ModelledExecutable {
    fn compile(proof: &VerifiedProgram, route: VerifiedExecutableRoute) -> Result<Self, String> {
        // Exactly one explicit specialized producer is selected. There is
        // deliberately no fallback (not even to another private route).
        let candidate = match route {
            VerifiedExecutableRoute::ClosedScalar => {
                let artifact = build_candidate(proof)?;
                let observed = validate::observe(proof, &artifact)?;
                Self::ClosedScalar { artifact, observed }
            }
            VerifiedExecutableRoute::ClosedWidth => {
                let artifact = build_width_candidate(proof)?;
                let observed = width_validate::validate_emission(
                    proof,
                    artifact.bytes(),
                    artifact.emission(),
                )?;
                Self::ClosedWidth { artifact, observed }
            }
            VerifiedExecutableRoute::ClosedScalarDirect => {
                let artifact = build_direct_candidate(proof)?;
                let observed = direct_validate::validate(proof, &artifact)?;
                Self::ClosedScalarDirect { artifact, observed }
            }
            VerifiedExecutableRoute::RankedScalarLoop => {
                let artifact = build_loop_candidate(proof)?;
                let observed =
                    loop_validate::validate_emission(proof, artifact.bytes(), artifact.emission())?;
                Self::RankedScalarLoop { artifact, observed }
            }
        };
        candidate.check_binding(proof, route)?;
        Ok(candidate)
    }

    fn route(&self) -> VerifiedExecutableRoute {
        match self {
            Self::ClosedScalar { .. } => VerifiedExecutableRoute::ClosedScalar,
            Self::ClosedWidth { .. } => VerifiedExecutableRoute::ClosedWidth,
            Self::ClosedScalarDirect { .. } => VerifiedExecutableRoute::ClosedScalarDirect,
            Self::RankedScalarLoop { .. } => VerifiedExecutableRoute::RankedScalarLoop,
        }
    }

    fn bytes(&self) -> &[u8] {
        match self {
            Self::ClosedScalar { artifact, .. } => artifact.bytes(),
            Self::ClosedWidth { artifact, .. } => artifact.bytes(),
            Self::ClosedScalarDirect { artifact, .. } => artifact.bytes(),
            Self::RankedScalarLoop { artifact, .. } => artifact.bytes(),
        }
    }

    fn observation(&self) -> &ElfObservation {
        match self {
            Self::ClosedScalar { observed, .. }
            | Self::ClosedWidth { observed, .. }
            | Self::RankedScalarLoop { observed, .. } => observed,
            Self::ClosedScalarDirect { observed, .. } => &observed.elf,
        }
    }

    fn direct_observation(&self) -> Option<&O0MachineObservation> {
        if let Self::ClosedScalarDirect { observed, .. } = self {
            Some(observed)
        } else {
            None
        }
    }

    fn check_binding(
        &self,
        proof: &VerifiedProgram,
        route: VerifiedExecutableRoute,
    ) -> Result<(), String> {
        if route != self.route() {
            return Err("private O0 explicit route binding differs".into());
        }
        match self {
            Self::ClosedScalar { artifact, .. } => artifact.check_binding(proof),
            Self::ClosedWidth { artifact, .. } => artifact.check_binding(proof),
            Self::ClosedScalarDirect { artifact, .. } => artifact.check_binding(proof),
            Self::RankedScalarLoop { artifact, .. } => artifact.check_binding(proof),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn proof(source: &str) -> VerifiedProgram {
        let syntax = rable_syntax::parse(source).unwrap();
        let mir = rable_mir::lower(&syntax).unwrap();
        rable_logic::verify(&mir).verified.unwrap()
    }

    #[test]
    fn each_explicit_owned_route_retains_original_private_evidence() {
        use VerifiedExecutableRoute::*;
        let cases = [
            (
                ClosedScalar,
                "#[verified] #[total] fn main()->u64 ensures{result==298}{let x:u64=149;return x*2;}",
                298u64,
            ),
            (
                ClosedWidth,
                "#[verified] #[total] fn main()->i8 ensures{result==-1}{let x:i8=0;return ~x;}",
                u64::MAX,
            ),
            (
                ClosedScalarDirect,
                "#[verified] #[total] fn identity(x:u64)->u64 ensures{result==x}{return x;} #[verified] #[total] fn main()->u64 ensures{result==298}{return identity(298);}",
                298,
            ),
            (
                RankedScalarLoop,
                "#[verified] #[total] fn main()->u64 ensures{result==3}{let mut x:u64=0;while x<3 invariant{x<=3} decreases{3-x}{x=x+1;}return x;}",
                3,
            ),
        ];
        for (route, source, full) in cases {
            let p = proof(source);
            let artifact = ModelledExecutable::compile(&p, route).unwrap();
            assert_eq!(artifact.route(), route);
            assert_eq!(artifact.observation().exit_arg, full);
            assert_eq!(artifact.observation().exit, full as u8);
            assert_eq!(artifact.bytes()[..4], *b"\x7fELF");
            assert!(artifact.check_binding(&p, route).is_ok());
            if route == ClosedScalarDirect {
                let trace = artifact.direct_observation().unwrap();
                assert_eq!(trace.max_depth, 2);
                assert!(!trace.events.is_empty());
            } else {
                assert!(artifact.direct_observation().is_none());
            }
            let unrelated =
                proof("#[verified] #[total] fn main()->u64 ensures{result==42}{return 42;}");
            assert!(artifact.check_binding(&unrelated, route).is_err());
        }
    }

    #[test]
    fn explicit_unsupported_route_never_falls_back_to_supported_one() {
        use VerifiedExecutableRoute::*;
        let narrow = proof("#[verified] #[total] fn main()->i8 ensures{result==-1}{return -1;}");
        assert!(ModelledExecutable::compile(&narrow, ClosedScalar).is_err());
        let valid = ModelledExecutable::compile(&narrow, ClosedWidth).unwrap();
        assert!(valid.check_binding(&narrow, ClosedScalar).is_err());
        let looped = proof(
            "#[verified] #[total] fn main()->u64 ensures{result==3}{let mut x:u64=0;while x<3 invariant{x<=3} decreases{3-x}{x=x+1;}return x;}",
        );
        assert!(ModelledExecutable::compile(&looped, ClosedWidth).is_err());
        assert!(ModelledExecutable::compile(&looped, RankedScalarLoop).is_ok());
        let scalar = proof("#[verified] #[total] fn main()->u64 ensures{result==42}{return 42;}");
        assert!(ModelledExecutable::compile(&scalar, ClosedScalarDirect).is_err());
        assert!(ModelledExecutable::compile(&scalar, ClosedScalar).is_ok());
    }
}
