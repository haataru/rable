//! Private verified-backend migration seam. Only explicitly selected,
//! independently model-checked executable scopes are represented here.
//! No auto-profile selection, route retry, file/path or host execution API.
use super::{
    Artifact, build_candidate,
    copy_artifact::CopyValidated,
    direct::{DirectArtifact, build_direct_candidate},
    direct_validate, freestanding_object,
    loop_artifact::{LoopArtifact, build_loop_candidate},
    loop_validate, scalar_wide_object, validate,
    width::{WidthArtifact, build_width_candidate},
    width_validate,
};
use rable_logic::VerifiedProgram;
use rable_semantics::{ElfObservation, O0MachineObservation, ScalarObservation};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum VerifiedExecutableRoute {
    ClosedScalar,
    ClosedWidth,
    ClosedScalarDirect,
    RankedScalarLoop,
    FixedCopy,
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
    FixedCopy(CopyValidated),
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
            VerifiedExecutableRoute::FixedCopy => Self::FixedCopy(CopyValidated::build(proof)?),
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
            Self::FixedCopy(_) => VerifiedExecutableRoute::FixedCopy,
        }
    }

    fn bytes(&self) -> &[u8] {
        match self {
            Self::ClosedScalar { artifact, .. } => artifact.bytes(),
            Self::ClosedWidth { artifact, .. } => artifact.bytes(),
            Self::ClosedScalarDirect { artifact, .. } => artifact.bytes(),
            Self::RankedScalarLoop { artifact, .. } => artifact.bytes(),
            Self::FixedCopy(artifact) => artifact.bytes(),
        }
    }

    fn observation(&self) -> &ElfObservation {
        match self {
            Self::ClosedScalar { observed, .. }
            | Self::ClosedWidth { observed, .. }
            | Self::RankedScalarLoop { observed, .. } => observed,
            Self::ClosedScalarDirect { observed, .. } => &observed.elf,
            Self::FixedCopy(artifact) => artifact.observation(),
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
            Self::FixedCopy(artifact) => artifact.check_binding(proof),
        }
    }
}

/// Object output is a separate target: an ET_REL file is not a process
/// image and a checked scalar call is not a process status projection.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum VerifiedObjectRoute {
    SelectedClosed,
    SelectedDirect,
    SelectedCheckedScalar,
}

#[derive(Debug)]
enum ModelledObject {
    SelectedClosed {
        artifact: freestanding_object::Candidate,
        entry: String,
        observed: ElfObservation,
    },
    SelectedDirect {
        artifact: freestanding_object::DirectCandidate,
        entry: String,
        observed: O0MachineObservation,
    },
    SelectedCheckedScalar {
        artifact: scalar_wide_object::Candidate,
        entry: String,
        words: Vec<u64>,
        observed: ScalarObservation,
    },
}
impl ModelledObject {
    /// A finite explicit model invocation of the selected original entry.
    /// The checked route retains exactly the modeled raw input words and
    /// full (status, value) pair. It does not certify every future ABI call.
    fn compile(
        proof: &VerifiedProgram,
        route: VerifiedObjectRoute,
        entry: &str,
        words: &[u64],
    ) -> Result<Self, String> {
        let modelled = match route {
            VerifiedObjectRoute::SelectedClosed if words.is_empty() => {
                let artifact = freestanding_object::Candidate::build(proof, entry)?;
                let observed = artifact.observe(proof, entry)?;
                Self::SelectedClosed {
                    artifact,
                    entry: entry.to_owned(),
                    observed,
                }
            }
            VerifiedObjectRoute::SelectedDirect if words.is_empty() => {
                let artifact = freestanding_object::DirectCandidate::build(proof, entry)?;
                let observed = artifact.observe(proof, entry)?;
                Self::SelectedDirect {
                    artifact,
                    entry: entry.to_owned(),
                    observed,
                }
            }
            VerifiedObjectRoute::SelectedCheckedScalar => {
                let artifact = scalar_wide_object::Candidate::build(proof, entry)?;
                let observed = artifact.observe(proof, entry, words)?;
                Self::SelectedCheckedScalar {
                    artifact,
                    entry: entry.to_owned(),
                    words: words.to_vec(),
                    observed,
                }
            }
            _ => return Err("private selected no-argument object rejects raw words".into()),
        };
        modelled.check_binding(proof, route, entry, words)?;
        Ok(modelled)
    }

    fn bytes(&self) -> &[u8] {
        match self {
            Self::SelectedClosed { artifact, .. } => artifact.bytes(),
            Self::SelectedDirect { artifact, .. } => artifact.bytes(),
            Self::SelectedCheckedScalar { artifact, .. } => artifact.bytes(),
        }
    }

    fn check_binding(
        &self,
        proof: &VerifiedProgram,
        route: VerifiedObjectRoute,
        entry: &str,
        words: &[u64],
    ) -> Result<(), String> {
        match (self, route) {
            (
                Self::SelectedClosed {
                    artifact,
                    entry: original,
                    ..
                },
                VerifiedObjectRoute::SelectedClosed,
            ) if original == entry && words.is_empty() => artifact.check_binding(proof, entry),
            (
                Self::SelectedDirect {
                    artifact,
                    entry: original,
                    ..
                },
                VerifiedObjectRoute::SelectedDirect,
            ) if original == entry && words.is_empty() => artifact.check_binding(proof, entry),
            (
                Self::SelectedCheckedScalar {
                    artifact,
                    entry: original,
                    words: retained,
                    ..
                },
                VerifiedObjectRoute::SelectedCheckedScalar,
            ) if original == entry && retained == words => artifact.check_binding(proof, entry),
            _ => Err("private O0 object route, selected entry or modeled words differ".into()),
        }
    }

    fn closed_observation(&self) -> Option<&ElfObservation> {
        match self {
            Self::SelectedClosed { observed, .. } => Some(observed),
            Self::SelectedDirect { observed, .. } => Some(&observed.elf),
            Self::SelectedCheckedScalar { .. } => None,
        }
    }
    fn checked_observation(&self) -> Option<&ScalarObservation> {
        if let Self::SelectedCheckedScalar { observed, .. } = self {
            Some(observed)
        } else {
            None
        }
    }
    fn direct_observation(&self) -> Option<&O0MachineObservation> {
        if let Self::SelectedDirect { observed, .. } = self {
            Some(observed)
        } else {
            None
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

    #[test]
    fn explicit_object_modes_retain_selected_source_and_full_call_result() {
        use VerifiedObjectRoute::*;
        let closed =
            proof("#[verified] #[total] fn selected()->u64 ensures{result==298}{return 298;}");
        let model = ModelledObject::compile(&closed, SelectedClosed, "selected", &[]).unwrap();
        assert_eq!(model.closed_observation().unwrap().exit_arg, 298);
        assert!(model.checked_observation().is_none());
        assert!(
            model
                .check_binding(&closed, SelectedDirect, "selected", &[])
                .is_err()
        );
        assert!(
            model
                .check_binding(&closed, SelectedClosed, "missing", &[])
                .is_err()
        );
        assert!(ModelledObject::compile(&closed, SelectedClosed, "selected", &[1]).is_err());
        // ET_REL, not ET_EXEC; the modeled ELF test caller is not this artifact.
        assert_eq!(&model.bytes()[16..18], &1u16.to_le_bytes());
        let selected = proof(
            "#[verified] #[total] fn identity(x:u64)->u64 ensures{result==x}{return x;} #[verified] #[total] fn selected()->u64 ensures{result==298}{return identity(298);}",
        );
        let model = ModelledObject::compile(&selected, SelectedDirect, "selected", &[]).unwrap();
        assert_eq!(model.closed_observation().unwrap().exit_arg, 298);
        assert_eq!(model.direct_observation().unwrap().max_depth, 2);
        assert!(
            model
                .check_binding(&selected, SelectedDirect, "selected", &[])
                .is_ok()
        );
        assert!(ModelledObject::compile(&selected, SelectedClosed, "selected", &[]).is_err());
        let checked =
            proof("#[verified] #[total] fn selected(x:i8)->i8 ensures{result==x}{return x;}");
        let valid =
            ModelledObject::compile(&checked, SelectedCheckedScalar, "selected", &[u64::MAX])
                .unwrap();
        let invalid =
            ModelledObject::compile(&checked, SelectedCheckedScalar, "selected", &[255]).unwrap();
        assert_eq!(
            valid.checked_observation(),
            Some(&ScalarObservation {
                status: 0,
                value: u64::MAX
            })
        );
        assert_eq!(
            invalid.checked_observation(),
            Some(&ScalarObservation {
                status: 1,
                value: 0
            })
        );
        assert!(valid.closed_observation().is_none());
        assert_eq!(valid.bytes(), invalid.bytes());
        assert!(
            valid
                .check_binding(&checked, SelectedCheckedScalar, "selected", &[255])
                .is_err()
        );
        assert!(ModelledObject::compile(&checked, SelectedCheckedScalar, "selected", &[]).is_err());
    }

    #[test]
    fn fixed_copy_is_explicit_and_retains_independent_original_stage_validation() {
        let p = proof(
            "#[verified] #[total] fn main()->u64 ensures{result==42}{let mut a:[u64;2]=[7,42];a=a;return a[1];}",
        );
        let model = ModelledExecutable::compile(&p, VerifiedExecutableRoute::FixedCopy).unwrap();
        assert_eq!(model.route(), VerifiedExecutableRoute::FixedCopy);
        assert_eq!(model.observation().exit_arg, 42);
        assert!(
            model
                .check_binding(&p, VerifiedExecutableRoute::FixedCopy)
                .is_ok()
        );
        assert!(
            model
                .check_binding(&p, VerifiedExecutableRoute::ClosedWidth)
                .is_err()
        );
        assert!(ModelledExecutable::compile(&p, VerifiedExecutableRoute::ClosedWidth).is_err());
    }
}
