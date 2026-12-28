//! Private verified-backend migration seam. Only explicitly selected,
//! independently model-checked executable scopes are represented here.
//! No auto-profile selection, route retry, file/path or host execution API.
use super::{
    Artifact,
    advanced_artifact::{DynamicValidated, WideValidated},
    build_candidate,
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
    DynamicCopy,
    WideDirect,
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
    DynamicCopy(DynamicValidated),
    WideDirect(WideValidated),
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
            VerifiedExecutableRoute::DynamicCopy => {
                Self::DynamicCopy(DynamicValidated::build(proof)?)
            }
            VerifiedExecutableRoute::WideDirect => Self::WideDirect(WideValidated::build(proof)?),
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
            Self::DynamicCopy(_) => VerifiedExecutableRoute::DynamicCopy,
            Self::WideDirect(_) => VerifiedExecutableRoute::WideDirect,
        }
    }

    fn bytes(&self) -> &[u8] {
        match self {
            Self::ClosedScalar { artifact, .. } => artifact.bytes(),
            Self::ClosedWidth { artifact, .. } => artifact.bytes(),
            Self::ClosedScalarDirect { artifact, .. } => artifact.bytes(),
            Self::RankedScalarLoop { artifact, .. } => artifact.bytes(),
            Self::FixedCopy(artifact) => artifact.bytes(),
            Self::DynamicCopy(artifact) => artifact.bytes(),
            Self::WideDirect(artifact) => artifact.bytes(),
        }
    }

    fn observation(&self) -> &ElfObservation {
        match self {
            Self::ClosedScalar { observed, .. }
            | Self::ClosedWidth { observed, .. }
            | Self::RankedScalarLoop { observed, .. } => observed,
            Self::ClosedScalarDirect { observed, .. } => &observed.elf,
            Self::FixedCopy(artifact) => artifact.observation(),
            Self::DynamicCopy(artifact) => artifact.observation(),
            Self::WideDirect(artifact) => &artifact.observation().elf,
        }
    }

    fn direct_observation(&self) -> Option<&O0MachineObservation> {
        match self {
            Self::ClosedScalarDirect { observed, .. } => Some(observed),
            Self::WideDirect(artifact) => Some(artifact.observation()),
            _ => None,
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
            Self::DynamicCopy(artifact) => artifact.check_binding(proof),
            Self::WideDirect(artifact) => artifact.check_binding(proof),
        }
    }
}

// Resource execution has a distinct sealed proof type and an entire finite
// history inventory, not one ordinary return. Keep both separate from the
// scalar routes: no common fallback or implicit route discovery.
use super::{typed_resource_abi::TypedResourceAbi, typed_vector_validate::FixedTypedVectorModel};
use crate::closed_resource_fixture::{FixedMixedModel, FixedRecordModel};
use rable_logic::{PreparedBoundedResourceGraph, canonical_resource::VerifiedCanonicalResource};
use rable_semantics::CanonicalMixedResourceRun;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum VerifiedResourceRoute {
    FixedByteRecord,
    FixedCanonicalMixed,
    FixedTypedVector,
}

#[derive(Clone, Copy)]
enum ResourceProof<'a, 'b, 'c> {
    Byte(&'a PreparedBoundedResourceGraph<'b, 'c>),
    Mixed(&'a VerifiedCanonicalResource<'b, 'c>),
    TypedVector(&'a TypedResourceAbi<'b>),
}

#[derive(Debug)]
enum ModelledResource<'a, 'b, 'c> {
    FixedByteRecord(Box<FixedRecordModel<'a, 'b, 'c>>),
    FixedCanonicalMixed(Box<FixedMixedModel<'a, 'b, 'c>>),
    FixedTypedVector(Box<FixedTypedVectorModel<'a, 'b>>),
}
impl<'a, 'b, 'c> ModelledResource<'a, 'b, 'c> {
    fn compile(
        proof: ResourceProof<'a, 'b, 'c>,
        route: VerifiedResourceRoute,
    ) -> Result<Self, String> {
        let artifact = match (proof, route) {
            (ResourceProof::Byte(graph), VerifiedResourceRoute::FixedByteRecord) => {
                Self::FixedByteRecord(Box::new(FixedRecordModel::build(graph)?))
            }
            (ResourceProof::Mixed(resource), VerifiedResourceRoute::FixedCanonicalMixed) => {
                Self::FixedCanonicalMixed(Box::new(FixedMixedModel::build(resource)?))
            }
            (ResourceProof::TypedVector(abi), VerifiedResourceRoute::FixedTypedVector) => {
                Self::FixedTypedVector(Box::new(FixedTypedVectorModel::build(abi)?))
            }
            _ => return Err("private O0 resource explicit route/proof kind differs".into()),
        };
        artifact.check_binding(proof, route)?;
        Ok(artifact)
    }
    fn route(&self) -> VerifiedResourceRoute {
        match self {
            Self::FixedByteRecord(_) => VerifiedResourceRoute::FixedByteRecord,
            Self::FixedCanonicalMixed(_) => VerifiedResourceRoute::FixedCanonicalMixed,
            Self::FixedTypedVector(_) => VerifiedResourceRoute::FixedTypedVector,
        }
    }
    fn bytes(&self) -> &[u8] {
        match self {
            Self::FixedByteRecord(artifact) => artifact.bytes(),
            Self::FixedCanonicalMixed(artifact) => artifact.bytes(),
            Self::FixedTypedVector(artifact) => artifact.bytes(),
        }
    }
    fn check_binding(
        &self,
        proof: ResourceProof<'_, '_, '_>,
        route: VerifiedResourceRoute,
    ) -> Result<(), String> {
        match (self, proof, route) {
            (
                Self::FixedByteRecord(artifact),
                ResourceProof::Byte(graph),
                VerifiedResourceRoute::FixedByteRecord,
            ) => artifact.check_binding(graph),
            (
                Self::FixedCanonicalMixed(artifact),
                ResourceProof::Mixed(proof),
                VerifiedResourceRoute::FixedCanonicalMixed,
            ) => artifact.check_binding(proof),
            (
                Self::FixedTypedVector(artifact),
                ResourceProof::TypedVector(abi),
                VerifiedResourceRoute::FixedTypedVector,
            ) => artifact.check_binding(abi),
            _ => Err("private O0 resource retained route/proof kind differs".into()),
        }
    }
    fn mixed_histories(&self) -> Option<&[CanonicalMixedResourceRun]> {
        match self {
            Self::FixedCanonicalMixed(artifact) => Some(artifact.histories()),
            Self::FixedByteRecord(_) | Self::FixedTypedVector(_) => None,
        }
    }
}
/// Object output is a separate target: an ET_REL file is not a process
/// image and a checked scalar call is not a process status projection.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum VerifiedObjectRoute {
    ClosedEntry,
    DirectEntry,
    CheckedScalar,
}

#[derive(Debug)]
enum ModelledObject {
    ClosedEntry {
        artifact: freestanding_object::Candidate,
        entry: String,
        observed: ElfObservation,
    },
    DirectEntry {
        artifact: freestanding_object::DirectCandidate,
        entry: String,
        observed: O0MachineObservation,
    },
    CheckedScalar {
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
            VerifiedObjectRoute::ClosedEntry if words.is_empty() => {
                let artifact = freestanding_object::Candidate::build(proof, entry)?;
                let observed = artifact.observe(proof, entry)?;
                Self::ClosedEntry {
                    artifact,
                    entry: entry.to_owned(),
                    observed,
                }
            }
            VerifiedObjectRoute::DirectEntry if words.is_empty() => {
                let artifact = freestanding_object::DirectCandidate::build(proof, entry)?;
                let observed = artifact.observe(proof, entry)?;
                Self::DirectEntry {
                    artifact,
                    entry: entry.to_owned(),
                    observed,
                }
            }
            VerifiedObjectRoute::CheckedScalar => {
                let artifact = scalar_wide_object::Candidate::build(proof, entry)?;
                let observed = artifact.observe(proof, entry, words)?;
                Self::CheckedScalar {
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
            Self::ClosedEntry { artifact, .. } => artifact.bytes(),
            Self::DirectEntry { artifact, .. } => artifact.bytes(),
            Self::CheckedScalar { artifact, .. } => artifact.bytes(),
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
                Self::ClosedEntry {
                    artifact,
                    entry: original,
                    ..
                },
                VerifiedObjectRoute::ClosedEntry,
            ) if original == entry && words.is_empty() => artifact.check_binding(proof, entry),
            (
                Self::DirectEntry {
                    artifact,
                    entry: original,
                    ..
                },
                VerifiedObjectRoute::DirectEntry,
            ) if original == entry && words.is_empty() => artifact.check_binding(proof, entry),
            (
                Self::CheckedScalar {
                    artifact,
                    entry: original,
                    words: retained,
                    ..
                },
                VerifiedObjectRoute::CheckedScalar,
            ) if original == entry && retained == words => artifact.check_binding(proof, entry),
            _ => Err("private O0 object route, selected entry or modeled words differ".into()),
        }
    }

    fn closed_observation(&self) -> Option<&ElfObservation> {
        match self {
            Self::ClosedEntry { observed, .. } => Some(observed),
            Self::DirectEntry { observed, .. } => Some(&observed.elf),
            Self::CheckedScalar { .. } => None,
        }
    }
    fn checked_observation(&self) -> Option<&ScalarObservation> {
        if let Self::CheckedScalar { observed, .. } = self {
            Some(observed)
        } else {
            None
        }
    }
    fn direct_observation(&self) -> Option<&O0MachineObservation> {
        if let Self::DirectEntry { observed, .. } = self {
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
        let model = ModelledObject::compile(&closed, ClosedEntry, "selected", &[]).unwrap();
        assert_eq!(model.closed_observation().unwrap().exit_arg, 298);
        assert!(model.checked_observation().is_none());
        assert!(
            model
                .check_binding(&closed, DirectEntry, "selected", &[])
                .is_err()
        );
        assert!(
            model
                .check_binding(&closed, ClosedEntry, "missing", &[])
                .is_err()
        );
        assert!(ModelledObject::compile(&closed, ClosedEntry, "selected", &[1]).is_err());
        // ET_REL, not ET_EXEC; the modeled ELF test caller is not this artifact.
        assert_eq!(&model.bytes()[16..18], &1u16.to_le_bytes());
        let selected = proof(
            "#[verified] #[total] fn identity(x:u64)->u64 ensures{result==x}{return x;} #[verified] #[total] fn selected()->u64 ensures{result==298}{return identity(298);}",
        );
        let model = ModelledObject::compile(&selected, DirectEntry, "selected", &[]).unwrap();
        assert_eq!(model.closed_observation().unwrap().exit_arg, 298);
        assert_eq!(model.direct_observation().unwrap().max_depth, 2);
        assert!(
            model
                .check_binding(&selected, DirectEntry, "selected", &[])
                .is_ok()
        );
        assert!(ModelledObject::compile(&selected, ClosedEntry, "selected", &[]).is_err());
        let checked =
            proof("#[verified] #[total] fn selected(x:i8)->i8 ensures{result==x}{return x;}");
        let valid =
            ModelledObject::compile(&checked, CheckedScalar, "selected", &[u64::MAX]).unwrap();
        let invalid = ModelledObject::compile(&checked, CheckedScalar, "selected", &[255]).unwrap();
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
                .check_binding(&checked, CheckedScalar, "selected", &[255])
                .is_err()
        );
        assert!(ModelledObject::compile(&checked, CheckedScalar, "selected", &[]).is_err());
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

    #[test]
    fn dynamic_copy_and_wide_direct_keep_distinct_private_validated_modes() {
        use VerifiedExecutableRoute::*;
        let dynamic = proof(
            "#[verified] #[total] fn main()->u16 ensures{result==42}{let mut a:[u16;3]=[7,9,42];let i:u64=1;let j:u64=2;a[i]=a[j];return a[i];}",
        );
        let valid = ModelledExecutable::compile(&dynamic, DynamicCopy).unwrap();
        assert_eq!(valid.observation().exit_arg, 42);
        assert!(valid.check_binding(&dynamic, FixedCopy).is_err());
        assert!(ModelledExecutable::compile(&dynamic, FixedCopy).is_err());
        let wide = proof(
            "#[verified] #[total] fn identity(x:i8)->i8 ensures{result==x}{return x;} #[verified] #[total] fn main()->i8 ensures{result==-1}{return identity(-1);}",
        );
        let valid = ModelledExecutable::compile(&wide, WideDirect).unwrap();
        assert_eq!(valid.observation().exit_arg, u64::MAX);
        assert_eq!(valid.direct_observation().unwrap().max_depth, 2);
        assert!(valid.check_binding(&wide, ClosedScalarDirect).is_err());
        assert!(ModelledExecutable::compile(&wide, ClosedScalarDirect).is_err());
    }

    #[test]
    fn fixed_resource_route_retains_exact_proof_image_and_history_set_no_launch() {
        use VerifiedResourceRoute::*;
        use rable_logic::{
            prepare_bounded_resource_graph, prepare_closed_resource_plan, verify_resource_program,
        };
        use rable_mir::resource_program as rp;
        let source =
            include_str!("../../../../tests/spec/resource-record-builder/future-main.rb.txt");
        let program = rp::lower_source(&rable_syntax::parse(source).unwrap()).unwrap();
        let verified = verify_resource_program(&program).unwrap();
        let prepared = prepare_closed_resource_plan(verified.execution_plan().unwrap()).unwrap();
        let graph = prepare_bounded_resource_graph(&prepared).unwrap();
        let byte = ResourceProof::Byte(&graph);
        assert!(ModelledResource::compile(byte, FixedCanonicalMixed).is_err());
        let model = ModelledResource::compile(byte, FixedByteRecord).unwrap();
        assert_eq!(model.route(), FixedByteRecord);
        assert_eq!(&model.bytes()[..4], b"\x7fELF");
        assert!(model.check_binding(byte, FixedByteRecord).is_ok());
        assert!(model.check_binding(byte, FixedCanonicalMixed).is_err());
        assert!(model.mixed_histories().is_none());
        let ModelledResource::FixedByteRecord(evidence) = &model else {
            panic!("wrong fixed resource route")
        };
        assert_eq!(
            evidence.summary(),
            (8, [20, 21, 22, 42].into(), 274, 14, 12, 14)
        );
        let other_graph = prepare_bounded_resource_graph(&prepared).unwrap();
        assert!(
            model
                .check_binding(ResourceProof::Byte(&other_graph), FixedByteRecord)
                .is_err()
        );

        let canonical =
            rable_mir::canonical_program::lower_source(crate::canonical_mixed_native::MIXED_SOURCE)
                .unwrap();
        let pure = rable_logic::canonical_pure::verify_canonical_pure(&canonical).unwrap();
        let resource = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
        let mixed = ResourceProof::Mixed(&resource);
        assert!(ModelledResource::compile(mixed, FixedByteRecord).is_err());
        let model = ModelledResource::compile(mixed, FixedCanonicalMixed).unwrap();
        assert_eq!(model.route(), FixedCanonicalMixed);
        assert_eq!(&model.bytes()[..4], b"\x7fELF");
        assert!(model.check_binding(mixed, FixedCanonicalMixed).is_ok());
        assert!(model.check_binding(mixed, FixedByteRecord).is_err());
        let histories = model.mixed_histories().unwrap();
        assert_eq!(histories.len(), 3);
        let mut complete = std::collections::BTreeSet::new();
        let mut prefix = 0;
        for history in histories {
            match history {
                CanonicalMixedResourceRun::Complete(actual) => {
                    complete.insert(actual.resource.elf.exit_arg);
                }
                CanonicalMixedResourceRun::MissingResponse(_) => prefix += 1,
            }
        }
        assert_eq!((complete, prefix), ([0, 73].into(), 1));
        let other = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
        assert!(
            model
                .check_binding(ResourceProof::Mixed(&other), FixedCanonicalMixed)
                .is_err()
        );
    }

    #[test]
    fn fixed_typed_vector_route_retains_all_four_original_history_sets_no_launch() {
        use super::super::{
            typed_resource_abi::TypedProfile, typed_vector_validate::fixed_vector_fixtures,
        };
        use VerifiedResourceRoute::*;
        use rable_logic::{
            prepare_composed_byte_graph, prepare_composed_typed_machine_layout,
            verify_sequence_module,
        };
        use rable_mir::owned_sequence as ir;
        let mut totals = (0, 0);
        for (original, growth, value) in fixed_vector_fixtures() {
            let source = ir::lower_module(&rable_syntax::parse(&original).unwrap()).unwrap();
            let verified = verify_sequence_module(&source).unwrap();
            let graph = prepare_composed_byte_graph(&verified).unwrap();
            let plan = prepare_composed_typed_machine_layout(&graph).unwrap();
            let abi = TypedResourceAbi::new(TypedProfile::Vector(&plan)).unwrap();
            let proof = ResourceProof::TypedVector(&abi);
            assert!(ModelledResource::compile(proof, FixedByteRecord).is_err());
            assert!(ModelledResource::compile(proof, FixedCanonicalMixed).is_err());
            let artifact = ModelledResource::compile(proof, FixedTypedVector).unwrap();
            assert_eq!(artifact.route(), FixedTypedVector);
            assert_eq!(&artifact.bytes()[..4], b"\x7fELF");
            assert!(artifact.check_binding(proof, FixedTypedVector).is_ok());
            assert!(artifact.check_binding(proof, FixedCanonicalMixed).is_err());
            assert!(artifact.mixed_histories().is_none());
            let other = TypedResourceAbi::new(TypedProfile::Vector(&plan)).unwrap();
            assert!(
                artifact
                    .check_binding(ResourceProof::TypedVector(&other), FixedTypedVector)
                    .is_err()
            );
            let ModelledResource::FixedTypedVector(evidence) = artifact else {
                panic!("wrong typed route")
            };
            let counts = evidence.history_counts();
            assert_eq!(counts, (1 << growth, (1 << growth) - 1));
            assert_eq!(evidence.checked_statuses(), [17, value].into());
            totals.0 += counts.0;
            totals.1 += counts.1;
        }
        assert_eq!(totals, (20, 16));
    }
}
