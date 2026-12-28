//! Experimental proof-bound unlinked typed ownership object. This explicit
//! feature does not link, allocate runtime memory, write outputs or execute
//! generated code. A full linked history gate is a distinct future route.
use super::{
    experimental::OwnO0Error,
    typed_resource_abi::{TypedProfile, TypedResourceAbi},
    typed_vector_reloc::{TypedVectorObject, View},
};
use rable_logic::PreparedComposedTypedMachineLayout;
use rable_semantics::ComposedTypedFixturePlan;

/// Explicit effect-object producer. A distinct sealed proof type cannot
/// enter the ordinary closed-scalar route, or a future different effect.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OwnO0EffectObjectRoute {
    /// Bounded composed typed Vector original graph, unresolved runtime
    /// calls. No linked allocation-history acceptance is implied.
    TypedVector,
}

/// Original source proof and exact own ET_REL bytes plus independently
/// checked source/relocation/marker catalogue. The import addresses are
/// unresolved and linked runtime semantics have not been compared by
/// this API. No output file, external tool, or generated process is used.
#[derive(Debug)]
pub struct OwnO0EffectObject<'proof> {
    proof: &'proof PreparedComposedTypedMachineLayout<'proof>,
    route: OwnO0EffectObjectRoute,
    view: View,
    object: Vec<u8>,
}
impl<'p> OwnO0EffectObject<'p> {
    pub fn route(&self) -> OwnO0EffectObjectRoute {
        self.route
    }

    pub fn bytes(&self) -> &[u8] {
        &self.object
    }

    /// This is the exact original checked descriptor to be used in a
    /// separate linked-image history comparison; it is not actual machine
    /// execution evidence or an external linker admission token.
    pub fn machine_descriptor(&self) -> &ComposedTypedFixturePlan {
        &self.view.descriptor
    }

    pub fn check_binding(
        &self,
        proof: &PreparedComposedTypedMachineLayout<'_>,
        route: OwnO0EffectObjectRoute,
    ) -> Result<(), OwnO0Error> {
        if !std::ptr::eq(self.proof, proof) || self.route != route {
            return Err(OwnO0Error::BindingRejected(
                "original typed object proof or route differs".into(),
            ));
        }
        let (view, object) = produce(self.proof, route).map_err(OwnO0Error::BindingRejected)?;
        if view != self.view || object != self.object {
            return Err(OwnO0Error::BindingRejected(
                "reconstructed typed object or source catalogue differs".into(),
            ));
        }
        Ok(())
    }
}

fn produce(
    proof: &PreparedComposedTypedMachineLayout<'_>,
    route: OwnO0EffectObjectRoute,
) -> Result<(View, Vec<u8>), String> {
    match route {
        OwnO0EffectObjectRoute::TypedVector => {
            let abi = TypedResourceAbi::new(TypedProfile::Vector(proof))?;
            let candidate = TypedVectorObject::build(&abi)?;
            // Existing independent check_descriptor and structural object
            // validation both occur in build/check. No old producer.
            candidate.check(&abi)?;
            Ok(candidate.into_unlinked())
        }
    }
}

/// Compile the explicitly selected sealed original typed proof into the
/// existing independently checked own caller ET_REL. No fixture equality,
/// no fallback, caller-provided bytes or linked-image/runtime admission.
pub fn compile_experimental_own_effect_object<'p>(
    proof: &'p PreparedComposedTypedMachineLayout<'p>,
    route: OwnO0EffectObjectRoute,
) -> Result<OwnO0EffectObject<'p>, OwnO0Error> {
    let (view, object) = produce(proof, route).map_err(OwnO0Error::RouteRejected)?;
    let result = OwnO0EffectObject {
        proof,
        route,
        view,
        object,
    };
    result.check_binding(proof, route)?;
    Ok(result)
}
