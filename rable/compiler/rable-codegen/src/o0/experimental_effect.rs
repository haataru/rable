//! Experimental proof-bound unlinked typed ownership object. This explicit
//! feature does not link, allocate runtime memory, write outputs or execute
//! generated code. A full linked history gate is a distinct future route.
use super::{
    experimental::OwnO0Error,
    typed_mutation_reloc::{MutationView, TypedMutationObject},
    typed_resource_abi::{TypedProfile, TypedResourceAbi},
    typed_vector_reloc::{TypedVectorObject, View},
};
use rable_logic::{PreparedComposedMutationMachineLayout, PreparedComposedTypedMachineLayout};
use rable_semantics::{ComposedMutationFixturePlan, ComposedTypedFixturePlan};

/// Explicit effect-object producer. A distinct sealed proof type cannot
/// enter the ordinary closed-scalar route, or a future different effect.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OwnO0EffectObjectRoute {
    /// Bounded composed typed Vector original graph, unresolved runtime
    /// calls. No linked allocation-history acceptance is implied.
    TypedVector,
    /// Bounded composed typed Pop/Replace original graph, unresolved runtime
    /// calls. Requires the distinct original mutation proof type.
    TypedMutation,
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
        OwnO0EffectObjectRoute::TypedMutation => {
            Err("typed mutation requires its original mutation proof".into())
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

/// Separate original mutation proof and exact own ET_REL bytes, with the
/// independent mutation descriptor including terminal Pop/Replace sites.
/// No linked effect history, runtime allocation or executable is admitted.
#[derive(Debug)]
pub struct OwnO0MutationObject<'proof> {
    proof: &'proof PreparedComposedMutationMachineLayout<'proof>,
    view: MutationView,
    object: Vec<u8>,
}
impl OwnO0MutationObject<'_> {
    pub fn route(&self) -> OwnO0EffectObjectRoute {
        OwnO0EffectObjectRoute::TypedMutation
    }

    pub fn bytes(&self) -> &[u8] {
        &self.object
    }

    /// Original checked source catalogue and mutation exit sites. This is
    /// not linked machine execution evidence.
    pub fn machine_descriptor(&self) -> &ComposedMutationFixturePlan {
        &self.view.descriptor
    }

    pub fn check_binding(
        &self,
        proof: &PreparedComposedMutationMachineLayout<'_>,
        route: OwnO0EffectObjectRoute,
    ) -> Result<(), OwnO0Error> {
        if !std::ptr::eq(self.proof, proof) || self.route() != route {
            return Err(OwnO0Error::BindingRejected(
                "original mutation object proof or route differs".into(),
            ));
        }
        let (view, object) =
            produce_mutation(self.proof, route).map_err(OwnO0Error::BindingRejected)?;
        if view != self.view || object != self.object {
            return Err(OwnO0Error::BindingRejected(
                "reconstructed mutation object or source catalogue differs".into(),
            ));
        }
        Ok(())
    }
}
fn produce_mutation(
    proof: &PreparedComposedMutationMachineLayout<'_>,
    route: OwnO0EffectObjectRoute,
) -> Result<(MutationView, Vec<u8>), String> {
    if route != OwnO0EffectObjectRoute::TypedMutation {
        return Err("mutation proof requires the explicit typed mutation route".into());
    }
    let abi = TypedResourceAbi::new(TypedProfile::Mutation(proof))?;
    let candidate = TypedMutationObject::build(&abi)?;
    candidate.check(&abi)?;
    Ok(candidate.into_unlinked())
}

/// Compile the distinct sealed typed mutation proof into an own unlinked
/// caller ET_REL. No proof conversion, fallback, fixture whitelist, linking,
/// file writes, external tools or execution.
pub fn compile_experimental_own_mutation_object<'p>(
    proof: &'p PreparedComposedMutationMachineLayout<'p>,
    route: OwnO0EffectObjectRoute,
) -> Result<OwnO0MutationObject<'p>, OwnO0Error> {
    let (view, object) = produce_mutation(proof, route).map_err(OwnO0Error::RouteRejected)?;
    let result = OwnO0MutationObject {
        proof,
        view,
        object,
    };
    result.check_binding(proof, route)?;
    Ok(result)
}
