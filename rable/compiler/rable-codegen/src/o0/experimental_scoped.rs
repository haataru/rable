//! Explicit own unlinked scoped ownership object. The original single and
//! pair loan proof types are distinct sealed inputs. The exact source and
//! relocation/marker catalogue is retained and independently rebound by the
//! existing emitter/serializer. No linked runtime or executable admission.
use super::{
    experimental::OwnO0Error,
    typed_resource_abi::{TypedProfile, TypedResourceAbi},
    typed_text_loan_emit::Kind,
    typed_text_loan_reloc::{Candidate, View},
};
use rable_logic::{PreparedScopedLoanMachineLayout, PreparedScopedPairMachineLayout};
use rable_semantics::TypedGraphShape;

/// The two independently verified original loan forms. No conversion to a
/// Vector owner or a Text profile is made.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OwnO0ScopedObjectRoute {
    ScopedLoan,
    ScopedPair,
}

/// Either exact original sealed layout. A caller cannot construct a layout
/// from bytes; the library still checks its kind against the explicit route.
#[derive(Clone, Copy, Debug)]
pub enum OwnO0ScopedProof<'proof> {
    Single(&'proof PreparedScopedLoanMachineLayout<'proof>),
    Pair(&'proof PreparedScopedPairMachineLayout<'proof>),
}
impl<'p> OwnO0ScopedProof<'p> {
    fn same(self, other: OwnO0ScopedProof<'_>) -> bool {
        match (self, other) {
            (Self::Single(a), OwnO0ScopedProof::Single(b)) => std::ptr::eq(a, b),
            (Self::Pair(a), OwnO0ScopedProof::Pair(b)) => std::ptr::eq(a, b),
            _ => false,
        }
    }

    fn profile(self, route: OwnO0ScopedObjectRoute) -> Result<(TypedProfile<'p>, Kind), String> {
        match (route, self) {
            (OwnO0ScopedObjectRoute::ScopedLoan, Self::Single(p)) => {
                Ok((TypedProfile::Loan(p), Kind::SingleLoan))
            }
            (OwnO0ScopedObjectRoute::ScopedPair, Self::Pair(p)) => {
                Ok((TypedProfile::Pair(p), Kind::PairLoan))
            }
            _ => Err("explicit scoped route requires its exact original proof kind".into()),
        }
    }
}

/// Original sealed source proof/route and immutable own ET_REL bytes. The
/// retained source/actual byte catalogue contains exact loan holder/lender
/// identities, modes and ordered hidden tokens, but no linked history result.
#[derive(Debug)]
pub struct OwnO0ScopedObject<'proof> {
    proof: OwnO0ScopedProof<'proof>,
    route: OwnO0ScopedObjectRoute,
    view: View,
    object: Vec<u8>,
}
impl OwnO0ScopedObject<'_> {
    pub fn route(&self) -> OwnO0ScopedObjectRoute {
        self.route
    }

    pub fn bytes(&self) -> &[u8] {
        &self.object
    }

    pub fn entry(&self) -> usize {
        self.view.entry
    }

    pub fn frame_count(&self) -> usize {
        self.view.frames.len()
    }

    /// Original nominal source shape catalogue, not linked machine evidence.
    pub fn shapes(&self) -> &[TypedGraphShape] {
        &self.view.shapes
    }

    pub fn check_binding(
        &self,
        proof: OwnO0ScopedProof<'_>,
        route: OwnO0ScopedObjectRoute,
    ) -> Result<(), OwnO0Error> {
        if !self.proof.same(proof) || self.route != route {
            return Err(OwnO0Error::BindingRejected(
                "original scoped proof or route differs".into(),
            ));
        }
        let (view, object) = produce(self.proof, route).map_err(OwnO0Error::BindingRejected)?;
        if view != self.view || object != self.object {
            return Err(OwnO0Error::BindingRejected(
                "reconstructed scoped object or exact source catalogue differs".into(),
            ));
        }
        Ok(())
    }
}

fn produce(
    proof: OwnO0ScopedProof<'_>,
    route: OwnO0ScopedObjectRoute,
) -> Result<(View, Vec<u8>), String> {
    let (profile, expected_kind) = proof.profile(route)?;
    let abi = TypedResourceAbi::new(profile)?;
    let candidate = Candidate::build(&abi)?;
    if candidate.kind() != expected_kind {
        return Err("own scoped emission kind differs from original proof".into());
    }
    candidate.check(&abi)?;
    Ok(candidate.into_unlinked())
}

/// Emit an explicitly selected original scoped-loan proof as checked own
/// caller ET_REL. No proof conversion, fallback, fixture whitelist, linking,
/// file writes, external tools or execution.
pub fn compile_experimental_own_scoped_object<'p>(
    proof: OwnO0ScopedProof<'p>,
    route: OwnO0ScopedObjectRoute,
) -> Result<OwnO0ScopedObject<'p>, OwnO0Error> {
    let (view, object) = produce(proof, route).map_err(OwnO0Error::RouteRejected)?;
    let result = OwnO0ScopedObject {
        proof,
        route,
        view,
        object,
    };
    result.check_binding(proof, route)?;
    Ok(result)
}
