//! Explicit original-proven associative unlinked ET_REL. No runtime object
//! generation or selection override, linked history, execution or fallback.
use super::{
    asm::heap_associative::ObserverPlan,
    experimental::OwnO0Error,
    heap_associative_lower::{References as NarrowReferences, SourceProof},
    heap_associative_reloc::HeapAssociativeObject,
    wide_map_abi::{Proof, References as MapReferences},
    wide_map_reloc::WideMapObject,
};
use rable_logic::heap_map_proof::{VerifiedHeapMap, VerifiedHeapSet, VerifiedTypedHeapMap};
use rable_mir::heap_map_graph::HeapMapTier;
use rable_semantics::{HeapMapPlan, HeapSetPlan};

/// The exact original graph domain, not a capacity override or a Map/Set
/// conversion. Legacy Map uses the original sealed tier and typed Map and Set
/// retain their original narrower admitted profile.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OwnO0HeapObjectRoute {
    LegacyMap,
    TypedMap,
    TypedSet,
}

/// Sealed original graph proof tokens. No raw bytes or caller-provided graph.
#[derive(Clone, Copy, Debug)]
pub enum OwnO0HeapProof<'proof> {
    LegacyMap(&'proof VerifiedHeapMap),
    TypedMap(&'proof VerifiedTypedHeapMap),
    TypedSet(&'proof VerifiedHeapSet),
}
impl OwnO0HeapProof<'_> {
    fn route(self) -> OwnO0HeapObjectRoute {
        match self {
            Self::LegacyMap(_) => OwnO0HeapObjectRoute::LegacyMap,
            Self::TypedMap(_) => OwnO0HeapObjectRoute::TypedMap,
            Self::TypedSet(_) => OwnO0HeapObjectRoute::TypedSet,
        }
    }
}

/// Read-only original caller descriptor; not a linked machine observation.
#[derive(Debug)]
pub enum OwnO0HeapDescriptor<'a> {
    Map(&'a HeapMapPlan),
    Set(&'a HeapSetPlan),
}
#[derive(Debug)]
enum Inner<'p> {
    Map(WideMapObject<'p>),
    Set(HeapAssociativeObject<'p>),
}

/// Exact original proof, immutable unlinked own machine object and checked
/// original typed source metadata. No runtime/history admission token.
#[derive(Debug)]
pub struct OwnO0HeapObject<'proof> {
    inner: Inner<'proof>,
    route: OwnO0HeapObjectRoute,
}
impl OwnO0HeapObject<'_> {
    pub fn route(&self) -> OwnO0HeapObjectRoute {
        self.route
    }
    pub fn bytes(&self) -> &[u8] {
        match &self.inner {
            Inner::Map(a) => a.object(),
            Inner::Set(a) => a.object(),
        }
    }
    pub fn machine_descriptor(&self) -> Result<OwnO0HeapDescriptor<'_>, OwnO0Error> {
        match &self.inner {
            Inner::Map(a) => Ok(OwnO0HeapDescriptor::Map(a.observer())),
            Inner::Set(a) => match a.observer() {
                ObserverPlan::Set(p) => Ok(OwnO0HeapDescriptor::Set(p)),
                ObserverPlan::Map(_) => Err(OwnO0Error::BindingRejected(
                    "distinct Set descriptor expected".into(),
                )),
            },
        }
    }
    pub fn tier(&self) -> HeapMapTier {
        match &self.inner {
            Inner::Map(a) => a.proof().tier(),
            Inner::Set(_) => HeapMapTier::Slots8,
        }
    }
    /// Number of exact retained original proof/reference histories. This is
    /// not a runtime observation and does not admit a linked image.
    pub fn reference_rows(&self) -> usize {
        match &self.inner {
            Inner::Map(a) => match a.emission().source().references() {
                MapReferences::Legacy(p) => p.len(),
                MapReferences::Typed(p) => p.len(),
            },
            Inner::Set(a) => match a.emission().source().references() {
                NarrowReferences::Map(p) => p.len(),
                NarrowReferences::Set(p) => p.len(),
            },
        }
    }
    pub fn check_binding(
        &self,
        proof: OwnO0HeapProof<'_>,
        route: OwnO0HeapObjectRoute,
    ) -> Result<(), OwnO0Error> {
        if self.route != route || proof.route() != route {
            return Err(OwnO0Error::BindingRejected(
                "original heap proof or route differs".into(),
            ));
        }
        let check = match (&self.inner, proof) {
            (Inner::Map(a), OwnO0HeapProof::LegacyMap(p)) => {
                a.check(Proof::Legacy(p)).and_then(|()| {
                    let MapReferences::Legacy(rows) = a.emission().source().references() else {
                        return Err("original legacy reference kind differs".into());
                    };
                    if a.runtime().marker != (p.graph().tier() != HeapMapTier::Slots8).then_some(p.graph().tier().max_slots()) || rows.len() != p.histories().len() || rows.iter().any(|r| {
                        !p.histories().iter().any(|h| h.responses == r.responses && h.steps.len() == r.evaluation.steps.len())
                    }) {
                        return Err("retained original legacy reference rows differ".into());
                    }
                    Ok(())
                })
            }
            (Inner::Map(a), OwnO0HeapProof::TypedMap(p)) => {
                a.check(Proof::Typed(p)).and_then(|()| {
                    if a.runtime().marker.is_some() || !matches!(a.emission().source().references(), MapReferences::Typed(rows) if *rows == p.references()) {
                        return Err("retained original typed reference rows differ".into());
                    }
                    Ok(())
                })
            }
            (Inner::Set(a), OwnO0HeapProof::TypedSet(p)) => {
                a.check(SourceProof::Set(p)).and_then(|()| {
                    if !matches!(a.proof(), SourceProof::Set(original) if std::ptr::eq(original,p))
                        || !matches!(a.observer(), ObserverPlan::Set(_))
                        || !matches!(a.emission().source().references(), NarrowReferences::Set(rows) if *rows == p.references()) {
                        return Err("retained original distinct Set proof/reference differs".into());
                    }
                    Ok(())
                })
            }
            _ => Err("heap object kind differs from original sealed graph".into()),
        };
        check.map_err(OwnO0Error::BindingRejected)
    }
}

/// Emit an explicitly selected original sealed heap graph into checked own
/// caller ET_REL. Does not choose a fallback or different capacity tier,
/// generate runtime objects, link, write outputs or execute generated code.
pub fn compile_experimental_own_heap_object<'p>(
    proof: OwnO0HeapProof<'p>,
    route: OwnO0HeapObjectRoute,
) -> Result<OwnO0HeapObject<'p>, OwnO0Error> {
    if proof.route() != route {
        return Err(OwnO0Error::RouteRejected(
            "explicit heap route requires its original sealed proof".into(),
        ));
    }
    let inner = match proof {
        OwnO0HeapProof::LegacyMap(p) => WideMapObject::build(Proof::Legacy(p)).map(Inner::Map),
        OwnO0HeapProof::TypedMap(p) => WideMapObject::build(Proof::Typed(p)).map(Inner::Map),
        OwnO0HeapProof::TypedSet(p) => {
            HeapAssociativeObject::build(SourceProof::Set(p)).map(Inner::Set)
        }
    }
    .map_err(OwnO0Error::RouteRejected)?;
    let result = OwnO0HeapObject { inner, route };
    result.check_binding(proof, route)?;
    Ok(result)
}
