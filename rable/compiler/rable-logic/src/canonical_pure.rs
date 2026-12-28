//! Ordinary proof and metered typed interpretation for an exact mixed source.
//! A token proves only the ordinary MIR, never the resources or whole program.
use crate::{Finding, VerifiedProgram, verify};
use rable_mir::{
    Diagnostic, Ty,
    canonical_program::{BodyKind, CallKind, CallSite, CanonicalProgram},
    resource_program::{CallArg, CallDest, ResourceOp},
};
use rable_semantics::{MeteredOutcome, Value as OrdinaryValue, byte_vec::Value, execute_metered};

pub const MAX_PURE_FUEL: u64 = 1_000_000;

#[derive(Debug)]
pub enum CanonicalPureError {
    Reconstruction(Vec<Diagnostic>),
    OrdinaryProof(Vec<Finding>),
    Signature,
    UnknownSite,
    Fuel,
    Trap(String),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PureCallObservation {
    pub site: CallSite,
    pub arguments: Vec<Value>,
    pub result: Value,
    pub used_fuel: u64,
}

/// Construction requires whole ordinary closure admission and exact source
/// reconstruction. The immutable canonical graph reference cannot be replaced
/// with a caller-provided graph or scalar callback.
#[derive(Debug)]
pub struct VerifiedCanonicalPure<'a> {
    graph: &'a CanonicalProgram,
    proof: VerifiedProgram,
}
pub fn verify_canonical_pure(
    graph: &CanonicalProgram,
) -> Result<VerifiedCanonicalPure<'_>, CanonicalPureError> {
    graph
        .check_reconstruction()
        .map_err(CanonicalPureError::Reconstruction)?;
    let report = verify(graph.pure_program());
    let proof = report
        .verified
        .ok_or(CanonicalPureError::OrdinaryProof(report.findings))?;
    if proof.program() != graph.pure_program() {
        return Err(CanonicalPureError::Signature);
    }
    Ok(VerifiedCanonicalPure { graph, proof })
}
fn arg(ty: &Ty, v: Value) -> Result<OrdinaryValue, CanonicalPureError> {
    match (ty, v) {
        (Ty::U8, Value::U8(n)) => Ok(OrdinaryValue::U8(n)),
        (Ty::U64, Value::U64(n)) => Ok(OrdinaryValue::U64(n)),
        (Ty::Bool, Value::Bool(b)) => Ok(OrdinaryValue::Bool(b)),
        _ => Err(CanonicalPureError::Signature),
    }
}
fn result(ty: &Ty, v: OrdinaryValue) -> Result<Value, CanonicalPureError> {
    match (ty, v) {
        (Ty::U8, OrdinaryValue::U8(n)) => Ok(Value::U8(n)),
        (Ty::U64, OrdinaryValue::U64(n)) => Ok(Value::U64(n)),
        (Ty::Bool, OrdinaryValue::Bool(b)) => Ok(Value::Bool(b)),
        _ => Err(CanonicalPureError::Signature),
    }
}
impl<'a> VerifiedCanonicalPure<'a> {
    pub fn graph(&self) -> &'a CanonicalProgram {
        self.graph
    }
    pub fn ordinary_proof(&self) -> &VerifiedProgram {
        &self.proof
    }
    /// A finite interpreter can use global callee identities only if that
    /// declaration is the target of an actual stored resource-to-pure edge.
    /// Argument values must be obtained by the caller's independent resource
    /// execution; this token alone does not establish their provenance.
    /// Exact consumed fuel (including nested pure calls and contract checks)
    /// must be charged to the outer execution budget. No fabricated constant
    /// result or successful result upon exhaustion.
    pub fn evaluate(
        &self,
        callee: usize,
        args: &[Value],
        fuel: u64,
    ) -> Result<(Value, u64), CanonicalPureError> {
        if !self
            .graph
            .calls()
            .iter()
            .any(|c| c.kind == CallKind::ResourceToPure && c.callee == callee)
        {
            return Err(CanonicalPureError::UnknownSite);
        }
        if fuel == 0 || fuel > MAX_PURE_FUEL {
            return Err(CanonicalPureError::Fuel);
        }
        let identity = self
            .graph
            .functions()
            .get(callee)
            .ok_or(CanonicalPureError::Signature)?;
        let BodyKind::Pure { mir_index } = identity.body() else {
            return Err(CanonicalPureError::Signature);
        };
        let f = self
            .proof
            .program()
            .functions
            .get(mir_index)
            .ok_or(CanonicalPureError::Signature)?;
        if f.name != identity.name() || !f.total || !f.verified || f.params.len() != args.len() {
            return Err(CanonicalPureError::Signature);
        }
        let typed = f
            .params
            .iter()
            .zip(args)
            .map(|(&id, &v)| {
                let local = f
                    .locals
                    .get(id)
                    .filter(|l| !l.mutable)
                    .ok_or(CanonicalPureError::Signature)?;
                arg(&local.ty, v)
            })
            .collect::<Result<Vec<_>, _>>()?;
        match execute_metered(self.proof.program(), &f.name, &typed, fuel) {
            MeteredOutcome::Returned { value, used_fuel } if used_fuel > 0 && used_fuel <= fuel => {
                Ok((result(&f.ret, value)?, used_fuel))
            }
            MeteredOutcome::Returned { .. } | MeteredOutcome::StepLimit => {
                Err(CanonicalPureError::Fuel)
            }
            MeteredOutcome::Trapped(reason) => Err(CanonicalPureError::Trap(reason)),
        }
    }
    /// A site-specific observation also binds the exact caller/body operation
    /// and the canonical callee ID. Constructible CallSite values confer no
    /// authority unless the complete location matches the sealed catalog.
    pub fn evaluate_call(
        &self,
        site: CallSite,
        args: &[Value],
        fuel: u64,
    ) -> Result<PureCallObservation, CanonicalPureError> {
        if site.kind != CallKind::ResourceToPure || !self.graph.calls().contains(&site) {
            return Err(CanonicalPureError::UnknownSite);
        }
        let op = self
            .graph
            .resource_function(site.caller)
            .and_then(|f| f.blocks.get(site.block))
            .and_then(|b| b.ops.get(site.operation))
            .ok_or(CanonicalPureError::UnknownSite)?;
        let ResourceOp::Call {
            callee,
            args: operands,
            dest: CallDest::Scalar(_),
        } = op
        else {
            return Err(CanonicalPureError::Signature);
        };
        if *callee != site.callee
            || operands.len() != args.len()
            || operands.iter().any(|a| !matches!(a, CallArg::Scalar(_)))
        {
            return Err(CanonicalPureError::Signature);
        }
        let (result, used_fuel) = self.evaluate(site.callee, args, fuel)?;
        Ok(PureCallObservation {
            site,
            arguments: args.to_vec(),
            result,
            used_fuel,
        })
    }
}
