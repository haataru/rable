//! Role plan for canonical mixed resource / ordinary-source CFGs.
//! The plan carries only exact reconstructed source identities, operand
//! roles, and edges. It neither discharges mixed contracts nor authorizes
//! executable emission; no pure function is fabricated as a resource frame.
use super::*;
use crate::{
    Ty,
    canonical_program::{BodyKind, CallKind, CallSite, CanonicalProgram},
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PureCallPlan {
    pub site: CallSite,
    pub args: Vec<ScalarOperand>,
    pub dest: ScalarSlot,
    pub params: Vec<rp::ScalarType>,
    pub result: rp::ScalarType,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CanonicalInstruction {
    Resource(Instruction),
    PureCall(PureCallPlan),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalPlanBlock {
    pub instructions: Vec<CanonicalInstruction>,
    pub exit: Exit,
}

/// Resource frames retain their source-global function identities. The slot
/// and exit roles are the same checked roles as the legacy resource plan;
/// a distinct instruction kind marks the ordinary two-domain boundary.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalFramePlan {
    pub function: usize,
    pub slots: Vec<FrameSlot>,
    pub params: Vec<Parameter>,
    pub result: rp::ResultMode,
    pub return_identity: Option<ReturnIdentity>,
    pub entry: BlockId,
    pub blocks: Vec<CanonicalPlanBlock>,
}

#[derive(Debug)]
pub struct CanonicalExecutionPlan<'source> {
    source: &'source CanonicalProgram,
    // Source-global indices. None means ordinary pure code, never a
    // placeholder frame a resource backend could accidentally enter.
    frames: Vec<Option<CanonicalFramePlan>>,
}
impl<'source> CanonicalExecutionPlan<'source> {
    pub fn source(&self) -> &'source CanonicalProgram {
        self.source
    }
    pub fn entry(&self) -> usize {
        self.source.entry_id()
    }
    pub fn frame(&self, function: usize) -> Option<&CanonicalFramePlan> {
        self.frames.get(function)?.as_ref()
    }
    pub fn frames(&self) -> impl Iterator<Item = &CanonicalFramePlan> {
        self.frames.iter().filter_map(Option::as_ref)
    }
}

#[derive(Debug)]
pub enum CanonicalLowerError {
    Source(Vec<crate::Diagnostic>),
    Resource(rp::Diagnostic),
}

fn scalar_type(ty: &Ty) -> R<rp::ScalarType> {
    Ok(match ty {
        Ty::U8 => rp::ScalarType::U8,
        Ty::U64 => rp::ScalarType::U64,
        Ty::Bool => rp::ScalarType::Bool,
        _ => return Err(rp::Issue::WrongType),
    })
}

fn local_type(roles: &Roles<'_>, id: usize) -> R<rp::ScalarType> {
    let rp::LocalKind::Scalar(ty) = roles.slot(id)?.kind else {
        return Err(rp::Issue::WrongType);
    };
    Ok(ty)
}

fn operand_type(roles: &Roles<'_>, operand: rp::Operand) -> R<rp::ScalarType> {
    Ok(match operand {
        rp::Operand::Local(id) => local_type(roles, id)?,
        rp::Operand::U8(_) => rp::ScalarType::U8,
        rp::Operand::U64(_) => rp::ScalarType::U64,
        rp::Operand::Bool(_) => rp::ScalarType::Bool,
    })
}

fn pure_call(
    source: &CanonicalProgram,
    roles: &Roles<'_>,
    site: CallSite,
    args: &[rp::CallArg],
    destination: rp::CallDest,
) -> R<PureCallPlan> {
    if site.kind != CallKind::ResourceToPure {
        return Err(rp::Issue::InvalidFunction);
    }
    let pure_index = source
        .pure_function_index(site.callee)
        .ok_or(rp::Issue::InvalidFunction)?;
    let pure = source
        .pure_program()
        .functions
        .get(pure_index)
        .ok_or(rp::Issue::InvalidFunction)?;
    let declaration = source
        .functions()
        .get(site.callee)
        .ok_or(rp::Issue::InvalidFunction)?;
    if declaration.id() != site.callee
        || declaration.name() != pure.name
        || declaration.body()
            != (BodyKind::Pure {
                mir_index: pure_index,
            })
        || !pure.total
        || !pure.verified
        || args.len() != pure.params.len()
    {
        return Err(rp::Issue::InvalidFunction);
    }
    let params = pure
        .params
        .iter()
        .map(|&id| {
            let local = pure.locals.get(id).ok_or(rp::Issue::InvalidLocal)?;
            if local.mutable {
                return Err(rp::Issue::InvalidParameter);
            }
            scalar_type(&local.ty)
        })
        .collect::<R<Vec<_>>>()?;
    let result = scalar_type(&pure.ret)?;
    let rp::CallDest::Scalar(dest_id) = destination else {
        return Err(rp::Issue::WrongType);
    };
    if local_type(roles, dest_id)? != result {
        return Err(rp::Issue::WrongType);
    }
    let mut operands = Vec::with_capacity(args.len());
    for (&arg, &param) in args.iter().zip(&params) {
        let rp::CallArg::Scalar(operand) = arg else {
            // No Take, Share or Mut crosses this ordinary boundary.
            return Err(rp::Issue::InvalidBorrow);
        };
        if operand_type(roles, operand)? != param {
            return Err(rp::Issue::WrongType);
        }
        operands.push(roles.operand(operand)?);
    }
    Ok(PureCallPlan {
        site,
        args: operands,
        dest: roles.scalar(dest_id)?,
        params,
        result,
    })
}

/// Translate all stored resource operations (including dead blocks), exact
/// cleanup edges and source-global calls using the existing role lowering.
/// The ordinary call is a different instruction, not a resource call
/// targeting a fabricated frame. The first mixed proof/native consumers
/// must separately gate supported shapes, reachability, and actual execution.
pub fn lower_canonical(
    source: &CanonicalProgram,
) -> Result<CanonicalExecutionPlan<'_>, CanonicalLowerError> {
    source
        .check_reconstruction()
        .map_err(CanonicalLowerError::Source)?;
    let mut frames = Vec::with_capacity(source.functions().len());
    for (function, declaration) in source.functions().iter().enumerate() {
        let at = |block, op, issue| {
            CanonicalLowerError::Resource(rp::Diagnostic {
                function: Some(function),
                block,
                op,
                issue,
            })
        };
        if declaration.id() != function {
            return Err(at(None, None, rp::Issue::InvalidFunction));
        }
        let Some(f) = source.resource_function(function) else {
            if source.pure_function_index(function).is_none() {
                return Err(at(None, None, rp::Issue::InvalidFunction));
            }
            frames.push(None);
            continue;
        };
        if declaration.body() != BodyKind::Resource || declaration.name() != f.name {
            return Err(at(None, None, rp::Issue::InvalidFunction));
        }
        let roles = Roles(f);
        let slots = roles.slots();
        let params = roles.params().map_err(|why| at(None, None, why))?;
        let loans = loans(&params);
        let mut blocks = Vec::with_capacity(f.blocks.len());
        for (block, b) in f.blocks.iter().enumerate() {
            let mut instructions = Vec::with_capacity(b.ops.len());
            for (operation, op) in b.ops.iter().enumerate() {
                let plan = if let rp::ResourceOp::Call { callee, args, dest } = op {
                    let mut sites = source.calls().iter().filter(|site| {
                        site.caller == function
                            && site.block == block
                            && site.operation == operation
                    });
                    let site = sites.next().ok_or_else(|| {
                        at(Some(block), Some(operation), rp::Issue::InvalidFunction)
                    })?;
                    if sites.next().is_some() || site.callee != *callee {
                        return Err(at(Some(block), Some(operation), rp::Issue::InvalidFunction));
                    }
                    match site.kind {
                        CallKind::ResourceToPure => pure_call(source, &roles, *site, args, *dest)
                            .map(CanonicalInstruction::PureCall),
                        CallKind::ResourceToResource => roles
                            .instruction(op, |id| source.resource_function(id))
                            .map(CanonicalInstruction::Resource),
                        CallKind::PureToPure => Err(rp::Issue::InvalidFunction),
                    }
                } else {
                    roles
                        .instruction(op, |id| source.resource_function(id))
                        .map(CanonicalInstruction::Resource)
                }
                .map_err(|why| at(Some(block), Some(operation), why))?;
                instructions.push(plan);
            }
            let exit = roles
                .exit(b.exit, &loans)
                .map_err(|why| at(Some(block), None, why))?;
            blocks.push(CanonicalPlanBlock { instructions, exit });
        }
        frames.push(Some(CanonicalFramePlan {
            function,
            slots,
            params,
            result: f.result,
            return_identity: roles.identity().map_err(|why| at(None, None, why))?,
            entry: f.entry,
            blocks,
        }));
    }
    if frames.get(source.entry_id()).is_none_or(Option::is_none) {
        return Err(CanonicalLowerError::Resource(rp::Diagnostic {
            function: Some(source.entry_id()),
            block: None,
            op: None,
            issue: rp::Issue::InvalidEntry,
        }));
    }
    Ok(CanonicalExecutionPlan { source, frames })
}
