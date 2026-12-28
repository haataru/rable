//! Lower the checked compositional resource graph to distinct internal
//! frame roles. This is a structural plan, not an execution admission
//! token. Logical descriptor identities are minted by an eventual
//! execution consumer, never by these static local indices.
use crate::resource_program as rp;
use crate::{BinOp, BlockId, LocalId};

mod canonical;
pub use canonical::{
    CanonicalExecutionPlan, CanonicalFramePlan, CanonicalInstruction, CanonicalLowerError,
    CanonicalPlanBlock, PureCallPlan, lower_canonical,
};

macro_rules! slot {
    ($name:ident) => {
        #[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
        pub struct $name(LocalId);
        impl $name {
            pub fn index(self) -> LocalId {
                self.0
            }
        }
    };
}
slot!(ScalarSlot);
slot!(OwnerSlot);
slot!(SharedSlot);
slot!(ExclusiveSlot);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FrameSlot {
    Scalar {
        slot: ScalarSlot,
        ty: rp::ScalarType,
        mutable: bool,
    },
    Owner {
        slot: OwnerSlot,
        mutable: bool,
    },
    Shared(SharedSlot),
    Exclusive(ExclusiveSlot),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Parameter {
    Scalar {
        slot: ScalarSlot,
        ty: rp::ScalarType,
    },
    Take(OwnerSlot),
    Share(SharedSlot),
    Mut(ExclusiveSlot),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScalarOperand {
    Slot(ScalarSlot),
    U8(u8),
    U64(u64),
    Bool(bool),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReadAccess {
    Owned(OwnerSlot),
    Shared(SharedSlot),
    Exclusive(ExclusiveSlot),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WriteAccess {
    Owned(OwnerSlot),
    Exclusive(ExclusiveSlot),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LoanSlot {
    Shared(SharedSlot),
    Exclusive(ExclusiveSlot),
}

/// An ordered transfer from one actual caller role into the exact callee
/// formal role. A Share or Mut binds the same logical descriptor, never
/// a cloned owner. Take invalidates the old caller owning slot.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CallBinding {
    Copy {
        actual: ScalarOperand,
        formal: ScalarSlot,
    },
    Take {
        actual: OwnerSlot,
        formal: OwnerSlot,
    },
    Share {
        actual: OwnerSlot,
        formal: SharedSlot,
    },
    Mut {
        actual: OwnerSlot,
        formal: ExclusiveSlot,
    },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReturnIdentity {
    Fresh,
    TransferParam(OwnerSlot),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CallIdentity {
    Fresh,
    Transferred {
        formal: OwnerSlot,
        actual: OwnerSlot,
    },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CallResult {
    Unit,
    Scalar(ScalarSlot),
    Owner {
        dest: OwnerSlot,
        identity: CallIdentity,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Call {
    pub callee: usize,
    pub bindings: Vec<CallBinding>,
    pub result: CallResult,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Instruction {
    Copy {
        dest: ScalarSlot,
        value: ScalarOperand,
    },
    Binary {
        dest: ScalarSlot,
        op: BinOp,
        left: ScalarOperand,
        right: ScalarOperand,
    },
    Not {
        dest: ScalarSlot,
        value: ScalarOperand,
    },
    Create {
        dest: OwnerSlot,
    },
    Transfer {
        source: OwnerSlot,
        dest: OwnerSlot,
    },
    ReserveTo {
        owner: WriteAccess,
        capacity: ScalarOperand,
        success: ScalarSlot,
    },
    Push {
        owner: WriteAccess,
        byte: ScalarOperand,
        success: ScalarSlot,
    },
    Len {
        owner: ReadAccess,
        dest: ScalarSlot,
    },
    At {
        owner: ReadAccess,
        index: ScalarOperand,
        dest: ScalarSlot,
    },
    Retire {
        owner: OwnerSlot,
    },
    Call(Call),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReturnValue {
    Unit,
    Scalar(ScalarOperand),
    Owner {
        owner: OwnerSlot,
        identity: ReturnIdentity,
    },
}
/// Every normal exit requires all owning frame slots vacant, except the
/// one returned owner if present. Loan formals end once on call completion;
/// this is never an implicit drop or hidden transfer of their owners.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CloseFrame {
    pub result: ReturnValue,
    pub loans: Vec<LoanSlot>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Exit {
    Goto(BlockId),
    Branch {
        condition: ScalarOperand,
        then_block: BlockId,
        else_block: BlockId,
    },
    Close(CloseFrame),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlanBlock {
    pub instructions: Vec<Instruction>,
    pub exit: Exit,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FramePlan {
    pub slots: Vec<FrameSlot>,
    pub params: Vec<Parameter>,
    pub result: rp::ResultMode,
    pub return_identity: Option<ReturnIdentity>,
    pub entry: BlockId,
    pub blocks: Vec<PlanBlock>,
}
/// The exact source graph and bound claims are retained. The plan has no
/// mutation or deserialization constructor and carries no proof. A separate
/// admission boundary must bind it to a proof of this same graph.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExecutionPlan {
    source: rp::ResourceProgram,
    frames: Vec<FramePlan>,
    bounds: Vec<rp::ResourceBounds>,
}
impl ExecutionPlan {
    pub fn source(&self) -> &rp::ResourceProgram {
        &self.source
    }
    pub fn frames(&self) -> &[FramePlan] {
        &self.frames
    }
    pub fn bounds(&self) -> &[rp::ResourceBounds] {
        &self.bounds
    }
    pub fn entry(&self) -> usize {
        self.source.entry
    }
}

type R<T> = Result<T, rp::Issue>;

struct Roles<'a>(&'a rp::ResourceFunction);
impl Roles<'_> {
    fn slots(&self) -> Vec<FrameSlot> {
        self.0
            .locals
            .iter()
            .enumerate()
            .map(|(id, l)| match l.kind {
                rp::LocalKind::Scalar(ty) => FrameSlot::Scalar {
                    slot: ScalarSlot(id),
                    ty,
                    mutable: l.mutable,
                },
                rp::LocalKind::Owner => FrameSlot::Owner {
                    slot: OwnerSlot(id),
                    mutable: l.mutable,
                },
                rp::LocalKind::Shared => FrameSlot::Shared(SharedSlot(id)),
                rp::LocalKind::Exclusive => FrameSlot::Exclusive(ExclusiveSlot(id)),
            })
            .collect()
    }
    fn params(&self) -> R<Vec<Parameter>> {
        self.0
            .params
            .iter()
            .map(|&param| self.parameter(param))
            .collect()
    }
    fn slot(&self, id: LocalId) -> R<rp::ResourceLocal> {
        self.0
            .locals
            .get(id)
            .copied()
            .ok_or(rp::Issue::InvalidLocal)
    }
    fn scalar(&self, id: LocalId) -> R<ScalarSlot> {
        if matches!(self.slot(id)?.kind, rp::LocalKind::Scalar(_)) {
            Ok(ScalarSlot(id))
        } else {
            Err(rp::Issue::WrongType)
        }
    }
    fn owner(&self, id: LocalId) -> R<OwnerSlot> {
        if self.slot(id)?.kind == rp::LocalKind::Owner {
            Ok(OwnerSlot(id))
        } else {
            Err(rp::Issue::WrongType)
        }
    }
    fn share(&self, id: LocalId) -> R<SharedSlot> {
        if self.slot(id)?.kind == rp::LocalKind::Shared {
            Ok(SharedSlot(id))
        } else {
            Err(rp::Issue::WrongType)
        }
    }
    fn exclusive(&self, id: LocalId) -> R<ExclusiveSlot> {
        if self.slot(id)?.kind == rp::LocalKind::Exclusive {
            Ok(ExclusiveSlot(id))
        } else {
            Err(rp::Issue::WrongType)
        }
    }
    fn operand(&self, value: rp::Operand) -> R<ScalarOperand> {
        Ok(match value {
            rp::Operand::Local(id) => ScalarOperand::Slot(self.scalar(id)?),
            rp::Operand::U8(v) => ScalarOperand::U8(v),
            rp::Operand::U64(v) => ScalarOperand::U64(v),
            rp::Operand::Bool(v) => ScalarOperand::Bool(v),
        })
    }
    fn read(&self, id: LocalId) -> R<ReadAccess> {
        Ok(match self.slot(id)?.kind {
            rp::LocalKind::Owner => ReadAccess::Owned(self.owner(id)?),
            rp::LocalKind::Shared => ReadAccess::Shared(self.share(id)?),
            rp::LocalKind::Exclusive => ReadAccess::Exclusive(self.exclusive(id)?),
            rp::LocalKind::Scalar(_) => return Err(rp::Issue::InvalidBorrow),
        })
    }
    fn write(&self, id: LocalId) -> R<WriteAccess> {
        let local = self.slot(id)?;
        Ok(match local.kind {
            rp::LocalKind::Owner if local.mutable => WriteAccess::Owned(self.owner(id)?),
            rp::LocalKind::Exclusive => WriteAccess::Exclusive(self.exclusive(id)?),
            _ => return Err(rp::Issue::InvalidBorrow),
        })
    }
    fn parameter(&self, param: rp::ResourceParam) -> R<Parameter> {
        let id = param.local;
        Ok(match param.mode {
            rp::ParamMode::Scalar(ty) if self.slot(id)?.kind == rp::LocalKind::Scalar(ty) => {
                Parameter::Scalar {
                    slot: self.scalar(id)?,
                    ty,
                }
            }
            rp::ParamMode::Take => Parameter::Take(self.owner(id)?),
            rp::ParamMode::Share => Parameter::Share(self.share(id)?),
            rp::ParamMode::Mut => Parameter::Mut(self.exclusive(id)?),
            _ => return Err(rp::Issue::InvalidParameter),
        })
    }
    fn identity(&self) -> R<Option<ReturnIdentity>> {
        Ok(match self.0.return_origin {
            None => None,
            Some(rp::ReturnOrigin::Fresh) => Some(ReturnIdentity::Fresh),
            Some(rp::ReturnOrigin::TransferParam(id)) => {
                Some(ReturnIdentity::TransferParam(self.owner(id)?))
            }
        })
    }
    fn call(
        &self,
        f: &rp::ResourceFunction,
        callee: usize,
        args: &[rp::CallArg],
        dest: rp::CallDest,
    ) -> R<Call> {
        let callee_roles = Roles(f);
        if args.len() != f.params.len() {
            return Err(rp::Issue::InvalidParameter);
        }
        let bindings = args
            .iter()
            .zip(&f.params)
            .map(|(&actual, &param)| {
                Ok(match (actual, callee_roles.parameter(param)?) {
                    (rp::CallArg::Scalar(o), Parameter::Scalar { slot, .. }) => CallBinding::Copy {
                        actual: self.operand(o)?,
                        formal: slot,
                    },
                    (rp::CallArg::Take(id), Parameter::Take(formal)) => CallBinding::Take {
                        actual: self.owner(id)?,
                        formal,
                    },
                    (rp::CallArg::Share(id), Parameter::Share(formal)) => CallBinding::Share {
                        actual: self.owner(id)?,
                        formal,
                    },
                    (rp::CallArg::Mut(id), Parameter::Mut(formal)) => CallBinding::Mut {
                        actual: self.owner(id)?,
                        formal,
                    },
                    _ => return Err(rp::Issue::WrongType),
                })
            })
            .collect::<R<Vec<_>>>()?;
        let result = match (dest, f.result) {
            (rp::CallDest::Unit, rp::ResultMode::Unit) => CallResult::Unit,
            (rp::CallDest::Scalar(id), rp::ResultMode::Scalar(_)) => {
                CallResult::Scalar(self.scalar(id)?)
            }
            (rp::CallDest::Owner(id), rp::ResultMode::Owner) => {
                let identity = match callee_roles.identity()?.ok_or(rp::Issue::InvalidOrigin)? {
                    ReturnIdentity::Fresh => CallIdentity::Fresh,
                    ReturnIdentity::TransferParam(formal) => {
                        let actual = bindings
                            .iter()
                            .find_map(|b| match b {
                                CallBinding::Take {
                                    actual,
                                    formal: bound,
                                } if *bound == formal => Some(*actual),
                                _ => None,
                            })
                            .ok_or(rp::Issue::InvalidOrigin)?;
                        CallIdentity::Transferred { formal, actual }
                    }
                };
                CallResult::Owner {
                    dest: self.owner(id)?,
                    identity,
                }
            }
            _ => return Err(rp::Issue::InvalidReturn),
        };
        Ok(Call {
            callee,
            bindings,
            result,
        })
    }
    fn instruction<'p>(
        &self,
        op: &rp::ResourceOp,
        resolve_resource: impl FnOnce(usize) -> Option<&'p rp::ResourceFunction>,
    ) -> R<Instruction> {
        use rp::ResourceOp as O;
        Ok(match *op {
            O::Assign { dest, value } => Instruction::Copy {
                dest: self.scalar(dest)?,
                value: self.operand(value)?,
            },
            O::Binary {
                dest,
                op,
                left,
                right,
            } => Instruction::Binary {
                dest: self.scalar(dest)?,
                op,
                left: self.operand(left)?,
                right: self.operand(right)?,
            },
            O::Not { dest, value } => Instruction::Not {
                dest: self.scalar(dest)?,
                value: self.operand(value)?,
            },
            O::Empty { owner } => Instruction::Create {
                dest: self.owner(owner)?,
            },
            O::Move { source, dest } => Instruction::Transfer {
                source: self.owner(source)?,
                dest: self.owner(dest)?,
            },
            O::ReserveTo {
                owner,
                capacity,
                success,
            } => Instruction::ReserveTo {
                owner: self.write(owner)?,
                capacity: self.operand(capacity)?,
                success: self.scalar(success)?,
            },
            O::Push {
                owner,
                byte,
                success,
            } => Instruction::Push {
                owner: self.write(owner)?,
                byte: self.operand(byte)?,
                success: self.scalar(success)?,
            },
            O::Len { owner, dest } => Instruction::Len {
                owner: self.read(owner)?,
                dest: self.scalar(dest)?,
            },
            O::At { owner, index, dest } => Instruction::At {
                owner: self.read(owner)?,
                index: self.operand(index)?,
                dest: self.scalar(dest)?,
            },
            O::Drop { owner } => Instruction::Retire {
                owner: self.owner(owner)?,
            },
            O::Call {
                callee,
                ref args,
                dest,
            } => Instruction::Call(self.call(
                resolve_resource(callee).ok_or(rp::Issue::InvalidFunction)?,
                callee,
                args,
                dest,
            )?),
        })
    }
    fn exit(&self, exit: rp::ResourceExit, loans: &[LoanSlot]) -> R<Exit> {
        use rp::ResourceExit as E;
        let result = match exit {
            E::Goto(id) => return Ok(Exit::Goto(id)),
            E::Branch {
                condition,
                then_block,
                else_block,
            } => {
                return Ok(Exit::Branch {
                    condition: self.operand(condition)?,
                    then_block,
                    else_block,
                });
            }
            E::ReturnUnit => ReturnValue::Unit,
            E::ReturnScalar(o) => ReturnValue::Scalar(self.operand(o)?),
            E::ReturnOwner(id) => ReturnValue::Owner {
                owner: self.owner(id)?,
                identity: self.identity()?.ok_or(rp::Issue::InvalidOrigin)?,
            },
        };
        Ok(Exit::Close(CloseFrame {
            result,
            loans: loans.to_vec(),
        }))
    }
}

fn loans(params: &[Parameter]) -> Vec<LoanSlot> {
    params
        .iter()
        .filter_map(|&p| match p {
            Parameter::Share(slot) => Some(LoanSlot::Shared(slot)),
            Parameter::Mut(slot) => Some(LoanSlot::Exclusive(slot)),
            _ => None,
        })
        .collect()
}
/// Translate every operation and edge in stored order, including dead
/// blocks and unused functions. No graph identity, operation, cleanup
/// event or source contract is inferred from a fixture or discarded.
pub fn lower(program: &rp::ResourceProgram) -> Result<ExecutionPlan, rp::Diagnostic> {
    let checked = rp::check(program)?;
    let mut frames = Vec::with_capacity(program.functions.len());
    for (function, f) in program.functions.iter().enumerate() {
        let at = |issue| rp::Diagnostic {
            function: Some(function),
            block: None,
            op: None,
            issue,
        };
        let roles = Roles(f);
        let slots = roles.slots();
        let params = roles.params().map_err(at)?;
        let loans = loans(&params);
        let mut blocks = Vec::with_capacity(f.blocks.len());
        for (block, b) in f.blocks.iter().enumerate() {
            let at = |op, issue| rp::Diagnostic {
                function: Some(function),
                block: Some(block),
                op,
                issue,
            };
            let instructions = b
                .ops
                .iter()
                .enumerate()
                .map(|(i, op)| {
                    roles
                        .instruction(op, |callee| program.functions.get(callee))
                        .map_err(|issue| at(Some(i), issue))
                })
                .collect::<Result<Vec<_>, _>>()?;
            let exit = roles
                .exit(b.exit, &loans)
                .map_err(|issue| at(None, issue))?;
            blocks.push(PlanBlock { instructions, exit });
        }
        frames.push(FramePlan {
            slots,
            params,
            result: f.result,
            return_identity: roles.identity().map_err(at)?,
            entry: f.entry,
            blocks,
        });
    }
    Ok(ExecutionPlan {
        source: program.clone(),
        frames,
        bounds: checked.functions,
    })
}
