//! Private source-only byte-resource lowering for own O0. The input is the
//! original sealed PreparedBoundedResourceGraph, not ordinary MIR invented
//! from a resource program. Runtime calls remain typed fixed catalog
//! packets and original function IDs; no runtime/image/host/public route.
use super::abi::ScalarWord;
use super::asm::{FrameLayout, StackSlot};
use super::resource_abi::{
    Binding, Formal, Phase, PrimitiveAbi, ResourceAbi, ResourceFrame, RoleSlot, SiteKind,
};
use rable_logic::{ClosedResourcePrimitive as P, PreparedBoundedResourceGraph};
use rable_mir::{BinOp, resource_execution as ex, resource_program as rp};
use std::collections::{BTreeMap, BTreeSet};

fn error(why: &str) -> String {
    format!("private byte resource O0 plan: {why}")
}
fn word(ty: rp::ScalarType) -> ScalarWord {
    match ty {
        rp::ScalarType::U8 => ScalarWord::U8,
        rp::ScalarType::U64 => ScalarWord::U64,
        rp::ScalarType::Bool => ScalarWord::Bool,
    }
}
fn id(role: RoleSlot) -> usize {
    match role.source {
        ex::FrameSlot::Scalar { slot, .. } => slot.index(),
        ex::FrameSlot::Owner { slot, .. } => slot.index(),
        ex::FrameSlot::Shared(slot) => slot.index(),
        ex::FrameSlot::Exclusive(slot) => slot.index(),
    }
}
fn scalar_role(role: RoleSlot) -> Result<ScalarWord, String> {
    if let ex::FrameSlot::Scalar { ty, .. } = role.source {
        Ok(word(ty))
    } else {
        Err(error("owner or loan used as scalar"))
    }
}
fn owner_role(role: RoleSlot) -> Result<RoleSlot, String> {
    if matches!(role.source, ex::FrameSlot::Owner { .. }) {
        Ok(role)
    } else {
        Err(error("owning role required"))
    }
}
fn read_role(frame: &ResourceFrame<'_>, access: ex::ReadAccess) -> Result<RoleSlot, String> {
    let role = frame.role(match access {
        ex::ReadAccess::Owned(s) => s.index(),
        ex::ReadAccess::Shared(s) => s.index(),
        ex::ReadAccess::Exclusive(s) => s.index(),
    })?;
    if !matches!(
        (access, role.source),
        (ex::ReadAccess::Owned(_), ex::FrameSlot::Owner { .. })
            | (ex::ReadAccess::Shared(_), ex::FrameSlot::Shared(_))
            | (ex::ReadAccess::Exclusive(_), ex::FrameSlot::Exclusive(_))
    ) {
        return Err(error("read role differs from original access"));
    }
    Ok(role)
}
fn write_role(frame: &ResourceFrame<'_>, access: ex::WriteAccess) -> Result<RoleSlot, String> {
    let role = frame.role(match access {
        ex::WriteAccess::Owned(s) => s.index(),
        ex::WriteAccess::Exclusive(s) => s.index(),
    })?;
    if !matches!(
        (access, role.source),
        (
            ex::WriteAccess::Owned(_),
            ex::FrameSlot::Owner { mutable: true, .. }
        ) | (ex::WriteAccess::Exclusive(_), ex::FrameSlot::Exclusive(_))
    ) {
        return Err(error("write role differs from original access"));
    }
    Ok(role)
}
fn loan_role(frame: &ResourceFrame<'_>, loan: ex::LoanSlot) -> Result<RoleSlot, String> {
    let r = frame.role(match loan {
        ex::LoanSlot::Shared(s) => s.index(),
        ex::LoanSlot::Exclusive(s) => s.index(),
    })?;
    if !matches!(
        (loan, r.source),
        (ex::LoanSlot::Shared(_), ex::FrameSlot::Shared(_))
            | (ex::LoanSlot::Exclusive(_), ex::FrameSlot::Exclusive(_))
    ) {
        return Err(error("loan close role differs"));
    }
    Ok(r)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ScalarValue {
    pub(super) source: ex::ScalarOperand,
    pub(super) kind: ScalarWord,
    pub(super) slot: Option<RoleSlot>,
}
impl ScalarValue {
    fn new(frame: &ResourceFrame<'_>, source: ex::ScalarOperand) -> Result<Self, String> {
        let (kind, slot) = match source {
            ex::ScalarOperand::Slot(s) => {
                let r = frame.role(s.index())?;
                (scalar_role(r)?, Some(r))
            }
            ex::ScalarOperand::U8(_) => (ScalarWord::U8, None),
            ex::ScalarOperand::U64(_) => (ScalarWord::U64, None),
            ex::ScalarOperand::Bool(_) => (ScalarWord::Bool, None),
        };
        Ok(Self { source, kind, slot })
    }
    fn require(self, kind: ScalarWord) -> Result<Self, String> {
        if self.kind != kind {
            Err(error("scalar operand kind differs"))
        } else {
            Ok(self)
        }
    }
}
fn scalar_dest(
    frame: &ResourceFrame<'_>,
    dest: ex::ScalarSlot,
    kind: ScalarWord,
) -> Result<RoleSlot, String> {
    let r = frame.role(dest.index())?;
    if scalar_role(r)? != kind {
        return Err(error("scalar destination kind differs"));
    }
    Ok(r)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Argument {
    Scalar(ScalarValue),
    Token(RoleSlot),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct StagedArg {
    pub(super) position: usize,
    pub(super) stage: StackSlot,
    pub(super) value: Argument,
}
/// Exact accepted result and normal role update. Unexpected statuses always
/// terminate non-normally (trap); no hidden cleanup or fabricated false.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum PrimitiveReturn {
    FreshOwner {
        destination: RoleSlot,
    },
    CapacityScratch {
        scratch: StackSlot,
    },
    TryBool {
        destination: RoleSlot,
        denial: i64,
        owner: RoleSlot,
    },
    Scalar {
        destination: RoleSlot,
    },
    ReleaseThenClear {
        owner: RoleSlot,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct PrimitivePacket {
    /// Original ResourceAbi site index: independent observer target and
    /// exact source function/block/instruction/phase, not a symbol string.
    pub(super) site: usize,
    pub(super) abi: PrimitiveAbi,
    pub(super) phase: Phase,
    pub(super) args: Vec<StagedArg>,
    pub(super) result: PrimitiveReturn,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Transport {
    pub(super) binding: Binding,
    pub(super) actual: Argument,
    /// Capture every argument in source order before clearing any Take;
    /// then clear exactly these roles before loading argument registers.
    pub(super) taken: Option<RoleSlot>,
    /// Borrowed actual remains the same positive token throughout the call.
    pub(super) borrowed: Option<RoleSlot>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum UserReturn {
    UnitZero,
    Scalar(RoleSlot),
    Owner {
        destination: RoleSlot,
        identity: ex::CallIdentity,
        expected_take_stage: Option<StackSlot>,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct CallPacket {
    pub(super) site: usize,
    pub(super) callee: usize,
    pub(super) transports: Vec<Transport>,
    pub(super) returned: UserReturn,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Operation {
    ScalarCopy {
        destination: RoleSlot,
        value: ScalarValue,
    },
    /// Checked unsigned addition/subtraction (no truncation), comparisons
    /// and canonical Bool operations only. The original source proof binds
    /// arithmetic representability; machine guard must trap on violation.
    ScalarBinary {
        destination: RoleSlot,
        op: BinOp,
        left: ScalarValue,
        right: ScalarValue,
    },
    ScalarNot {
        destination: RoleSlot,
        value: ScalarValue,
    },
    /// Require positive source token and vacant destination. Move exact
    /// token then clear source; no new allocation or release.
    Move {
        transfer: usize,
        from: RoleSlot,
        to: RoleSlot,
    },
    Primitive(PrimitivePacket),
    /// Call Cap exactly once, validate returned capacity 0..64. Compare
    /// full request <= 64 with returned cap; no-op returns true, otherwise
    /// call Grow exactly once (0 true / -7 false), preserve original owner
    /// and contents on denial. Literal zero has no possible Grow site.
    Reserve {
        cap: PrimitivePacket,
        grow: Option<PrimitivePacket>,
        requested: ScalarValue,
        success: RoleSlot,
    },
    User(CallPacket),
}
#[derive(Debug)]
pub(super) struct Instruction<'g> {
    pub(super) source: &'g ex::Instruction,
    pub(super) ordinal: usize,
    pub(super) operation: Operation,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CloseValue {
    UnitZero,
    Scalar(ScalarValue),
    Owner {
        role: RoleSlot,
        identity: ex::ReturnIdentity,
        expected_take: Option<StackSlot>,
    },
}
#[derive(Debug)]
pub(super) struct Close<'g> {
    pub(super) source: &'g ex::CloseFrame,
    pub(super) value: CloseValue,
    /// Every other owner is already vacant on a normal (including handled
    /// allocation-denial) exit. No implicit drop is synthesized.
    pub(super) require_vacant: Vec<RoleSlot>,
    pub(super) end_loans: Vec<RoleSlot>,
    pub(super) clear_return: Option<RoleSlot>,
}
#[derive(Debug)]
pub(super) enum Exit<'g> {
    Goto(usize),
    Branch {
        condition: ScalarValue,
        yes: usize,
        no: usize,
    },
    Close(Close<'g>),
}
#[derive(Debug)]
pub(super) struct Block<'g> {
    pub(super) id: usize,
    pub(super) instructions: Vec<Instruction<'g>>,
    pub(super) exit: Exit<'g>,
}
#[derive(Debug)]
pub(super) struct Frame<'g> {
    pub(super) id: usize,
    pub(super) entry: usize,
    pub(super) layout: FrameLayout,
    /// Physically zero all role slots before receiving formals; scalar
    /// zeros are NOT semantic initializers of uninitialized source locals.
    pub(super) zero_roles: Vec<RoleSlot>,
    pub(super) formals: Vec<Formal>,
    pub(super) blocks: Vec<Block<'g>>,
}
#[derive(Debug)]
pub(super) struct ResourcePlan<'g, 'prepared, 'proof> {
    pub(super) abi: ResourceAbi<'g, 'prepared, 'proof>,
    pub(super) frames: Vec<Frame<'g>>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct SourceSite {
    function: usize,
    block: usize,
    instruction: usize,
}
struct PrimitiveSelector {
    semantic: P,
    owner: RoleSlot,
    operand: Option<ex::ScalarOperand>,
    phase: Phase,
}
struct Catalog {
    sites: BTreeMap<SourceSite, Vec<usize>>,
    moves: BTreeMap<SourceSite, usize>,
    used: BTreeSet<usize>,
    used_moves: BTreeSet<usize>,
}
impl Catalog {
    fn new(abi: &ResourceAbi<'_, '_, '_>) -> Result<Self, String> {
        let mut sites: BTreeMap<SourceSite, Vec<usize>> = BTreeMap::new();
        let mut moves = BTreeMap::new();
        for (i, s) in abi.sites().iter().enumerate() {
            sites
                .entry(SourceSite {
                    function: s.function,
                    block: s.block,
                    instruction: s.instruction,
                })
                .or_default()
                .push(i);
        }
        for (i, s) in abi.transfers().iter().enumerate() {
            if moves
                .insert(
                    SourceSite {
                        function: s.function,
                        block: s.block,
                        instruction: s.instruction,
                    },
                    i,
                )
                .is_some()
            {
                return Err(error("duplicate transfer site"));
            }
        }
        Ok(Self {
            sites,
            moves,
            used: BTreeSet::new(),
            used_moves: BTreeSet::new(),
        })
    }
    fn primitive(
        &mut self,
        abi: &ResourceAbi<'_, '_, '_>,
        key: SourceSite,
        source: &ex::Instruction,
        selector: PrimitiveSelector,
        result: PrimitiveReturn,
        values: Vec<Argument>,
    ) -> Result<PrimitivePacket, String> {
        let PrimitiveSelector {
            semantic,
            owner,
            operand,
            phase,
        } = selector;
        let frame = abi
            .frame(key.function)
            .ok_or_else(|| error("primitive frame absent"))?;
        let mut candidates=self.sites.get(&key).into_iter().flatten().copied().filter(|i|matches!(&abi.sites()[*i].kind,SiteKind::Primitive(p) if p.abi.semantic()==semantic));
        let site = candidates
            .next()
            .ok_or_else(|| error("exact primitive site missing"))?;
        if candidates.next().is_some() || !self.used.insert(site) {
            return Err(error("ambiguous or reused primitive site"));
        }
        let original = &abi.sites()[site];
        let SiteKind::Primitive(p) = &original.kind else {
            unreachable!()
        };
        if !std::ptr::eq(original.source, source)
            || p.owner != id(owner)
            || p.operand != operand
            || p.phase != phase
            || p.abi.signature().1 != values.len()
        {
            return Err(error("primitive call packet differs from source-bound ABI"));
        }
        let args = values
            .into_iter()
            .enumerate()
            .map(|(position, value)| {
                Ok(StagedArg {
                    position,
                    stage: frame.stage(position)?,
                    value,
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        Ok(PrimitivePacket {
            site,
            abi: p.abi,
            phase,
            args,
            result,
        })
    }
    fn user(
        &mut self,
        abi: &ResourceAbi<'_, '_, '_>,
        key: SourceSite,
        source: &ex::Instruction,
        call: &ex::Call,
    ) -> Result<CallPacket, String> {
        let frame = abi
            .frame(key.function)
            .ok_or_else(|| error("missing caller frame"))?;
        let ids = self
            .sites
            .get(&key)
            .ok_or_else(|| error("missing user call site"))?;
        let [site] = ids.as_slice() else {
            return Err(error("ambiguous user call site"));
        };
        let original = &abi.sites()[*site];
        let SiteKind::User(user) = &original.kind else {
            return Err(error("user call bound to primitive"));
        };
        if !self.used.insert(*site)
            || !std::ptr::eq(original.source, source)
            || !std::ptr::eq(user.source, call)
            || user.bindings.len() != call.bindings.len()
        {
            return Err(error("user call no longer retains exact source"));
        }
        let mut transports = Vec::new();
        let mut actuals: BTreeMap<usize, bool> = BTreeMap::new();
        for (&binding, &src) in user.bindings.iter().zip(&call.bindings) {
            if binding.source != src
                || binding.position != transports.len()
                || binding.staged != frame.stage(binding.position)?
            {
                return Err(error("ordered user call binding differs"));
            }
            let (actual, taken, borrowed) = match src {
                ex::CallBinding::Copy { actual, .. } => (
                    Argument::Scalar(ScalarValue::new(frame, actual)?),
                    None,
                    None,
                ),
                ex::CallBinding::Take { actual, .. } => {
                    let role = owner_role(frame.role(actual.index())?)?;
                    (Argument::Token(role), Some(role), None)
                }
                ex::CallBinding::Share { actual, .. } | ex::CallBinding::Mut { actual, .. } => {
                    let role = owner_role(frame.role(actual.index())?)?;
                    (Argument::Token(role), None, Some(role))
                }
            };
            if let Argument::Token(role) = actual {
                // Repeated shared actuals are the sole allowed alias. Take
                // and Mut cannot coexist with any other actual of this role.
                let shared = matches!(src, ex::CallBinding::Share { .. });
                if actuals
                    .get(&id(role))
                    .is_some_and(|previous| !*previous || !shared)
                {
                    return Err(error("aliased exclusive or taken call actual"));
                }
                actuals.insert(id(role), shared);
            }
            transports.push(Transport {
                binding,
                actual,
                taken,
                borrowed,
            });
        }
        let returned = match call.result {
            ex::CallResult::Unit => UserReturn::UnitZero,
            ex::CallResult::Scalar(_) => UserReturn::Scalar(
                user.destination
                    .ok_or_else(|| error("missing scalar result role"))?,
            ),
            ex::CallResult::Owner { identity, .. } => {
                let destination = user
                    .destination
                    .ok_or_else(|| error("missing owner result role"))?;
                let expected_take_stage = match identity {
                    ex::CallIdentity::Fresh => None,
                    ex::CallIdentity::Transferred { actual, formal } => Some(
                        transports
                            .iter()
                            .find(|t| t.binding.source == ex::CallBinding::Take { actual, formal })
                            .ok_or_else(|| error("transfer result lacks exact staged Take"))?
                            .binding
                            .staged,
                    ),
                };
                UserReturn::Owner {
                    destination,
                    identity,
                    expected_take_stage,
                }
            }
        };
        Ok(CallPacket {
            site: *site,
            callee: call.callee,
            transports,
            returned,
        })
    }
}

fn lower_instruction(
    abi: &ResourceAbi<'_, '_, '_>,
    catalog: &mut Catalog,
    key: SourceSite,
    source: &ex::Instruction,
) -> Result<Operation, String> {
    let frame = abi
        .frame(key.function)
        .ok_or_else(|| error("missing source frame"))?;
    let scalar = |v| ScalarValue::new(frame, v);
    let result = match source {
        ex::Instruction::Copy { dest, value } => {
            let value = scalar(*value)?;
            Operation::ScalarCopy {
                destination: scalar_dest(frame, *dest, value.kind)?,
                value,
            }
        }
        ex::Instruction::Binary {
            dest,
            op,
            left,
            right,
        } => {
            let left = scalar(*left)?;
            let right = scalar(*right)?.require(left.kind)?;
            let kind = match op {
                BinOp::Eq | BinOp::Ne => ScalarWord::Bool,
                BinOp::Add | BinOp::Sub if left.kind != ScalarWord::Bool => left.kind,
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge if left.kind != ScalarWord::Bool => {
                    ScalarWord::Bool
                }
                BinOp::And | BinOp::Or if left.kind == ScalarWord::Bool => ScalarWord::Bool,
                _ => return Err(error("unsupported resource scalar binary")),
            };
            Operation::ScalarBinary {
                destination: scalar_dest(frame, *dest, kind)?,
                op: *op,
                left,
                right,
            }
        }
        ex::Instruction::Not { dest, value } => Operation::ScalarNot {
            destination: scalar_dest(frame, *dest, ScalarWord::Bool)?,
            value: scalar(*value)?.require(ScalarWord::Bool)?,
        },
        ex::Instruction::Create { dest } => {
            let destination = owner_role(frame.role(dest.index())?)?;
            let zero = ex::ScalarOperand::U64(0);
            Operation::Primitive(catalog.primitive(
                abi,
                key,
                source,
                PrimitiveSelector {
                    semantic: P::NewEmpty,
                    owner: destination,
                    operand: Some(zero),
                    phase: Phase::Always,
                },
                PrimitiveReturn::FreshOwner { destination },
                vec![Argument::Scalar(scalar(zero)?)],
            )?)
        }
        ex::Instruction::Transfer {
            source: actual,
            dest,
        } => {
            let from = owner_role(frame.role(actual.index())?)?;
            let to = owner_role(frame.role(dest.index())?)?;
            let transfer = *catalog
                .moves
                .get(&key)
                .ok_or_else(|| error("missing exact move site"))?;
            let m = abi.transfers()[transfer];
            if from == to
                || !catalog.used_moves.insert(transfer)
                || !std::ptr::eq(m.source, source)
                || m.from != from
                || m.to != to
            {
                return Err(error("move differs from sealed role transfer"));
            }
            Operation::Move { transfer, from, to }
        }
        ex::Instruction::ReserveTo {
            owner,
            capacity,
            success,
        } => {
            let owner = write_role(frame, *owner)?;
            let requested = scalar(*capacity)?.require(ScalarWord::U64)?;
            let success = scalar_dest(frame, *success, ScalarWord::Bool)?;
            let cap = catalog.primitive(
                abi,
                key,
                source,
                PrimitiveSelector {
                    semantic: P::Capacity,
                    owner,
                    operand: None,
                    phase: Phase::Always,
                },
                PrimitiveReturn::CapacityScratch {
                    scratch: frame.scratch()?,
                },
                vec![Argument::Token(owner)],
            )?;
            let grow = if *capacity == ex::ScalarOperand::U64(0) {
                None
            } else {
                Some(catalog.primitive(
                    abi,
                    key,
                    source,
                    PrimitiveSelector {
                        semantic: P::Grow,
                        owner,
                        operand: Some(*capacity),
                        phase: Phase::GrowIfNeeded,
                    },
                    PrimitiveReturn::TryBool {
                        destination: success,
                        denial: -7,
                        owner,
                    },
                    vec![Argument::Token(owner), Argument::Scalar(requested)],
                )?)
            };
            Operation::Reserve {
                cap,
                grow,
                requested,
                success,
            }
        }
        ex::Instruction::Push {
            owner,
            byte,
            success,
        } => {
            let owner = write_role(frame, *owner)?;
            let value = scalar(*byte)?.require(ScalarWord::U8)?;
            let destination = scalar_dest(frame, *success, ScalarWord::Bool)?;
            Operation::Primitive(catalog.primitive(
                abi,
                key,
                source,
                PrimitiveSelector {
                    semantic: P::Push,
                    owner,
                    operand: Some(*byte),
                    phase: Phase::Always,
                },
                PrimitiveReturn::TryBool {
                    destination,
                    denial: -4,
                    owner,
                },
                vec![Argument::Token(owner), Argument::Scalar(value)],
            )?)
        }
        ex::Instruction::Len { owner, dest } => {
            let owner = read_role(frame, *owner)?;
            let destination = scalar_dest(frame, *dest, ScalarWord::U64)?;
            Operation::Primitive(catalog.primitive(
                abi,
                key,
                source,
                PrimitiveSelector {
                    semantic: P::Len,
                    owner,
                    operand: None,
                    phase: Phase::Always,
                },
                PrimitiveReturn::Scalar { destination },
                vec![Argument::Token(owner)],
            )?)
        }
        ex::Instruction::At { owner, index, dest } => {
            let owner = read_role(frame, *owner)?;
            let value = scalar(*index)?.require(ScalarWord::U64)?;
            let destination = scalar_dest(frame, *dest, ScalarWord::U8)?;
            Operation::Primitive(catalog.primitive(
                abi,
                key,
                source,
                PrimitiveSelector {
                    semantic: P::Read,
                    owner,
                    operand: Some(*index),
                    phase: Phase::Always,
                },
                PrimitiveReturn::Scalar { destination },
                vec![Argument::Token(owner), Argument::Scalar(value)],
            )?)
        }
        ex::Instruction::Retire { owner } => {
            let owner = owner_role(frame.role(owner.index())?)?;
            Operation::Primitive(catalog.primitive(
                abi,
                key,
                source,
                PrimitiveSelector {
                    semantic: P::Release,
                    owner,
                    operand: None,
                    phase: Phase::Always,
                },
                PrimitiveReturn::ReleaseThenClear { owner },
                vec![Argument::Token(owner)],
            )?)
        }
        ex::Instruction::Call(call) => Operation::User(catalog.user(abi, key, source, call)?),
    };
    Ok(result)
}

fn lower_exit<'g>(
    frame: &ResourceFrame<'g>,
    block: usize,
    source: &'g ex::Exit,
) -> Result<Exit<'g>, String> {
    Ok(match source {
        ex::Exit::Goto(to) => Exit::Goto(*to),
        ex::Exit::Branch {
            condition,
            then_block,
            else_block,
        } => Exit::Branch {
            condition: ScalarValue::new(frame, *condition)?.require(ScalarWord::Bool)?,
            yes: *then_block,
            no: *else_block,
        },
        ex::Exit::Close(close) => {
            let match_close = frame
                .closes()
                .iter()
                .find(|c| c.block == block)
                .ok_or_else(|| error("source close absent"))?;
            if match_close.result != close.result {
                return Err(error("close result differs from original ABI"));
            }
            let (value, clear_return) = match close.result {
                ex::ReturnValue::Unit if frame.source().result == rp::ResultMode::Unit => {
                    (CloseValue::UnitZero, None)
                }
                ex::ReturnValue::Scalar(s) => {
                    let rp::ResultMode::Scalar(ty) = frame.source().result else {
                        return Err(error("wrong scalar return mode"));
                    };
                    (
                        CloseValue::Scalar(ScalarValue::new(frame, s)?.require(word(ty))?),
                        None,
                    )
                }
                ex::ReturnValue::Owner { owner, identity }
                    if frame.source().return_identity == Some(identity) =>
                {
                    let role = owner_role(frame.role(owner.index())?)?;
                    if match_close.returned != Some(id(role)) {
                        return Err(error("owner close role differs"));
                    }
                    let expected_take = match identity {
                        ex::ReturnIdentity::Fresh => None,
                        ex::ReturnIdentity::TransferParam(param) => Some(
                            frame
                                .formals()
                                .iter()
                                .find(|f| f.source == ex::Parameter::Take(param))
                                .and_then(|f| f.original_take)
                                .ok_or_else(|| {
                                    error("returned owner lacks original Take witness")
                                })?,
                        ),
                    };
                    (
                        CloseValue::Owner {
                            role,
                            identity,
                            expected_take,
                        },
                        Some(role),
                    )
                }
                _ => return Err(error("unsupported source return mode")),
            };
            let end_loans = close
                .loans
                .iter()
                .copied()
                .map(|loan| loan_role(frame, loan))
                .collect::<Result<Vec<_>, _>>()?;
            let require_vacant = frame
                .roles()
                .iter()
                .copied()
                .filter(|r| {
                    matches!(r.source, ex::FrameSlot::Owner { .. }) && Some(*r) != clear_return
                })
                .collect();
            Exit::Close(Close {
                source: close,
                value,
                require_vacant,
                end_loans,
                clear_return,
            })
        }
    })
}

// Conservative role-state cross-check on the original prepared finite DAG.
// This is not a new token identity, allocation, or contract proof. Those
// remain with the sealed source and actual independent resource observer.
// Intersect scalar definite initialization; all incoming live/vacant owner
// and loan roles must agree. Disagreement fails closed rather than guessing.
fn live(state: &[bool], r: RoleSlot) -> Result<(), String> {
    if state.get(id(r)) == Some(&true) {
        Ok(())
    } else {
        Err(error("read requires live initialized source role"))
    }
}
fn vacant(state: &[bool], r: RoleSlot) -> Result<(), String> {
    if state.get(id(r)) == Some(&false) {
        Ok(())
    } else {
        Err(error("destination/close requires vacant source role"))
    }
}
fn write(state: &mut [bool], r: RoleSlot, value: bool) -> Result<(), String> {
    *state
        .get_mut(id(r))
        .ok_or_else(|| error("role outside frame state"))? = value;
    Ok(())
}
fn value(state: &[bool], s: ScalarValue) -> Result<(), String> {
    if let Some(role) = s.slot {
        live(state, role)
    } else {
        Ok(())
    }
}
fn arguments(state: &[bool], packet: &PrimitivePacket) -> Result<(), String> {
    for a in &packet.args {
        match a.value {
            Argument::Scalar(s) => value(state, s)?,
            Argument::Token(r) => live(state, r)?,
        }
    }
    Ok(())
}
fn primitive_flow(state: &mut [bool], packet: &PrimitivePacket) -> Result<(), String> {
    arguments(state, packet)?;
    match packet.result {
        PrimitiveReturn::FreshOwner { destination } => {
            vacant(state, destination)?;
            write(state, destination, true)
        }
        PrimitiveReturn::CapacityScratch { .. } => Ok(()),
        PrimitiveReturn::TryBool {
            destination, owner, ..
        } => {
            live(state, owner)?;
            write(state, destination, true)
        }
        PrimitiveReturn::Scalar { destination } => write(state, destination, true),
        PrimitiveReturn::ReleaseThenClear { owner } => {
            live(state, owner)?;
            write(state, owner, false)
        }
    }
}
fn operation_flow(state: &mut [bool], operation: &Operation) -> Result<(), String> {
    match operation {
        Operation::ScalarCopy {
            destination,
            value: s,
        }
        | Operation::ScalarNot {
            destination,
            value: s,
        } => {
            value(state, *s)?;
            write(state, *destination, true)
        }
        Operation::ScalarBinary {
            destination,
            left,
            right,
            ..
        } => {
            value(state, *left)?;
            value(state, *right)?;
            write(state, *destination, true)
        }
        Operation::Move { from, to, .. } => {
            live(state, *from)?;
            vacant(state, *to)?;
            write(state, *from, false)?;
            write(state, *to, true)
        }
        Operation::Primitive(p) => primitive_flow(state, p),
        Operation::Reserve {
            cap,
            grow,
            requested,
            success,
        } => {
            value(state, *requested)?;
            primitive_flow(state, cap)?;
            if let Some(grow) = grow {
                primitive_flow(state, grow)?;
            }
            // No-op branch also writes exact true; either path preserves
            // role liveness and source owns allocation outcome semantics.
            write(state, *success, true)
        }
        Operation::User(call) => {
            for t in &call.transports {
                match t.actual {
                    Argument::Scalar(s) => value(state, s)?,
                    Argument::Token(r) => live(state, r)?,
                }
            }
            for t in &call.transports {
                if let Some(taken) = t.taken {
                    write(state, taken, false)?;
                }
            }
            for t in &call.transports {
                if let Some(borrowed) = t.borrowed {
                    live(state, borrowed)?;
                }
            }
            match call.returned {
                UserReturn::UnitZero => Ok(()),
                UserReturn::Scalar(r) => write(state, r, true),
                UserReturn::Owner { destination, .. } => {
                    vacant(state, destination)?;
                    write(state, destination, true)
                }
            }
        }
    }
}
fn validate_flow(frame: &Frame<'_>) -> Result<(), String> {
    let mut initial = vec![false; frame.zero_roles.len()];
    for &formal in &frame.formals {
        vacant(&initial, formal.received)?;
        write(&mut initial, formal.received, true)?;
    }
    let mut states = BTreeMap::from([(frame.entry, initial)]);
    for block in &frame.blocks {
        let mut state = states
            .remove(&block.id)
            .ok_or_else(|| error("missing prepared incoming role state"))?;
        for instruction in &block.instructions {
            operation_flow(&mut state, &instruction.operation)?;
        }
        let successors = match &block.exit {
            Exit::Goto(to) => vec![*to],
            Exit::Branch { condition, yes, no } => {
                value(&state, *condition)?;
                if yes == no {
                    vec![*yes]
                } else {
                    vec![*yes, *no]
                }
            }
            Exit::Close(close) => {
                match close.value {
                    CloseValue::UnitZero => {}
                    CloseValue::Scalar(s) => value(&state, s)?,
                    CloseValue::Owner { role, .. } => live(&state, role)?,
                }
                for &owner in &close.require_vacant {
                    vacant(&state, owner)?;
                }
                for &loan in &close.end_loans {
                    live(&state, loan)?;
                    write(&mut state, loan, false)?;
                }
                if let Some(owner) = close.clear_return {
                    write(&mut state, owner, false)?;
                }
                for &role in &frame.zero_roles {
                    if !matches!(role.source, ex::FrameSlot::Scalar { .. }) {
                        vacant(&state, role)?;
                    }
                }
                vec![]
            }
        };
        for to in successors {
            if let Some(other) = states.get_mut(&to) {
                for &role in &frame.zero_roles {
                    let i = id(role);
                    if matches!(role.source, ex::FrameSlot::Scalar { .. }) {
                        other[i] &= state[i];
                    } else if other[i] != state[i] {
                        return Err(error("role liveness differs at prepared join"));
                    }
                }
            } else {
                states.insert(to, state.clone());
            }
        }
    }
    if !states.is_empty() {
        return Err(error("role flow escaped prepared schedule"));
    }
    Ok(())
}

/// Bind all reachable frames, original source instructions, call/primitive
/// sites, transfers and exits to the exact sealed graph. No supplied plans
/// or alternate runtime targets, machine code, or proof weakening.
pub(super) fn plan_resource<'g, 'prepared, 'proof>(
    graph: &'g PreparedBoundedResourceGraph<'prepared, 'proof>,
) -> Result<ResourcePlan<'g, 'prepared, 'proof>, String> {
    let abi = ResourceAbi::new(graph)?;
    let mut catalog = Catalog::new(&abi)?;
    let mut frames = Vec::new();
    for &function in graph.reachable_functions() {
        let original = abi
            .frame(function)
            .ok_or_else(|| error("missing reachable exact ABI frame"))?;
        let mut frame = Frame {
            id: function,
            entry: original.source().entry,
            layout: original.layout(),
            zero_roles: original.roles().to_vec(),
            formals: original.formals().to_vec(),
            blocks: vec![],
        };
        for &block in original.schedule() {
            let src = &original.source().blocks[block];
            let mut instructions = Vec::new();
            for (instruction, source) in src.instructions.iter().enumerate() {
                let key = SourceSite {
                    function,
                    block,
                    instruction,
                };
                let operation = lower_instruction(&abi, &mut catalog, key, source)?;
                instructions.push(Instruction {
                    source,
                    ordinal: instruction,
                    operation,
                });
            }
            frame.blocks.push(Block {
                id: block,
                instructions,
                exit: lower_exit(original, block, &src.exit)?,
            });
        }
        validate_flow(&frame)?;
        frames.push(frame);
    }
    if !std::ptr::eq(abi.graph(), graph)
        || catalog.used.len() != abi.sites().len()
        || catalog.used_moves.len() != abi.transfers().len()
    {
        return Err(error("unconsumed exact source call/transfer inventory"));
    }
    Ok(ResourcePlan { abi, frames })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::{
        VerifiedResourceProgram, prepare_bounded_resource_graph, prepare_closed_resource_plan,
        verify_resource_program,
    };

    fn proof(source: &str) -> VerifiedResourceProgram {
        let ast = rable_syntax::parse(source).unwrap();
        let p = rp::lower_source(&ast).unwrap();
        verify_resource_program(&p).unwrap()
    }
    const ZERO_MOVE: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures {result==42} {
    let v:Vec<u8>=vec_empty::<u8>();
    let mut renamed:Vec<u8>=v;
    let ready:bool=vec_try_reserve(&mut renamed,0);
    vec_drop(renamed);
    if ready { return 42; }
    return 99;
}
"#;
    fn original_sites(plan: &ResourcePlan<'_, '_, '_>) {
        let mut calls = BTreeSet::new();
        let mut transfers = BTreeSet::new();
        for frame in &plan.frames {
            let original = plan.abi.frame(frame.id).unwrap();
            assert_eq!(frame.layout, original.layout());
            assert_eq!(frame.formals, original.formals());
            assert_eq!(frame.zero_roles, original.roles());
            assert_eq!(
                frame.blocks.iter().map(|b| b.id).collect::<Vec<_>>(),
                original.schedule()
            );
            for block in &frame.blocks {
                let src = &original.source().blocks[block.id];
                assert_eq!(block.instructions.len(), src.instructions.len());
                for i in &block.instructions {
                    assert!(std::ptr::eq(i.source, &src.instructions[i.ordinal]));
                    let mut packet = |p: &PrimitivePacket| {
                        assert!(calls.insert(p.site));
                        let s = &plan.abi.sites()[p.site];
                        assert!(std::ptr::eq(s.source, i.source));
                        assert_eq!(s.function, frame.id);
                        assert_eq!(s.block, block.id);
                        assert_eq!(s.instruction, i.ordinal);
                        assert_eq!(p.args.len(), p.abi.signature().1);
                        for a in &p.args {
                            assert_eq!(a.stage, original.stage(a.position).unwrap());
                        }
                    };
                    match &i.operation {
                        Operation::Primitive(p) => packet(p),
                        Operation::Reserve { cap, grow, .. } => {
                            assert_eq!(cap.abi.semantic(), P::Capacity);
                            packet(cap);
                            if let Some(g) = grow {
                                assert_eq!(g.abi.semantic(), P::Grow);
                                packet(g);
                            }
                        }
                        Operation::User(u) => {
                            assert!(calls.insert(u.site));
                            let s = &plan.abi.sites()[u.site];
                            assert!(std::ptr::eq(s.source, i.source));
                            assert_eq!(s.function, frame.id);
                            assert_eq!(s.block, block.id);
                            assert_eq!(s.instruction, i.ordinal);
                        }
                        Operation::Move { transfer, from, to } => {
                            assert!(transfers.insert(*transfer));
                            let m = &plan.abi.transfers()[*transfer];
                            assert!(std::ptr::eq(m.source, i.source));
                            assert_eq!((*from, *to), (m.from, m.to));
                        }
                        _ => {}
                    }
                }
                if let Exit::Close(c) = &block.exit {
                    let ex::Exit::Close(original) = &src.exit else {
                        panic!("wrong original close")
                    };
                    assert!(std::ptr::eq(c.source, original));
                }
            }
        }
        assert_eq!(calls.len(), plan.abi.sites().len());
        assert_eq!(transfers.len(), plan.abi.transfers().len());
    }
    #[test]
    fn complete_resource_builder_plan_retains_every_original_site_and_owner_mode() {
        let proof = proof(include_str!(
            "../../../../tests/spec/resource-record-builder/future-main.rb.txt"
        ));
        let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
        let graph = prepare_bounded_resource_graph(&prepared).unwrap();
        let plan = plan_resource(&graph).unwrap();
        assert!(std::ptr::eq(plan.abi.graph(), &graph));
        assert_eq!(plan.frames.len(), 7);
        assert_eq!(graph.entry_bound().positive_reserve_sites, 3);
        original_sites(&plan);
        let mut take = false;
        let mut shared = false;
        let mut exclusive = false;
        let mut grow = false;
        let mut push = false;
        let mut fresh = false;
        let mut returned = false;
        for i in plan
            .frames
            .iter()
            .flat_map(|f| &f.blocks)
            .flat_map(|b| &b.instructions)
        {
            match &i.operation {
                Operation::Reserve { grow: Some(g), .. } => {
                    assert!(matches!(
                        g.result,
                        PrimitiveReturn::TryBool { denial: -7, .. }
                    ));
                    grow = true;
                }
                Operation::Primitive(p) if p.abi.semantic() == P::Push => {
                    assert!(matches!(
                        p.result,
                        PrimitiveReturn::TryBool { denial: -4, .. }
                    ));
                    push = true;
                }
                Operation::User(u) => {
                    for t in &u.transports {
                        match t.binding.source {
                            ex::CallBinding::Take { .. } => {
                                take = true;
                                assert!(t.taken.is_some() && t.borrowed.is_none());
                            }
                            ex::CallBinding::Share { .. } => {
                                shared = true;
                                assert!(t.taken.is_none() && t.borrowed.is_some());
                            }
                            ex::CallBinding::Mut { .. } => {
                                exclusive = true;
                                assert!(t.taken.is_none() && t.borrowed.is_some());
                            }
                            _ => {}
                        }
                    }
                    match u.returned {
                        UserReturn::Owner {
                            identity: ex::CallIdentity::Fresh,
                            expected_take_stage,
                            ..
                        } => {
                            assert!(expected_take_stage.is_none());
                            fresh = true;
                        }
                        UserReturn::Owner {
                            identity: ex::CallIdentity::Transferred { .. },
                            expected_take_stage,
                            ..
                        } => {
                            assert!(expected_take_stage.is_some());
                            returned = true;
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
        }
        assert!(take && shared && exclusive && grow && push && fresh && returned);
        assert!(plan.frames.iter().flat_map(|f| &f.blocks).any(|b| matches!(
            &b.exit,
            Exit::Close(Close {
                value: CloseValue::Owner {
                    identity: ex::ReturnIdentity::TransferParam(_),
                    expected_take: Some(_),
                    ..
                },
                ..
            })
        )));
    }
    #[test]
    fn literal_zero_reserve_is_cap_only_move_and_explicit_release() {
        let proof = proof(ZERO_MOVE);
        let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
        let graph = prepare_bounded_resource_graph(&prepared).unwrap();
        let plan = plan_resource(&graph).unwrap();
        original_sites(&plan);
        assert_eq!(graph.entry_bound().positive_reserve_sites, 0);
        assert_eq!(
            plan.abi.primitives(),
            &[P::NewEmpty, P::Capacity, P::Release].into_iter().collect()
        );
        assert!(plan.frames[0].blocks.iter().flat_map(|b|&b.instructions).any(|i|matches!(&i.operation,Operation::Reserve{grow:None,requested,..} if requested.source==ex::ScalarOperand::U64(0))));
        assert!(
            plan.frames[0]
                .blocks
                .iter()
                .flat_map(|b| &b.instructions)
                .any(|i| matches!(&i.operation, Operation::Move { .. }))
        );
    }
    #[test]
    fn independent_role_flow_rejects_missing_release_and_missing_move() {
        let proof = proof(ZERO_MOVE);
        let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
        let graph = prepare_bounded_resource_graph(&prepared).unwrap();
        let mut plan = plan_resource(&graph).unwrap();
        for b in &mut plan.frames[0].blocks {
            b.instructions.retain(
                |i| !matches!(&i.operation,Operation::Primitive(p) if p.abi.semantic()==P::Release),
            );
        }
        assert!(validate_flow(&plan.frames[0]).is_err());
        let mut plan = plan_resource(&graph).unwrap();
        for b in &mut plan.frames[0].blocks {
            b.instructions
                .retain(|i| !matches!(&i.operation, Operation::Move { .. }));
        }
        assert!(validate_flow(&plan.frames[0]).is_err());
    }
    #[test]
    fn checked_scalar_arithmetic_keeps_declared_width_and_source_proof() {
        let proof = proof(
            "#[verified] fn main()->u8 effects [Alloc] ensures{result==42}{let v:Vec<u8>=vec_empty::<u8>();let a:u8=40;let b:u8=2;let c:u8=a+b;vec_drop(v);return c;}",
        );
        let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
        let graph = prepare_bounded_resource_graph(&prepared).unwrap();
        let plan = plan_resource(&graph).unwrap();
        original_sites(&plan);
        assert!(plan.frames[0].blocks.iter().flat_map(|b|&b.instructions).any(|i|matches!(&i.operation,Operation::ScalarBinary{op:BinOp::Add,left,right,destination} if left.kind==ScalarWord::U8&&right.kind==ScalarWord::U8&&scalar_role(*destination)==Ok(ScalarWord::U8))));
    }
}
