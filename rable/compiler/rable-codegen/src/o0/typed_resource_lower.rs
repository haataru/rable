//! Private source-only typed resource plan from the selected exact existing
//! prepared byte+machine profile. The original verified SequenceModule is
//! authoritative, with independently prepared byte instructions retained.
//! No canonical/legacy conversion, arbitrary pointer, new runtime or gate.
use super::typed_resource_abi::{
    FrameEvidence, Marker, Phase, Role as MachineRole, TypedAbi, TypedProfile, TypedResourceAbi,
};
use rable_logic::{
    ByteMutationExit, ByteSequenceInstruction as BOp, ByteSequenceOperand, ComposedByteExit,
    ComposedByteFrame, ComposedByteInstruction, ScopedByteCallArg, VerifiedSequenceModule,
};
use rable_mir::Ty;
use rable_mir::owned_sequence::{
    self as ir, CallArg, CallDest, Exit, FunctionResult, LoanMode, LocalKind, Op, Operand,
    OwnerFlavor, OwnerOrigin, OwnerType, ReturnRelation, SequenceFunction, ShapeId, Value,
};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

// Existing composed typed/text/loan machine observer limit, not a new
// arbitrary language capacity. Preserve the selected prepared profile's
// exact operation/schedule bounds (including narrower shape constraints).
const MACHINE_BYTES: u64 = 64;
fn error(why: &str) -> String {
    format!("private typed resource O0 plan: {why}")
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Shape {
    pub(super) id: ShapeId,
    pub(super) stride: u64,
    pub(super) logical_capacity: u64,
    pub(super) layout_byte_capacity: u64,
    pub(super) machine_element_capacity: u64,
}
impl Shape {
    /// A valid whole-element byte extent must fit both the exact original
    /// shape and unchanged machine storage geometry. No spare-cell reads.
    fn byte_count(self, n: u64) -> Option<u64> {
        if n > self.logical_capacity || n > self.machine_element_capacity {
            return None;
        }
        let bytes = n.checked_mul(self.stride)?;
        (bytes <= self.layout_byte_capacity && bytes <= MACHINE_BYTES).then_some(bytes)
    }
    fn element(self, index: u64) -> Option<Range<u64>> {
        let start = self.byte_count(index)?;
        let end = self.byte_count(index.checked_add(1)?)?;
        Some(start..end)
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Role {
    pub(super) local: usize,
    pub(super) source: ir::LocalDecl,
    pub(super) shape: Shape,
    pub(super) machine: MachineRole,
}
impl Role {
    fn copy(self) -> Result<Self, String> {
        if self.source.kind == LocalKind::Value(self.shape.id) {
            Ok(self)
        } else {
            Err(error("copy operand/dest is not original value local"))
        }
    }
    fn owner(self) -> Option<OwnerType> {
        self.source.kind.owner_type()
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Access {
    pub(super) role: Role,
    pub(super) storage: OwnerType,
    pub(super) loan: Option<LoanMode>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum CopySource {
    Local(Role),
    Literal(Vec<u8>),
}
#[derive(Clone, Debug)]
pub(super) struct CopyValue<'p> {
    pub(super) original: &'p Operand,
    pub(super) shape: Shape,
    pub(super) bytes: CopySource,
}

#[derive(Clone, Debug)]
pub(super) enum Binding<'p> {
    Copy {
        position: usize,
        actual: CopyValue<'p>,
        formal: Role,
    },
    Take {
        position: usize,
        actual: Role,
        formal: Role,
    },
    Share {
        position: usize,
        actual: Role,
        formal: Role,
    },
    Mut {
        position: usize,
        actual: Role,
        formal: Role,
    },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct LoanTransfer {
    pub(super) position: usize,
    pub(super) lender: Role,
    pub(super) holder: Role,
    pub(super) mode: LoanMode,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum CallReturn {
    /// Source Unit; actual machine restores these exact lender tokens in
    /// original formal order RAX, then RDX (pair), not Unit zero.
    UnitLoans(Vec<LoanTransfer>),
    Copy(Role),
    Owner {
        destination: Role,
        origin: OwnerOrigin,
        transferred_actual: Option<Role>,
    },
}
#[derive(Clone, Debug)]
pub(super) struct Call<'p> {
    pub(super) callee: usize,
    pub(super) bindings: Vec<Binding<'p>>,
    pub(super) returned: CallReturn,
}

/// These are exact complete typed transactions, not individual byte calls
/// that can be reordered without preserving atomicity or initialization.
#[derive(Clone, Debug)]
pub(super) enum Operation<'p> {
    Copy {
        dest: Role,
        value: CopyValue<'p>,
    },
    Project {
        source: Role,
        field: usize,
        dest: Role,
        bytes: Range<u64>,
    },
    Empty {
        owner: Role,
    },
    /// Query actual capacity in whole bytes; require exact stride geometry.
    /// No-op succeeds with no allocator response. Positive growth preserves
    /// owner identity/initialized bytes, denial preserves complete old state.
    Reserve {
        owner: Access,
        requested_elements: u64,
        requested_bytes: u64,
        success: Role,
    },
    /// Stage the entire typed encoded element before writing; check complete
    /// stride fits unused capacity, then commit all bytes or none. No grow.
    Push {
        owner: Access,
        value: CopyValue<'p>,
        success: Role,
    },
    /// Require requested entire byte interval inside actual initialized
    /// prefix, decode exact nominal shape (including bool and signed bits).
    Read {
        owner: Access,
        element: u64,
        bytes: Range<u64>,
        dest: Role,
    },
    /// Return logical element count from exact initialized-byte/stride ratio.
    Length {
        owner: Access,
        dest: Role,
    },
    /// Both exact distinct UTF-8 owners are initially valid. Capture actual
    /// source extent, enforce total byte cap, at most one conditional grow,
    /// commit complete append or no mutation to either owner on failure.
    TextAppend {
        dst: Access,
        src: Access,
        success: Role,
    },
    /// Same descriptor identity and all initialized bytes; `IntoBytes`
    /// changes flavor only, never copies/reallocates/releases an owner.
    Move {
        source: Role,
        dest: Role,
        reclassify: bool,
    },
    Drop {
        owner: Role,
    },
    Call(Call<'p>),
}
#[derive(Debug)]
pub(super) struct Instruction<'p> {
    pub(super) ordinal: usize,
    pub(super) source: &'p Op,
    pub(super) byte: &'p ComposedByteInstruction,
    pub(super) operation: Operation<'p>,
    pub(super) markers: Vec<Marker>,
}
#[derive(Clone, Debug)]
pub(super) enum ReturnValue<'p> {
    Unit,
    Copy(CopyValue<'p>),
    Owner { role: Role, origin: OwnerOrigin },
}
#[derive(Clone, Debug)]
pub(super) struct Close<'p> {
    pub(super) value: ReturnValue<'p>,
    pub(super) end_loans: Vec<Role>,
    pub(super) require_vacant: Vec<Role>,
    pub(super) clear_return: Option<Role>,
}
#[derive(Clone, Debug)]
pub(super) enum Terminator<'p> {
    Jump(usize),
    Branch {
        condition: CopyValue<'p>,
        yes: usize,
        no: usize,
    },
    /// Some only after exact complete last element staged/recovered then
    /// shrinking by one stride; None leaves owner and destination unchanged.
    Pop {
        owner: Access,
        dest: Role,
        some: usize,
        none: usize,
    },
    /// None when index not within actual initialized prefix (including
    /// checked byte extent overflow/outside profile). Some stages complete
    /// new value BEFORE reading old bytes and replacing; returns old value.
    Replace {
        owner: Access,
        index: u64,
        bytes: Option<Range<u64>>,
        value: CopyValue<'p>,
        dest: Role,
        some: usize,
        none: usize,
    },
    /// Validate precisely the full initialized byte prefix (never spare
    /// capacity). Consume source owner exactly once; exactly one branch gets
    /// same descriptor, capacity, bytes, identity, with only Ok reclassified.
    FromUtf8 {
        source: Role,
        ok_dest: Role,
        err_dest: Role,
        ok: usize,
        err: usize,
    },
    Close(Close<'p>),
}
#[derive(Debug)]
pub(super) struct Block<'p> {
    pub(super) id: usize,
    pub(super) instructions: Vec<Instruction<'p>>,
    pub(super) source_exit: &'p Exit,
    pub(super) byte_exit: &'p ComposedByteExit,
    pub(super) exit: Terminator<'p>,
    pub(super) emit: bool,
    pub(super) exit_markers: Vec<Marker>,
}
/// Whole-value banks required by future actual emission. These obligations
/// are intentionally not confused with the adapter's small register-call
/// scratch bank. New/source stage and old/read stage must be disjoint even
/// when both carry the same nominal value width or overlap a heap owner.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct StageRequirements {
    pub(super) new_bytes: u64,
    pub(super) old_bytes: u64,
}
fn stage_requirements(blocks: &[Block<'_>]) -> StageRequirements {
    let mut stage = StageRequirements::default();
    for block in blocks.iter().filter(|b| b.emit) {
        for i in &block.instructions {
            match &i.operation {
                Operation::Copy { value, .. } | Operation::Push { value, .. } => {
                    stage.new_bytes = stage.new_bytes.max(value.shape.stride)
                }
                Operation::Project { dest, .. } => {
                    stage.new_bytes = stage.new_bytes.max(dest.shape.stride)
                }
                Operation::Read { dest, .. } => {
                    stage.old_bytes = stage.old_bytes.max(dest.shape.stride)
                }
                _ => {}
            }
        }
        match &block.exit {
            Terminator::Pop { dest, .. } => {
                stage.old_bytes = stage.old_bytes.max(dest.shape.stride)
            }
            Terminator::Replace {
                value,
                dest,
                bytes: Some(_),
                ..
            } => {
                stage.new_bytes = stage.new_bytes.max(value.shape.stride);
                stage.old_bytes = stage.old_bytes.max(dest.shape.stride);
            }
            Terminator::Branch { condition, .. } => {
                stage.new_bytes = stage.new_bytes.max(condition.shape.stride)
            }
            Terminator::Close(Close {
                value: ReturnValue::Copy(v),
                ..
            }) => stage.new_bytes = stage.new_bytes.max(v.shape.stride),
            _ => {}
        }
    }
    stage
}
#[derive(Debug)]
pub(super) struct Frame<'p> {
    pub(super) id: usize,
    pub(super) original: &'p SequenceFunction,
    pub(super) byte: &'p ComposedByteFrame,
    pub(super) roles: Vec<Role>,
    pub(super) params: Vec<Role>,
    /// Physically zero only owner/holder token cells. Copy active bytes
    /// must remain unwritten until an actual source assignment.
    pub(super) zero_resources: Vec<MachineRole>,
    pub(super) entry_markers: Vec<Marker>,
    pub(super) emission_order: Vec<usize>,
    pub(super) stages: StageRequirements,
    pub(super) blocks: Vec<Block<'p>>,
}
#[derive(Debug)]
pub(super) struct TypedResourcePlan<'p, 'a> {
    pub(super) abi: &'p TypedResourceAbi<'a>,
    pub(super) source: &'p VerifiedSequenceModule,
    pub(super) frames: Vec<Frame<'p>>,
}

struct Planner<'p, 'a> {
    abi: &'p TypedResourceAbi<'a>,
    module: &'p ir::SequenceModule,
    shapes: Vec<Shape>,
}
impl<'p, 'a> Planner<'p, 'a> {
    fn shape(&self, id: ShapeId) -> Result<Shape, String> {
        self.shapes
            .get(id)
            .copied()
            .ok_or_else(|| error("shape ID absent"))
    }
    fn role(&self, function: usize, local: usize) -> Result<Role, String> {
        let source = *self
            .module
            .functions
            .get(function)
            .and_then(|f| f.locals.get(local))
            .ok_or_else(|| error("original source role absent"))?;
        let shape = self.shape(source.kind.shape())?;
        // Profile geometry was independently checked by the sealed adapter;
        // verify original local identity without substituting a similar role.
        let machine = self
            .abi
            .frame(function)
            .ok_or_else(|| error("selected frame absent"))?
            .role(local)?;
        let width = if matches!(source.kind, LocalKind::Value(_)) {
            shape.stride
        } else {
            8
        };
        if machine.local != local
            || machine.source != source
            || u64::from(machine.width) != width
            || machine.reserved != machine.width.div_ceil(8) * 8
        {
            return Err(error("observer role layout differs from source"));
        }
        Ok(Role {
            local,
            source,
            shape,
            machine,
        })
    }
    fn access(
        &self,
        function: usize,
        local: usize,
        flavor: OwnerFlavor,
        write: bool,
    ) -> Result<Access, String> {
        let role = self.role(function, local)?;
        let storage = role
            .source
            .kind
            .storage_type()
            .ok_or_else(|| error("resource operation uses copy local"))?;
        if storage.flavor != flavor || storage.shape != role.shape.id {
            return Err(error("resource role flavor/shape differs"));
        }
        let loan = role.source.kind.loan().map(|(mode, _)| mode);
        if write && (loan == Some(LoanMode::Shared) || (loan.is_none() && !role.source.mutable)) {
            return Err(error("resource write lacks exact mutable/exclusive role"));
        }
        if loan.is_some() && flavor != OwnerFlavor::Vector {
            return Err(error("borrowed text not supported"));
        }
        Ok(Access {
            role,
            storage,
            loan,
        })
    }
    fn owner(&self, function: usize, local: usize) -> Result<Role, String> {
        let r = self.role(function, local)?;
        r.owner()
            .ok_or_else(|| error("unique owning role required"))?;
        Ok(r)
    }
    fn scalar(&self, role: Role, ty: &Ty) -> Result<Role, String> {
        role.copy()?;
        if self.module.shapes.get(role.shape.id) != Some(ty) {
            return Err(error("scalar role declared type differs"));
        }
        Ok(role)
    }
    fn operand(
        &self,
        function: usize,
        source: &'p Operand,
        byte: &ByteSequenceOperand,
    ) -> Result<CopyValue<'p>, String> {
        let (shape, bytes) = match (source, byte) {
            (Operand::Local(local), ByteSequenceOperand::Local(actual)) if local == actual => {
                let role = self.role(function, *local)?.copy()?;
                (role.shape, CopySource::Local(role))
            }
            (Operand::Literal { shape, value }, ByteSequenceOperand::Literal(packed))
                if *shape == packed.shape =>
            {
                let shape = self.shape(*shape)?;
                let layout = self
                    .abi
                    .layout(shape.id)
                    .ok_or_else(|| error("packed operand layout absent"))?;
                if layout.encode_copy_bytes(value).as_ref() != Some(&packed.bytes)
                    || layout.decode_copy_bytes(&packed.bytes).as_ref() != Some(value)
                    || packed.bytes.len() as u64 != shape.stride
                {
                    return Err(error("packed original nominal literal differs"));
                }
                (shape, CopySource::Literal(packed.bytes.clone()))
            }
            _ => return Err(error("prepared byte operand differs from exact original")),
        };
        Ok(CopyValue {
            original: source,
            shape,
            bytes,
        })
    }
    fn literal_u64(
        &self,
        function: usize,
        original: &'p Operand,
        byte: &ByteSequenceOperand,
    ) -> Result<u64, String> {
        let value = self.operand(function, original, byte)?;
        let Operand::Literal {
            value: Value::U64(n),
            ..
        } = original
        else {
            return Err(error(
                "observer-backed profile needs original literal count",
            ));
        };
        if self.module.shapes.get(value.shape.id) != Some(&Ty::U64) {
            return Err(error("count shape is not U64"));
        }
        Ok(*n)
    }
    fn copy_binding(
        &self,
        caller: usize,
        callee: usize,
        position: usize,
        actual: &'p Operand,
        packed: &ByteSequenceOperand,
    ) -> Result<Binding<'p>, String> {
        let param = *self.module.functions[callee]
            .params
            .get(position)
            .ok_or_else(|| error("missing exact formal"))?;
        let formal = self.role(callee, param)?.copy()?;
        let actual = self.operand(caller, actual, packed)?;
        if formal.shape != actual.shape {
            return Err(error("copy formal shape differs from original actual"));
        }
        Ok(Binding::Copy {
            position,
            actual,
            formal,
        })
    }
    fn take_binding(
        &self,
        caller: usize,
        callee: usize,
        position: usize,
        actual: usize,
    ) -> Result<Binding<'p>, String> {
        let param = *self.module.functions[callee]
            .params
            .get(position)
            .ok_or_else(|| error("missing exact Take formal"))?;
        let formal = self.owner(callee, param)?;
        let actual = self.owner(caller, actual)?;
        if formal.owner() != actual.owner() {
            return Err(error("Take changes exact nominal shape/flavor"));
        }
        Ok(Binding::Take {
            position,
            actual,
            formal,
        })
    }
    fn loan_binding(
        &self,
        caller: usize,
        callee: usize,
        position: usize,
        actual: usize,
        mode: LoanMode,
    ) -> Result<Binding<'p>, String> {
        let param = *self.module.functions[callee]
            .params
            .get(position)
            .ok_or_else(|| error("missing loan formal"))?;
        let formal = self.role(callee, param)?;
        let actual = self.owner(caller, actual)?;
        if formal.source.kind.loan() != Some((mode, actual.shape.id))
            || formal.source.mutable
            || actual.owner() != Some(OwnerType::vector(actual.shape.id))
            || (mode == LoanMode::Exclusive && !actual.source.mutable)
        {
            return Err(error("loan actual/formal nominal role differs"));
        }
        Ok(match mode {
            LoanMode::Shared => Binding::Share {
                position,
                actual,
                formal,
            },
            LoanMode::Exclusive => Binding::Mut {
                position,
                actual,
                formal,
            },
        })
    }
    fn call(
        &self,
        function: usize,
        callee: usize,
        args: &'p [CallArg],
        dest: CallDest,
        byte: &ComposedByteInstruction,
    ) -> Result<Call<'p>, String> {
        let target = self
            .module
            .functions
            .get(callee)
            .ok_or_else(|| error("callee source absent"))?;
        if args.len() != target.params.len() {
            return Err(error("call original arity differs"));
        }
        let mut bindings = Vec::new();
        match byte {
            ComposedByteInstruction::OwnerCall {
                callee: actual,
                take,
                dest: packed,
            } if *actual == callee && dest == CallDest::Owner(*packed) => match (args, *take) {
                ([], None) => {}
                ([CallArg::Take(id)], Some(actual)) if *id == actual => {
                    bindings.push(self.take_binding(function, callee, 0, *id)?)
                }
                _ => return Err(error("owner call prepared bindings differ")),
            },
            ComposedByteInstruction::ScopedCall {
                callee: actual,
                args: packed,
                dest: target_dest,
            } if *actual == callee && *target_dest == dest && packed.len() == args.len() => {
                for (i, (a, b)) in args.iter().zip(packed).enumerate() {
                    bindings.push(match (a, b) {
                        (CallArg::Copy(a), ScopedByteCallArg::Copy(b)) => {
                            self.copy_binding(function, callee, i, a, b)?
                        }
                        (CallArg::Take(a), ScopedByteCallArg::Take(b)) if a == b => {
                            self.take_binding(function, callee, i, *a)?
                        }
                        (CallArg::Share(a), ScopedByteCallArg::Share(b)) if a == b => {
                            self.loan_binding(function, callee, i, *a, LoanMode::Shared)?
                        }
                        (CallArg::Mut(a), ScopedByteCallArg::Mut(b)) if a == b => {
                            self.loan_binding(function, callee, i, *a, LoanMode::Exclusive)?
                        }
                        _ => return Err(error("scoped call original binding differs")),
                    });
                }
            }
            _ => return Err(error("call not in selected prepared profile")),
        }
        let mut owners: BTreeMap<usize, bool> = BTreeMap::new();
        for (index, b) in bindings.iter().enumerate() {
            let (position, formal) = match b {
                Binding::Copy {
                    position, formal, ..
                }
                | Binding::Take {
                    position, formal, ..
                }
                | Binding::Share {
                    position, formal, ..
                }
                | Binding::Mut {
                    position, formal, ..
                } => (*position, *formal),
            };
            if position != index || target.params.get(position) != Some(&formal.local) {
                return Err(error("ordered exact original call formal differs"));
            }
            let (actual, shared) = match b {
                Binding::Copy { .. } => continue,
                Binding::Take { actual, .. } | Binding::Mut { actual, .. } => (*actual, false),
                Binding::Share { actual, .. } => (*actual, true),
            };
            if owners
                .get(&actual.local)
                .is_some_and(|prev| !*prev || !shared)
            {
                return Err(error("exclusive/Take actual alias"));
            }
            owners.insert(actual.local, shared);
        }
        let returned = match (dest, target.result, &target.returns) {
            (CallDest::Unit, FunctionResult::Unit, ReturnRelation::Unit) => {
                let typed = self
                    .abi
                    .frame(callee)
                    .ok_or_else(|| error("callee ABI absent"))?
                    .abi();
                let TypedAbi::LoanTokens(formals) = typed else {
                    return Err(error(
                        "source Unit requires exact hidden loan return packet",
                    ));
                };
                let mut loans = Vec::new();
                for (b, formal) in bindings.iter().zip(formals) {
                    let (position, lender, holder, mode) = match b {
                        Binding::Share {
                            position,
                            actual,
                            formal,
                        } => (*position, *actual, *formal, LoanMode::Shared),
                        Binding::Mut {
                            position,
                            actual,
                            formal,
                        } => (*position, *actual, *formal, LoanMode::Exclusive),
                        _ => {
                            return Err(error(
                                "selected loan ABI requires exact lender-only packet",
                            ));
                        }
                    };
                    if position != loans.len()
                        || holder.local != formal.local
                        || holder.shape.id != formal.shape
                        || mode != formal.mode
                    {
                        return Err(error("machine loan return order differs"));
                    }
                    loans.push(LoanTransfer {
                        position,
                        lender,
                        holder,
                        mode,
                    });
                }
                if loans.len() != formals.len() || loans.len() != bindings.len() {
                    return Err(error("loan packet arity differs"));
                }
                CallReturn::UnitLoans(loans)
            }
            (CallDest::Copy(local), FunctionResult::Copy(shape), ReturnRelation::Copy(_)) => {
                let dest = self.role(function, local)?.copy()?;
                if dest.shape.id != shape {
                    return Err(error("copy return shape differs"));
                }
                CallReturn::Copy(dest)
            }
            (CallDest::Owner(local), FunctionResult::Owner(owner), ReturnRelation::Owner(rel)) => {
                let destination = self.owner(function, local)?;
                if destination.owner() != Some(owner) {
                    return Err(error("owner result nominal shape/flavor differs"));
                }
                let transferred_actual = match rel.origin {
                    OwnerOrigin::Fresh => None,
                    OwnerOrigin::TransferParam(param) => Some(
                        bindings
                            .iter()
                            .find_map(|b| match b {
                                Binding::Take { actual, formal, .. } if formal.local == param => {
                                    Some(*actual)
                                }
                                _ => None,
                            })
                            .ok_or_else(|| error("transferred result lacks exact Take witness"))?,
                    ),
                };
                CallReturn::Owner {
                    destination,
                    origin: rel.origin,
                    transferred_actual,
                }
            }
            _ => return Err(error("call result mode differs from source relation")),
        };
        Ok(Call {
            callee,
            bindings,
            returned,
        })
    }

    fn operation(
        &self,
        function: usize,
        source: &'p Op,
        byte: &'p ComposedByteInstruction,
    ) -> Result<Operation<'p>, String> {
        use ComposedByteInstruction as C;
        Ok(match (source, byte) {
            (Op::Copy { dest, value }, C::Local(BOp::Copy { dest: d, value: v })) if dest == d => {
                let dest = self.role(function, *dest)?.copy()?;
                let value = self.operand(function, value, v)?;
                if dest.shape != value.shape {
                    return Err(error("copy nominal shape differs"));
                }
                Operation::Copy { dest, value }
            }
            (
                Op::Project {
                    source,
                    field,
                    dest,
                },
                C::Local(BOp::Project {
                    source: s,
                    field: f,
                    dest: d,
                    start,
                    end,
                }),
            ) if source == s && field == f && dest == d => {
                let source = self.role(function, *source)?.copy()?;
                let dest = self.role(function, *dest)?.copy()?;
                let layout = self
                    .abi
                    .layout(source.shape.id)
                    .ok_or_else(|| error("record layout absent"))?;
                let leaf = layout
                    .leaves()
                    .get(*field)
                    .filter(|leaf| leaf.field() == Some(*field))
                    .ok_or_else(|| error("original nominal record field absent"))?;
                if self.module.shapes.get(dest.shape.id) != Some(leaf.ty())
                    || leaf.offset() != *start as u64
                    || leaf.offset().checked_add(leaf.width()) != Some(*end as u64)
                    || dest.shape.stride != leaf.width()
                    || *end as u64 > source.shape.stride
                {
                    return Err(error("record field byte range differs"));
                }
                Operation::Project {
                    source,
                    field: *field,
                    dest,
                    bytes: *start as u64..*end as u64,
                }
            }
            (Op::Empty { owner }, C::Local(BOp::Empty { owner: o })) if owner == o => {
                let owner = self.owner(function, *owner)?;
                if owner
                    .owner()
                    .is_none_or(|o| o.flavor != OwnerFlavor::Vector)
                {
                    return Err(error("empty requires raw vector owner"));
                }
                Operation::Empty { owner }
            }
            (
                Op::ReserveTo {
                    owner,
                    target,
                    success,
                },
                C::Local(BOp::Reserve {
                    owner: o,
                    target: t,
                    success: s,
                }),
            ) if owner == o && success == s => {
                let owner = self.access(function, *owner, OwnerFlavor::Vector, true)?;
                let requested_elements = self.literal_u64(function, target, t)?;
                let requested_bytes = owner
                    .role
                    .shape
                    .byte_count(requested_elements)
                    .ok_or_else(|| error("reserve extent exceeds selected typed machine shape"))?;
                Operation::Reserve {
                    owner,
                    requested_elements,
                    requested_bytes,
                    success: self.scalar(self.role(function, *success)?, &Ty::Bool)?,
                }
            }
            (
                Op::Push {
                    owner,
                    value,
                    success,
                },
                C::Local(BOp::Push {
                    owner: o,
                    value: v,
                    success: s,
                }),
            ) if owner == o && success == s => {
                let owner = self.access(function, *owner, OwnerFlavor::Vector, true)?;
                let value = self.operand(function, value, v)?;
                if value.shape != owner.role.shape {
                    return Err(error("push exact complete element shape differs"));
                }
                Operation::Push {
                    owner,
                    value,
                    success: self.scalar(self.role(function, *success)?, &Ty::Bool)?,
                }
            }
            (
                Op::At { owner, index, dest },
                C::Local(BOp::At {
                    owner: o,
                    index: i,
                    dest: d,
                }),
            ) if owner == o && dest == d => {
                self.read(function, *owner, index, i, *dest, OwnerFlavor::Vector)?
            }
            (
                Op::TextAt { owner, index, dest },
                C::TextAt {
                    owner: o,
                    index: i,
                    dest: d,
                },
            ) if owner == o && dest == d => {
                self.read(function, *owner, index, i, *dest, OwnerFlavor::Utf8Text)?
            }
            (Op::Len { owner, dest }, C::Local(BOp::Len { owner: o, dest: d }))
                if owner == o && dest == d =>
            {
                Operation::Length {
                    owner: self.access(function, *owner, OwnerFlavor::Vector, false)?,
                    dest: self.scalar(self.role(function, *dest)?, &Ty::U64)?,
                }
            }
            (Op::TextLen { owner, dest }, C::TextLen { owner: o, dest: d })
                if owner == o && dest == d =>
            {
                Operation::Length {
                    owner: self.access(function, *owner, OwnerFlavor::Utf8Text, false)?,
                    dest: self.scalar(self.role(function, *dest)?, &Ty::U64)?,
                }
            }
            (
                Op::TextAppend { dst, src, success },
                C::TextAppend {
                    dst: d,
                    src: s,
                    success: r,
                },
            ) if dst == d && src == s && success == r && dst != src => {
                let dst = self.access(function, *dst, OwnerFlavor::Utf8Text, true)?;
                let src = self.access(function, *src, OwnerFlavor::Utf8Text, false)?;
                if dst.role.shape != src.role.shape
                    || self.module.shapes.get(dst.role.shape.id) != Some(&Ty::U8)
                {
                    return Err(error("append not exact UTF-8 byte owners"));
                }
                Operation::TextAppend {
                    dst,
                    src,
                    success: self.scalar(self.role(function, *success)?, &Ty::Bool)?,
                }
            }
            (Op::Move { source, dest }, C::Local(BOp::Move { source: s, dest: d }))
                if source == s && dest == d =>
            {
                self.move_owner(function, *source, *dest, false, OwnerFlavor::Vector)?
            }
            (Op::Move { source, dest }, C::TextMove { source: s, dest: d })
                if source == s && dest == d =>
            {
                self.move_owner(function, *source, *dest, false, OwnerFlavor::Utf8Text)?
            }
            (Op::IntoBytes { source, dest }, C::IntoBytes { source: s, dest: d })
                if source == s && dest == d =>
            {
                self.move_owner(function, *source, *dest, true, OwnerFlavor::Utf8Text)?
            }
            (Op::Drop { owner }, C::Local(BOp::Drop { owner: o })) if owner == o => {
                let owner = self.owner(function, *owner)?;
                if owner
                    .owner()
                    .is_none_or(|o| o.flavor != OwnerFlavor::Vector)
                {
                    return Err(error("drop vector role differs"));
                }
                Operation::Drop { owner }
            }
            (Op::Drop { owner }, C::TextDrop { owner: o }) if owner == o => {
                let owner = self.owner(function, *owner)?;
                if owner
                    .owner()
                    .is_none_or(|o| o.flavor != OwnerFlavor::Utf8Text)
                {
                    return Err(error("drop text role differs"));
                }
                Operation::Drop { owner }
            }
            (Op::Call { callee, args, dest }, _) => {
                Operation::Call(self.call(function, *callee, args, *dest, byte)?)
            }
            _ => {
                return Err(error(
                    "prepared typed byte instruction differs from original source",
                ));
            }
        })
    }
    fn read(
        &self,
        function: usize,
        owner: usize,
        index: &'p Operand,
        packed: &ByteSequenceOperand,
        dest: usize,
        flavor: OwnerFlavor,
    ) -> Result<Operation<'p>, String> {
        let owner = self.access(function, owner, flavor, false)?;
        let element = self.literal_u64(function, index, packed)?;
        let bytes = owner
            .role
            .shape
            .element(element)
            .ok_or_else(|| error("read extent out of exact selected profile"))?;
        let dest = self.role(function, dest)?.copy()?;
        if dest.shape != owner.role.shape {
            return Err(error("read destination nominal element differs"));
        }
        Ok(Operation::Read {
            owner,
            element,
            bytes,
            dest,
        })
    }
    fn move_owner(
        &self,
        function: usize,
        source: usize,
        dest: usize,
        reclassify: bool,
        flavor: OwnerFlavor,
    ) -> Result<Operation<'p>, String> {
        let source = self.owner(function, source)?;
        let dest = self.owner(function, dest)?;
        let dst_flavor = if reclassify {
            OwnerFlavor::Vector
        } else {
            flavor
        };
        if source.local == dest.local
            || source.shape != dest.shape
            || source.owner()
                != Some(OwnerType {
                    shape: source.shape.id,
                    flavor,
                })
            || dest.owner()
                != Some(OwnerType {
                    shape: source.shape.id,
                    flavor: dst_flavor,
                })
            || (reclassify && self.module.shapes.get(source.shape.id) != Some(&Ty::U8))
        {
            return Err(error(
                "ownership transition changes nominal shape or invalid flavor",
            ));
        }
        Ok(Operation::Move {
            source,
            dest,
            reclassify,
        })
    }
    fn close(&self, function: usize, value: ReturnValue<'p>) -> Result<Terminator<'p>, String> {
        let f = &self.module.functions[function];
        let clear_return = match value {
            ReturnValue::Owner { role, .. } => Some(role),
            _ => None,
        };
        let mut end_loans = Vec::new();
        let mut require_vacant = Vec::new();
        for id in 0..f.locals.len() {
            let role = self.role(function, id)?;
            match role.source.kind {
                LocalKind::Owner(_) if Some(role) != clear_return => require_vacant.push(role),
                LocalKind::Shared(_) | LocalKind::Exclusive(_) if !f.params.contains(&id) => {
                    return Err(error("nonformal loan at close"));
                }
                _ => {}
            }
        }
        for &id in &f.params {
            let role = self.role(function, id)?;
            if role.source.kind.loan().is_some() {
                end_loans.push(role);
            }
        }
        let machine = self
            .abi
            .frame(function)
            .ok_or_else(|| error("close ABI absent"))?
            .abi();
        match (&value, machine) {
            (ReturnValue::Unit, TypedAbi::LoanTokens(formals)) => {
                if formals.len() != end_loans.len()
                    || formals.iter().zip(&end_loans).any(|(f, r)| {
                        f.local != r.local
                            || f.shape != r.shape.id
                            || r.source.kind.loan() != Some((f.mode, f.shape))
                    })
                {
                    return Err(error(
                        "hidden loan return packet differs from exact formals",
                    ));
                }
            }
            (ReturnValue::Copy(v), TypedAbi::EntryU8)
                if self.module.shapes.get(v.shape.id) == Some(&Ty::U8) && end_loans.is_empty() => {}
            (
                ReturnValue::Owner { role, origin },
                TypedAbi::Owner {
                    owner,
                    take,
                    returned,
                },
            ) if role.owner() == Some(*owner)
                && role.local == *returned
                && end_loans.is_empty()
                && *take
                    == match origin {
                        OwnerOrigin::Fresh => None,
                        OwnerOrigin::TransferParam(param) => Some(*param),
                    } => {}
            _ => return Err(error("source close result differs from machine ABI")),
        }
        Ok(Terminator::Close(Close {
            value,
            end_loans,
            require_vacant,
            clear_return,
        }))
    }
    fn exit(
        &self,
        function: usize,
        source: &'p Exit,
        byte: &'p ComposedByteExit,
    ) -> Result<Terminator<'p>, String> {
        use ComposedByteExit as C;
        let f = &self.module.functions[function];
        Ok(match (source, byte) {
            (Exit::Goto(to), C::Goto(actual)) if to == actual => Terminator::Jump(*to),
            (
                Exit::Branch {
                    condition,
                    then_block,
                    else_block,
                },
                C::Branch {
                    condition: c,
                    then_block: t,
                    else_block: e,
                },
            ) if then_block == t && else_block == e => {
                let condition = self.operand(function, condition, c)?;
                if self.module.shapes.get(condition.shape.id) != Some(&Ty::Bool) {
                    return Err(error("branch condition not exact bool"));
                }
                Terminator::Branch {
                    condition,
                    yes: *t,
                    no: *e,
                }
            }
            (
                Exit::TryPop {
                    owner,
                    dest,
                    some_block,
                    none_block,
                },
                C::Mutation(ByteMutationExit::TryPop {
                    owner: o,
                    dest: d,
                    some_block: s,
                    none_block: n,
                }),
            ) if owner == o && dest == d && some_block == s && none_block == n => {
                let owner = self.access(function, *owner, OwnerFlavor::Vector, true)?;
                let dest = self.role(function, *dest)?.copy()?;
                if dest.shape != owner.role.shape || owner.loan.is_some() {
                    return Err(error("Pop exact owned element shape differs"));
                }
                Terminator::Pop {
                    owner,
                    dest,
                    some: *s,
                    none: *n,
                }
            }
            (
                Exit::TryReplace {
                    owner,
                    index,
                    value,
                    dest,
                    some_block,
                    none_block,
                },
                C::Mutation(ByteMutationExit::TryReplace {
                    owner: o,
                    index: i,
                    value: v,
                    dest: d,
                    some_block: s,
                    none_block: n,
                }),
            ) if owner == o && dest == d && some_block == s && none_block == n => {
                let owner = self.access(function, *owner, OwnerFlavor::Vector, true)?;
                let dest = self.role(function, *dest)?.copy()?;
                let index = self.literal_u64(function, index, i)?;
                let value = self.operand(function, value, v)?;
                if owner.loan.is_some()
                    || dest.shape != owner.role.shape
                    || value.shape != owner.role.shape
                {
                    return Err(error("Replace exact owned element shape differs"));
                }
                Terminator::Replace {
                    owner,
                    index,
                    bytes: owner.role.shape.element(index),
                    value,
                    dest,
                    some: *s,
                    none: *n,
                }
            }
            (
                Exit::TryFromUtf8 {
                    source,
                    ok_dest,
                    err_dest,
                    ok_block,
                    err_block,
                },
                C::TryFromUtf8 {
                    source: s,
                    ok_dest: o,
                    err_dest: e,
                    ok_block: b,
                    err_block: n,
                },
            ) if source == s
                && ok_dest == o
                && err_dest == e
                && ok_block == b
                && err_block == n =>
            {
                let source = self.owner(function, *source)?;
                let ok_dest = self.owner(function, *ok_dest)?;
                let err_dest = self.owner(function, *err_dest)?;
                let shape = source.shape;
                if source.local == ok_dest.local
                    || source.local == err_dest.local
                    || ok_dest.local == err_dest.local
                    || ok_dest.shape != shape
                    || err_dest.shape != shape
                    || source.owner() != Some(OwnerType::vector(shape.id))
                    || err_dest.owner() != Some(OwnerType::vector(shape.id))
                    || ok_dest.owner() != Some(OwnerType::text(shape.id))
                    || self.module.shapes.get(shape.id) != Some(&Ty::U8)
                {
                    return Err(error("UTF8 exact owner flavor/nominal identity differs"));
                }
                Terminator::FromUtf8 {
                    source,
                    ok_dest,
                    err_dest,
                    ok: *b,
                    err: *n,
                }
            }
            (Exit::Return(None), C::ReturnUnit) if f.result == FunctionResult::Unit => {
                return self.close(function, ReturnValue::Unit);
            }
            (Exit::Return(Some(value)), C::ReturnScalar(packed)) => {
                let value = self.operand(function, value, packed)?;
                if f.result != FunctionResult::Copy(value.shape.id) {
                    return Err(error("copy return source nominal shape differs"));
                }
                return self.close(function, ReturnValue::Copy(value));
            }
            (Exit::ReturnOwner(local), C::ReturnOwner(actual)) if local == actual => {
                let role = self.owner(function, *local)?;
                let FunctionResult::Owner(owner) = f.result else {
                    return Err(error("wrong owner return mode"));
                };
                let ReturnRelation::Owner(rel) = &f.returns else {
                    return Err(error("missing original owner relation"));
                };
                if role.owner() != Some(owner) {
                    return Err(error("owner return flavor/shape differs"));
                }
                if let OwnerOrigin::TransferParam(param) = rel.origin
                    && (!f.params.contains(&param)
                        || self.role(function, param)?.owner() != Some(owner))
                {
                    return Err(error("transfer origin not exact owner formal"));
                }
                return self.close(
                    function,
                    ReturnValue::Owner {
                        role,
                        origin: rel.origin,
                    },
                );
            }
            _ => return Err(error("prepared typed exit differs from original source")),
        })
    }
}

fn live(state: &[bool], role: Role) -> Result<(), String> {
    if state.get(role.local) == Some(&true) {
        Ok(())
    } else {
        Err(error("operation needs initialized/live exact role"))
    }
}
fn vacant(state: &[bool], role: Role) -> Result<(), String> {
    if state.get(role.local) == Some(&false) {
        Ok(())
    } else {
        Err(error("operation needs fresh/vacant exact role"))
    }
}
fn set(state: &mut [bool], role: Role, live: bool) -> Result<(), String> {
    *state
        .get_mut(role.local)
        .ok_or_else(|| error("role outside frame state"))? = live;
    Ok(())
}
fn copy_read(state: &[bool], value: &CopyValue<'_>) -> Result<(), String> {
    match (value.original, &value.bytes) {
        (Operand::Local(local), CopySource::Local(role))
            if *local == role.local && role.shape == value.shape =>
        {
            live(state, *role)
        }
        (Operand::Literal { shape, .. }, CopySource::Literal(bytes))
            if *shape == value.shape.id && bytes.len() as u64 == value.shape.stride =>
        {
            Ok(())
        }
        _ => Err(error("copy flow lost exact source binding")),
    }
}
fn typed_flow(state: &mut [bool], operation: &Operation<'_>) -> Result<(), String> {
    match operation {
        Operation::Copy { dest, value } => {
            copy_read(state, value)?;
            set(state, *dest, true)
        }
        Operation::Project { source, dest, .. } => {
            live(state, *source)?;
            set(state, *dest, true)
        }
        Operation::Empty { owner } => {
            vacant(state, *owner)?;
            set(state, *owner, true)
        }
        Operation::Reserve { owner, success, .. } => {
            live(state, owner.role)?;
            set(state, *success, true)
        }
        Operation::Push {
            owner,
            value,
            success,
        } => {
            copy_read(state, value)?;
            live(state, owner.role)?;
            set(state, *success, true)
        }
        Operation::Read { owner, dest, .. } | Operation::Length { owner, dest } => {
            live(state, owner.role)?;
            set(state, *dest, true)
        }
        Operation::TextAppend { dst, src, success } => {
            live(state, dst.role)?;
            live(state, src.role)?;
            set(state, *success, true)
        }
        Operation::Move { source, dest, .. } => {
            live(state, *source)?;
            vacant(state, *dest)?;
            set(state, *source, false)?;
            set(state, *dest, true)
        }
        Operation::Drop { owner } => {
            live(state, *owner)?;
            set(state, *owner, false)
        }
        Operation::Call(call) => {
            // Evaluate all RHS values / tokens before taking any role. A
            // scoped loan suspends its actual for the whole child activation.
            // The machine lender slot is physically vacant while the
            // holder is live; this atomic source flow observes only before
            // and after exact restoration, not the suspended interval.
            for b in &call.bindings {
                match b {
                    Binding::Copy { actual, .. } => copy_read(state, actual)?,
                    Binding::Take { actual, .. }
                    | Binding::Share { actual, .. }
                    | Binding::Mut { actual, .. } => live(state, *actual)?,
                }
            }
            for b in &call.bindings {
                if let Binding::Take { actual, .. } = b {
                    set(state, *actual, false)?;
                }
            }
            for b in &call.bindings {
                if let Binding::Share { actual, .. } | Binding::Mut { actual, .. } = b {
                    live(state, *actual)?;
                }
            }
            match call.returned {
                CallReturn::UnitLoans(ref loans) => {
                    for loan in loans {
                        live(state, loan.lender)?;
                    }
                    Ok(())
                }
                CallReturn::Copy(dest) => set(state, dest, true),
                CallReturn::Owner { destination, .. } => {
                    vacant(state, destination)?;
                    set(state, destination, true)
                }
            }
        }
    }
}
fn flow_edges(
    frame: &Frame<'_>,
    block: &Block<'_>,
    mut state: Vec<bool>,
) -> Result<Vec<(usize, Vec<bool>)>, String> {
    for i in &block.instructions {
        typed_flow(&mut state, &i.operation)?;
    }
    Ok(match &block.exit {
        Terminator::Jump(to) => vec![(*to, state)],
        Terminator::Branch { condition, yes, no } => {
            copy_read(&state, condition)?;
            if yes == no {
                vec![(*yes, state)]
            } else {
                vec![(*yes, state.clone()), (*no, state)]
            }
        }
        Terminator::Pop {
            owner,
            dest,
            some,
            none,
        } => {
            live(&state, owner.role)?;
            vacant(&state, *dest)?;
            let mut good = state.clone();
            set(&mut good, *dest, true)?;
            vec![(*some, good), (*none, state)]
        }
        Terminator::Replace {
            owner,
            value,
            dest,
            some,
            none,
            ..
        } => {
            copy_read(&state, value)?;
            live(&state, owner.role)?;
            vacant(&state, *dest)?;
            let mut good = state.clone();
            set(&mut good, *dest, true)?;
            // Stored Some edge remains structurally modeled even if its
            // literal byte span cannot fit the selected machine profile.
            // The immutable machine emission schedule alone may omit it.
            vec![(*some, good), (*none, state)]
        }
        Terminator::FromUtf8 {
            source,
            ok_dest,
            err_dest,
            ok,
            err,
        } => {
            live(&state, *source)?;
            vacant(&state, *ok_dest)?;
            vacant(&state, *err_dest)?;
            set(&mut state, *source, false)?;
            let mut good = state.clone();
            set(&mut good, *ok_dest, true)?;
            set(&mut state, *err_dest, true)?;
            vec![(*ok, good), (*err, state)]
        }
        Terminator::Close(close) => {
            match &close.value {
                ReturnValue::Unit => {}
                ReturnValue::Copy(value) => copy_read(&state, value)?,
                ReturnValue::Owner { role, .. } => live(&state, *role)?,
            }
            for &role in &close.require_vacant {
                vacant(&state, role)?;
            }
            for &loan in &close.end_loans {
                live(&state, loan)?;
                set(&mut state, loan, false)?;
            }
            if let Some(role) = close.clear_return {
                set(&mut state, role, false)?;
            }
            for &role in &frame.roles {
                if !matches!(role.source.kind, LocalKind::Value(_)) {
                    vacant(&state, role)?;
                }
            }
            vec![]
        }
    })
}
fn validate_flow(frame: &Frame<'_>) -> Result<(), String> {
    // The byte plan has a validated structurally reachable DAG. It still
    // contains every source block, even those omitted later by the machine
    // observer. Check role flow separately from emitted schedule.
    let mut initial = vec![false; frame.roles.len()];
    for &param in &frame.params {
        vacant(&initial, param)?;
        set(&mut initial, param, true)?;
    }
    let mut incoming = BTreeMap::from([(frame.original.entry, initial)]);
    for &id in &frame.byte.schedule {
        let block = frame
            .blocks
            .get(id)
            .ok_or_else(|| error("byte schedule outside exact original blocks"))?;
        let state = incoming
            .remove(&id)
            .ok_or_else(|| error("missing exact prepared entry flow"))?;
        for (next, state) in flow_edges(frame, block, state)? {
            if next >= frame.blocks.len() {
                return Err(error("source flow outside frame"));
            }
            if let Some(previous) = incoming.get_mut(&next) {
                for &role in &frame.roles {
                    let id = role.local;
                    if matches!(role.source.kind, LocalKind::Value(_)) {
                        previous[id] &= state[id];
                    } else if previous[id] != state[id] {
                        return Err(error("ownership/loan role mismatch at source join"));
                    }
                }
            } else {
                incoming.insert(next, state);
            }
        }
    }
    if !incoming.is_empty() {
        return Err(error("typed source flow escaped prepared byte schedule"));
    }
    Ok(())
}

fn machine_sites(
    function: usize,
    block: usize,
    op: Option<usize>,
) -> Result<
    (
        rable_logic::ComposedMachineSite,
        rable_logic::TextMachineSite,
        rable_logic::ScopedLoanMachineSite,
    ),
    String,
> {
    let function = u16::try_from(function).map_err(|_| error("function ID overflow"))?;
    let block = u16::try_from(block).map_err(|_| error("block ID overflow"))?;
    let op = op
        .map(u16::try_from)
        .transpose()
        .map_err(|_| error("source ordinal overflow"))?;
    Ok((
        rable_logic::ComposedMachineSite {
            function,
            block,
            op,
        },
        rable_logic::TextMachineSite {
            function,
            block,
            op,
        },
        rable_logic::ScopedLoanMachineSite {
            function,
            block,
            op,
        },
    ))
}
fn machine_markers(
    geometry: &super::typed_resource_abi::TypedFrame<'_>,
    block: usize,
    op: Option<usize>,
) -> Vec<Marker> {
    geometry
        .markers()
        .iter()
        .copied()
        .filter(|m| usize::from(m.block) == block && m.op.map(usize::from) == op)
        .collect()
}
fn call_owner_fields(call: &Call<'_>) -> Result<(Option<u16>, u16), String> {
    let CallReturn::Owner {
        destination,
        origin,
        transferred_actual,
    } = call.returned
    else {
        return Err(error("selected owner-call ABI requires returned owner"));
    };
    if matches!(origin, OwnerOrigin::Fresh) != transferred_actual.is_none() {
        return Err(error("owner return origin mismatch"));
    }
    let take = transferred_actual
        .map(|r| u16::try_from(r.local))
        .transpose()
        .map_err(|_| error("Take role ID overflow"))?;
    Ok((
        take,
        u16::try_from(destination.local).map_err(|_| error("owner result ID overflow"))?,
    ))
}
fn bind_machine_operation(
    abi: &TypedResourceAbi<'_>,
    function: usize,
    block: usize,
    op: usize,
    operation: &Operation<'_>,
) -> Result<(), String> {
    let frame = abi
        .frame(function)
        .ok_or_else(|| error("machine frame absent"))?;
    let (typed, text, loan) = machine_sites(function, block, Some(op))?;
    let evidence = frame.evidence();
    match operation {
        Operation::Project {
            source,
            field,
            dest,
            bytes,
        } => {
            let layout = abi
                .layout(source.shape.id)
                .ok_or_else(|| error("record projection layout absent"))?;
            let leaf = layout
                .leaves()
                .get(*field)
                .filter(|leaf| leaf.field() == Some(*field))
                .ok_or_else(|| error("record projection field absent"))?;
            if bytes.start != leaf.offset()
                || bytes.end.checked_sub(bytes.start) != Some(leaf.width())
                || dest.shape.stride != leaf.width()
            {
                return Err(error("record projection exact stage extent differs"));
            }
        }
        Operation::Reserve {
            owner,
            requested_elements,
            requested_bytes,
            ..
        } => {
            if owner.role.shape.byte_count(*requested_elements) != Some(*requested_bytes) {
                return Err(error("reserve logical element/byte extent differs"));
            }
            let expected = match evidence {
                FrameEvidence::Vector(f) | FrameEvidence::Mutation(f) => {
                    f.reserve_byte_target(typed)
                }
                FrameEvidence::Text(f) | FrameEvidence::TextAppend(f) => {
                    f.reserve_byte_target(text)
                }
                FrameEvidence::Loan(f) => f.reserve_byte_target(loan),
                FrameEvidence::Pair(f) => f.reserve_byte_target(loan),
            };
            if expected != Some(*requested_bytes) {
                return Err(error(
                    "reserve byte target differs from selected machine site",
                ));
            }
        }
        Operation::Read {
            owner,
            element,
            bytes,
            ..
        } => {
            if owner.role.shape.element(*element).as_ref() != Some(bytes) {
                return Err(error("read logical element/byte extent differs"));
            }
            let expected = match evidence {
                FrameEvidence::Vector(f) | FrameEvidence::Mutation(f) => f.read_byte_range(typed),
                FrameEvidence::Text(f) | FrameEvidence::TextAppend(f) => f.read_byte_range(text),
                FrameEvidence::Loan(f) => f.read_byte_range(loan),
                FrameEvidence::Pair(f) => f.read_byte_range(loan),
            };
            if expected.as_ref() != Some(bytes) {
                return Err(error("read range differs from selected machine site"));
            }
        }
        Operation::TextAppend { dst, src, success } => {
            let TypedProfile::TextAppend(profile) = abi.profile() else {
                return Err(error("append needs exact append machine token"));
            };
            let witness = profile
                .append()
                .site(text)
                .ok_or_else(|| error("append machine site absent"))?;
            let role_equal = |r: Role, m: rable_logic::TextAppendRole| {
                usize::from(m.local) == r.local
                    && m.offset == r.machine.offset
                    && m.width == r.machine.width
            };
            if !role_equal(dst.role, witness.destination)
                || !role_equal(src.role, witness.source)
                || !role_equal(*success, witness.success)
                || usize::from(witness.byte_shape) != dst.role.shape.id
                || witness.max_initialized_bytes != MACHINE_BYTES
                || witness.success_reply != 0
                || witness.allocation_denial_reply != -7
            {
                return Err(error("append site role/reply identity differs"));
            }
        }
        Operation::Move {
            source,
            dest,
            reclassify: true,
        } => {
            let (FrameEvidence::Text(f) | FrameEvidence::TextAppend(f)) = evidence else {
                return Err(error("IntoBytes requires exact text profile"));
            };
            let expected = rable_logic::TextMachineConversion::IntoBytes {
                source: u16::try_from(source.local).map_err(|_| error("source ID overflow"))?,
                dest: u16::try_from(dest.local).map_err(|_| error("dest ID overflow"))?,
            };
            if f.conversion(text) != Some(expected) {
                return Err(error("IntoBytes exact conversion differs"));
            }
        }
        Operation::Call(call) => match evidence {
            FrameEvidence::Vector(f) | FrameEvidence::Mutation(f) => {
                let m = f
                    .call(typed)
                    .ok_or_else(|| error("owner call machine site absent"))?;
                let (take, dest) = call_owner_fields(call)?;
                if usize::from(m.callee) != call.callee || m.take != take || m.dest != dest {
                    return Err(error("owner call machine role identity differs"));
                }
            }
            FrameEvidence::Text(f) | FrameEvidence::TextAppend(f) => {
                let m = f
                    .call(text)
                    .ok_or_else(|| error("text call machine site absent"))?;
                let (take, dest) = call_owner_fields(call)?;
                if usize::from(m.callee) != call.callee || m.take != take || m.dest != dest {
                    return Err(error("text call machine role identity differs"));
                }
            }
            FrameEvidence::Loan(f) => {
                let m = f
                    .call(loan)
                    .ok_or_else(|| error("loan call machine site absent"))?;
                let CallReturn::UnitLoans(loans) = &call.returned else {
                    return Err(error("loan call lacks token return packet"));
                };
                let [r] = loans.as_slice() else {
                    return Err(error("single loan packet arity"));
                };
                if usize::from(m.callee) != call.callee
                    || usize::from(m.lender) != r.lender.local
                    || usize::from(m.holder) != r.holder.local
                    || usize::from(m.shape) != r.lender.shape.id
                    || m.mode != r.mode
                    || m.lender_offset != r.lender.machine.offset
                    || m.holder_offset != r.holder.machine.offset
                {
                    return Err(error("single loan machine packet differs"));
                }
            }
            FrameEvidence::Pair(f) => {
                let m = f
                    .call(loan)
                    .ok_or_else(|| error("pair call machine site absent"))?;
                let CallReturn::UnitLoans(loans) = &call.returned else {
                    return Err(error("pair call lacks token return packet"));
                };
                if usize::from(m.callee) != call.callee || loans.len() != m.loans.len() {
                    return Err(error("pair machine arity/callee differs"));
                }
                for (m, r) in m.loans.iter().zip(loans) {
                    if usize::from(m.lender) != r.lender.local
                        || m.lender_offset != r.lender.machine.offset
                        || usize::from(m.holder.local) != r.holder.local
                        || usize::from(m.holder.shape) != r.lender.shape.id
                        || m.holder.mode != r.mode
                        || m.holder.offset != r.holder.machine.offset
                    {
                        return Err(error("pair hidden loan packet order differs"));
                    }
                }
            }
        },
        _ => {}
    }
    Ok(())
}
fn bind_machine_exit(
    geometry: &super::typed_resource_abi::TypedFrame<'_>,
    function: usize,
    block: usize,
    exit: &Terminator<'_>,
) -> Result<(), String> {
    let (typed, text, _loan) = machine_sites(function, block, None)?;
    match exit {
        Terminator::Pop {
            owner,
            dest,
            some,
            none,
        }
        | Terminator::Replace {
            owner,
            dest,
            some,
            none,
            ..
        } => {
            let FrameEvidence::Mutation(f) = geometry.evidence() else {
                return Err(error("mutation exit needs exact mutation machine token"));
            };
            let m = f
                .mutation(typed)
                .ok_or_else(|| error("mutation machine site absent"))?;
            use rable_logic::TypedMutationExitOperation as M;
            let operation = match exit {
                Terminator::Pop { .. } => M::Pop,
                Terminator::Replace { index, bytes, .. } => M::Replace {
                    index: *index,
                    range: bytes.as_ref().map(|r| (r.start, r.end)),
                },
                _ => unreachable!(),
            };
            if usize::from(m.exit.block) != block
                || usize::from(m.exit.owner) != owner.role.local
                || usize::from(m.exit.dest) != dest.local
                || usize::from(m.exit.shape) != owner.role.shape.id
                || u64::from(m.exit.stride) != owner.role.shape.stride
                || usize::from(m.exit.some_block) != *some
                || usize::from(m.exit.none_block) != *none
                || m.exit.operation != operation
                || m.some_marker.is_some() != operation.some_possible()
            {
                return Err(error("mutation machine site/Some extent differs"));
            }
        }
        Terminator::FromUtf8 {
            source,
            ok_dest,
            err_dest,
            ok,
            err,
        } => {
            let (FrameEvidence::Text(f) | FrameEvidence::TextAppend(f)) = geometry.evidence()
            else {
                return Err(error("UTF8 requires exact text profile"));
            };
            let n = |id| u16::try_from(id).map_err(|_| error("conversion role ID overflow"));
            let conversion = rable_logic::TextMachineConversion::TryFromUtf8 {
                source: n(source.local)?,
                ok_dest: n(ok_dest.local)?,
                err_dest: n(err_dest.local)?,
                ok_block: n(*ok)?,
                err_block: n(*err)?,
            };
            let validator = f
                .utf8_validation(text)
                .ok_or_else(|| error("exact UTF8 validation site absent"))?;
            if f.conversion(text) != Some(conversion)
                || usize::from(validator.source) != source.local
                || validator.max_initialized_bytes != MACHINE_BYTES
                || validator.invalid_reply != 0
                || validator.valid_reply != 1
            {
                return Err(error("UTF8 machine validation/branch identity differs"));
            }
        }
        _ => {}
    }
    Ok(())
}
/// Separate source planner, accepting only the immutable adapter of an
/// existing prepared observer profile. It never acquires executable
/// authority, chooses another profile or builds an unproved shape layout.
pub(super) fn plan_typed_resource<'p, 'a>(
    abi: &'p TypedResourceAbi<'a>,
) -> Result<TypedResourcePlan<'p, 'a>, String> {
    let source = abi.verified_module();
    let module = source.module();
    let byte = abi.byte_frames();
    if module.functions.len() != byte.len() || abi.entry() != module.entry {
        return Err(error("prepared source/byte frame inventory differs"));
    }
    let mut shapes = Vec::new();
    for (id, ty) in module.shapes.iter().enumerate() {
        let layout = abi
            .layout(id)
            .ok_or_else(|| error("missing exact prepared shape"))?;
        if layout.ty() != ty
            || layout.stride() == 0
            || layout.stride() > MACHINE_BYTES
            || layout.element_capacity().checked_mul(layout.stride())
                != Some(layout.byte_capacity())
        {
            return Err(error("nominal layout extent differs"));
        }
        shapes.push(Shape {
            id,
            stride: layout.stride(),
            logical_capacity: layout.element_capacity(),
            layout_byte_capacity: layout.byte_capacity(),
            machine_element_capacity: layout
                .element_capacity()
                .min(MACHINE_BYTES / layout.stride()),
        });
    }
    let p = Planner {
        abi,
        module,
        shapes,
    };
    let mut frames = Vec::new();
    for (id, (original, byte)) in module.functions.iter().zip(byte).enumerate() {
        let geometry = abi
            .frame(id)
            .ok_or_else(|| error("missing selected machine frame"))?;
        if !std::ptr::eq(original, geometry.source())
            || !std::ptr::eq(byte, geometry.body())
            || original.entry != byte.entry
            || original.blocks.len() != byte.blocks.len()
        {
            return Err(error("selected geometry not exact original byte frame"));
        }
        let emission_order = geometry.emission_order().to_vec();
        let machine_set = emission_order.iter().copied().collect::<BTreeSet<_>>();
        let byte_set = byte.schedule.iter().copied().collect::<BTreeSet<_>>();
        if emission_order.first() != Some(&original.entry)
            || machine_set.len() != emission_order.len()
            || !machine_set.is_subset(&byte_set)
        {
            return Err(error(
                "machine schedule differs from exact prepared source extent",
            ));
        }
        let roles = (0..original.locals.len())
            .map(|local| p.role(id, local))
            .collect::<Result<Vec<_>, _>>()?;
        let params = original
            .params
            .iter()
            .map(|&local| p.role(id, local))
            .collect::<Result<Vec<_>, _>>()?;
        let mut blocks = Vec::new();
        for (block, (src, b)) in original.blocks.iter().zip(&byte.blocks).enumerate() {
            if src.ops.len() != b.instructions.len() {
                return Err(error("source/byte instruction count differs"));
            }
            let instructions = src
                .ops
                .iter()
                .zip(&b.instructions)
                .enumerate()
                .map(|(ordinal, (source, byte))| {
                    let operation = p.operation(id, source, byte)?;
                    bind_machine_operation(abi, id, block, ordinal, &operation)?;
                    Ok(Instruction {
                        ordinal,
                        source,
                        byte,
                        operation,
                        markers: machine_markers(geometry, block, Some(ordinal)),
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            let exit = p.exit(id, &src.exit, &b.exit)?;
            bind_machine_exit(geometry, id, block, &exit)?;
            blocks.push(Block {
                id: block,
                instructions,
                source_exit: &src.exit,
                byte_exit: &b.exit,
                exit,
                emit: machine_set.contains(&block),
                exit_markers: machine_markers(geometry, block, None)
                    .into_iter()
                    .filter(|m| !matches!(m.phase, Phase::Enter | Phase::LoanStart))
                    .collect(),
            });
        }
        let frame = Frame {
            id,
            original,
            byte,
            zero_resources: roles
                .iter()
                .filter(|r| !matches!(r.source.kind, LocalKind::Value(_)))
                .map(|r| r.machine)
                .collect(),
            entry_markers: machine_markers(geometry, original.entry, None)
                .into_iter()
                .filter(|m| matches!(m.phase, Phase::Enter | Phase::LoanStart))
                .collect(),
            roles,
            params,
            emission_order,
            stages: stage_requirements(&blocks),
            blocks,
        };
        validate_flow(&frame)?;
        frames.push(frame);
    }
    Ok(TypedResourcePlan {
        abi,
        source,
        frames,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::{
        prepare_composed_byte_graph, prepare_composed_mutation_graph,
        prepare_composed_mutation_machine_layout, prepare_composed_text_append_layout,
        prepare_composed_text_graph, prepare_composed_text_machine_layout,
        prepare_composed_typed_machine_layout, prepare_scoped_loan_byte_graph,
        prepare_scoped_loan_machine_layout, prepare_scoped_pair_machine_layout,
        verify_sequence_module,
    };

    fn verified(source: &str) -> VerifiedSequenceModule {
        let ast = rable_syntax::parse(source).unwrap();
        let m = ir::lower_module(&ast).unwrap();
        verify_sequence_module(&m).unwrap()
    }
    const VECTOR: &str =
        include_str!("../../../rable-logic/tests/fixtures/typed_sample_fresh_take_return.rb");
    const MUTATION: &str =
        include_str!("../../../rable-logic/tests/fixtures/composed_mixed_mutation.rb");
    const TEXT: &str = include_str!("../../../../examples/closed-typed-sequence/text-status.rb");
    const APPEND: &str = include_str!("../../tests/fixtures/o0_typed_append.rb");
    const LOAN: &str =
        include_str!("../../../../examples/closed-typed-sequence/scoped-loan-status.rb");
    const PAIR: &str = include_str!("../../tests/fixtures/o0_typed_pair.rb");
    fn original(plan: &TypedResourcePlan<'_, '_>) {
        assert!(std::ptr::eq(plan.source, plan.abi.verified_module()));
        for f in &plan.frames {
            let geom = plan.abi.frame(f.id).unwrap();
            assert!(std::ptr::eq(f.original, geom.source()));
            assert!(std::ptr::eq(f.byte, geom.body()));
            assert_eq!(f.emission_order, geom.emission_order());
            for r in &f.roles {
                assert_eq!(r.machine, geom.role(r.local).unwrap());
            }
            assert_eq!(
                f.zero_resources.len(),
                f.roles
                    .iter()
                    .filter(|r| !matches!(r.source.kind, LocalKind::Value(_)))
                    .count()
            );
            let mut markers = f.entry_markers.clone();
            for b in &f.blocks {
                assert_eq!(b.emit, f.emission_order.contains(&b.id));
                assert!(std::ptr::eq(b.source_exit, &f.original.blocks[b.id].exit));
                assert!(std::ptr::eq(b.byte_exit, &f.byte.blocks[b.id].exit));
                markers.extend(&b.exit_markers);
                for i in &b.instructions {
                    assert!(std::ptr::eq(
                        i.source,
                        &f.original.blocks[b.id].ops[i.ordinal]
                    ));
                    assert!(std::ptr::eq(
                        i.byte,
                        &f.byte.blocks[b.id].instructions[i.ordinal]
                    ));
                    markers.extend(&i.markers);
                }
            }
            markers.sort_unstable();
            let mut expected = geom.markers().to_vec();
            expected.sort_unstable();
            assert_eq!(markers, expected);
        }
    }
    #[test]
    fn vector_shape_packed_record_and_exact_take_return() {
        let verified = verified(VECTOR);
        let graph = prepare_composed_byte_graph(&verified).unwrap();
        let machine = prepare_composed_typed_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Vector(&machine)).unwrap();
        let plan = plan_typed_resource(&abi).unwrap();
        original(&plan);
        assert!(
            plan.frames
                .iter()
                .flat_map(|f| &f.blocks)
                .flat_map(|b| &b.instructions)
                .any(|i| matches!(
                    &i.operation,
                    Operation::Call(Call {
                        returned: CallReturn::Owner {
                            origin: OwnerOrigin::TransferParam(_),
                            transferred_actual: Some(_),
                            ..
                        },
                        ..
                    })
                ))
        );
        assert!(
            plan.frames
                .iter()
                .any(|f| f.stages.new_bytes >= 4 || f.stages.old_bytes >= 4)
        );
    }
    #[test]
    fn mutation_some_and_none_have_complete_disjoint_value_banks() {
        let verified = verified(MUTATION);
        let graph = prepare_composed_mutation_graph(&verified).unwrap();
        let machine = prepare_composed_mutation_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Mutation(&machine)).unwrap();
        let plan = plan_typed_resource(&abi).unwrap();
        original(&plan);
        let mut pop = false;
        let mut replace = false;
        for f in &plan.frames {
            for b in &f.blocks {
                match &b.exit {
                    Terminator::Pop { dest, .. } => {
                        assert!(f.stages.old_bytes >= dest.shape.stride || !b.emit);
                        pop = true;
                    }
                    Terminator::Replace {
                        value,
                        dest,
                        bytes: Some(_),
                        ..
                    } => {
                        assert!(
                            f.stages.new_bytes >= value.shape.stride
                                && f.stages.old_bytes >= dest.shape.stride
                                || !b.emit
                        );
                        replace = true;
                    }
                    _ => {}
                }
            }
        }
        assert!(pop && replace);
    }
    #[test]
    fn text_retag_and_append_keep_original_byte_owner_shape() {
        let verified_text = verified(TEXT);
        let text_graph = prepare_composed_text_graph(&verified_text).unwrap();
        let text_machine = prepare_composed_text_machine_layout(&text_graph).unwrap();
        let text_abi = TypedResourceAbi::new(TypedProfile::Text(&text_machine)).unwrap();
        let text = plan_typed_resource(&text_abi).unwrap();
        original(&text);
        assert!(
            text.frames
                .iter()
                .flat_map(|f| &f.blocks)
                .any(|b| matches!(b.exit, Terminator::FromUtf8 { .. }))
        );
        let verified_append = verified(APPEND);
        let append_graph = prepare_composed_text_graph(&verified_append).unwrap();
        let append_machine = prepare_composed_text_append_layout(&append_graph).unwrap();
        let append_abi = TypedResourceAbi::new(TypedProfile::TextAppend(&append_machine)).unwrap();
        let append = plan_typed_resource(&append_abi).unwrap();
        original(&append);
        assert!(append.frames.iter().flat_map(|f|&f.blocks).flat_map(|b|&b.instructions).any(|i|matches!(&i.operation,Operation::TextAppend{dst,src,..} if dst.role.local!=src.role.local&&dst.storage==src.storage&&dst.storage.flavor==OwnerFlavor::Utf8Text)));
    }
    #[test]
    fn single_and_pair_loan_hidden_tokens_exact_order_not_unit_zero() {
        let verified_loan = verified(LOAN);
        let loan_graph = prepare_scoped_loan_byte_graph(&verified_loan).unwrap();
        let loan_machine = prepare_scoped_loan_machine_layout(&loan_graph).unwrap();
        let loan_abi = TypedResourceAbi::new(TypedProfile::Loan(&loan_machine)).unwrap();
        let loan = plan_typed_resource(&loan_abi).unwrap();
        original(&loan);
        let verified_pair = verified(PAIR);
        let pair_graph = prepare_scoped_loan_byte_graph(&verified_pair).unwrap();
        let pair_machine = prepare_scoped_pair_machine_layout(&pair_graph).unwrap();
        let pair_abi = TypedResourceAbi::new(TypedProfile::Pair(&pair_machine)).unwrap();
        let pair = plan_typed_resource(&pair_abi).unwrap();
        original(&pair);
        for (plan, count) in [(&loan, 1), (&pair, 2)] {
            let mut calls = 0;
            let mut closes = 0;
            for f in &plan.frames {
                for b in &f.blocks {
                    if let Terminator::Close(Close {
                        value: ReturnValue::Unit,
                        end_loans,
                        ..
                    }) = &b.exit
                    {
                        assert_eq!(end_loans.len(), count);
                        assert_eq!(end_loans, &f.params);
                        closes += 1;
                    }
                    for i in &b.instructions {
                        if let Operation::Call(Call {
                            returned: CallReturn::UnitLoans(loans),
                            ..
                        }) = &i.operation
                        {
                            assert_eq!(loans.len(), count);
                            assert!(loans.iter().enumerate().all(|(i, l)| i == l.position));
                            calls += 1;
                        }
                    }
                }
            }
            assert!(calls > 0 && closes > 0);
        }
    }
    #[test]
    fn missing_drop_before_normal_exit_refused_by_role_flow() {
        let verified = verified(VECTOR);
        let graph = prepare_composed_byte_graph(&verified).unwrap();
        let machine = prepare_composed_typed_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Vector(&machine)).unwrap();
        let mut plan = plan_typed_resource(&abi).unwrap();
        let entry = &mut plan.frames[abi.entry()];
        for b in &mut entry.blocks {
            b.instructions
                .retain(|i| !matches!(i.operation, Operation::Drop { .. }));
        }
        assert!(validate_flow(entry).is_err());
    }
}
