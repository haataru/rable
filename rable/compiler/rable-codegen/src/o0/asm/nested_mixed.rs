//! Own O0 nested canonical mixed resource caller, only the exact existing
//! original three-frame resource proof and its three pure-call sites.
//! Retains global IDs, owner/Shared frame roles and exact result stores.
//! All local/runtime/pure calls are unlinked typed E8 placeholders; no
//! public route, object/link, external runtime or launch here.
use super::super::nested_mixed_lower::{NestedFrame, NestedMixedPlan, plan_nested};
use super::super::resource_abi::PrimitiveAbi;
use super::super::selected_companion::CompanionEmission;
use super::super::word_width::{Signedness, Width, WordKind};
use super::mixed::{BlockRange, InstructionRange};
use super::{AsmError, Assembler, Condition, FrameLayout, Label, Register, StackSlot};
use rable_logic::{ClosedResourcePrimitive as P, canonical_resource::VerifiedCanonicalResource};
use rable_mir::{
    BinOp,
    canonical_program::CallSite,
    resource_execution::{self as ex, CanonicalInstruction},
    resource_program as rp,
};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
fn err(reason: &str) -> String {
    format!("private own O0 nested mixed: {reason}")
}
fn asm<T>(result: Result<T, AsmError>) -> R<T> {
    result.map_err(|why| err(&why.to_string()))
}
const A: Register = Register::Rax;
const C: Register = Register::Rcx;
const D: Register = Register::Rdx;
const FIRST: Register = Register::Rdi;
const SECOND: Register = Register::Rsi;
fn word(ty: rp::ScalarType) -> WordKind {
    match ty {
        rp::ScalarType::U64 => WordKind::Integer {
            width: Width::W64,
            sign: Signedness::Unsigned,
        },
        rp::ScalarType::U8 => WordKind::Integer {
            width: Width::W8,
            sign: Signedness::Unsigned,
        },
        rp::ScalarType::Bool => WordKind::Bool,
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct BindingCapture {
    pub(in super::super) binding: ex::CallBinding,
    pub(in super::super) position: usize,
    pub(in super::super) stage_store: usize,
    pub(in super::super) take_clear: Option<usize>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct IngressCapture {
    pub(in super::super) formal: ex::Parameter,
    pub(in super::super) position: usize,
    pub(in super::super) role_store: usize,
    pub(in super::super) take_witness_store: Option<usize>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in super::super) enum Target {
    Runtime {
        primitive: PrimitiveAbi,
        owner: usize,
        site: usize,
        grow_if_needed: bool,
    },
    Pure {
        source: CallSite,
        selected: usize,
        dest: usize,
        result_store: usize,
        result_store_end: usize,
    },
    Resource {
        source: CallSite,
        bindings: Vec<BindingCapture>,
        result: ex::CallResult,
        dest: usize,
        result_store: usize,
        result_store_end: usize,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in super::super) struct Relocation {
    pub(in super::super) caller: usize,
    pub(in super::super) block: usize,
    pub(in super::super) operation: usize,
    pub(in super::super) target: Target,
    pub(in super::super) opcode_offset: usize,
    pub(in super::super) return_offset: usize,
}
#[derive(Debug, Eq, PartialEq)]
pub(in super::super) struct FrameEmission {
    pub(in super::super) id: usize,
    pub(in super::super) layout: FrameLayout,
    pub(in super::super) slot_offset: u32,
    pub(in super::super) roles: Vec<ex::FrameSlot>,
    pub(in super::super) params: Vec<ex::Parameter>,
    pub(in super::super) result: rp::ResultMode,
    pub(in super::super) return_identity: Option<ex::ReturnIdentity>,
    pub(in super::super) entry: usize,
    pub(in super::super) ingress: Vec<IngressCapture>,
    pub(in super::super) blocks: Vec<BlockRange>,
    bytes: Vec<u8>,
    relocations: Vec<Relocation>,
}
impl FrameEmission {
    pub(in super::super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(in super::super) fn relocations(&self) -> &[Relocation] {
        &self.relocations
    }
}
#[derive(Debug)]
pub(in super::super) struct NestedMixedEmission<'r, 'p, 'g> {
    proof: &'r VerifiedCanonicalResource<'p, 'g>,
    frames: Vec<FrameEmission>,
}
impl<'r, 'p, 'g> NestedMixedEmission<'r, 'p, 'g> {
    pub(in super::super) fn proof(&self) -> &'r VerifiedCanonicalResource<'p, 'g> {
        self.proof
    }
    pub(in super::super) fn entry(&self) -> usize {
        self.proof.graph().entry_id()
    }
    pub(in super::super) fn frames(&self) -> &[FrameEmission] {
        &self.frames
    }
}
struct Emitter<'a, 'r, 'p, 'g> {
    plan: &'a NestedMixedPlan<'r, 'p, 'g>,
    frame: &'a NestedFrame<'r>,
    body: Assembler,
    relocations: Vec<Relocation>,
    consumed: BTreeSet<usize>,
    pure_seen: BTreeSet<(usize, usize)>,
    resource_seen: BTreeSet<(usize, usize)>,
}
impl Emitter<'_, '_, '_, '_> {
    fn require(&mut self, condition: Condition) -> R<()> {
        let okay = asm(self.body.new_label())?;
        asm(self.body.jcc(condition, okay))?;
        asm(self.body.trap())?;
        asm(self.body.bind(okay))
    }
    fn compare(&mut self, rhs: u64) -> R<()> {
        asm(self.body.mov_imm(C, rhs))?;
        asm(self.body.cmp(A, C))
    }
    fn upper(&mut self, max: u64) -> R<()> {
        self.compare(max)?;
        self.require(Condition::BelowEq)
    }
    fn exact(&mut self, value: u64) -> R<()> {
        self.compare(value)?;
        self.require(Condition::Eq)
    }
    fn positive(&mut self) -> R<()> {
        self.compare(0)?;
        self.require(Condition::Greater)
    }
    fn canonical(&mut self, kind: rp::ScalarType) -> R<()> {
        match kind {
            rp::ScalarType::U64 => Ok(()),
            rp::ScalarType::U8 => self.upper(255),
            rp::ScalarType::Bool => self.upper(1),
        }
    }
    fn scalar_slot(&self, local: usize) -> R<(StackSlot, rp::ScalarType)> {
        let Some(ex::FrameSlot::Scalar { slot, ty, .. }) = self.frame.frame().slots.get(local)
        else {
            return Err(err("non-scalar original local"));
        };
        if slot.index() != local {
            return Err(err("original scalar slot ID differs"));
        }
        Ok((self.frame.role(local)?, *ty))
    }
    fn scalar(&mut self, value: ex::ScalarOperand) -> R<rp::ScalarType> {
        Ok(match value {
            ex::ScalarOperand::Slot(source) => {
                let (slot, kind) = self.scalar_slot(source.index())?;
                asm(self.body.load(A, slot))?;
                self.canonical(kind)?;
                kind
            }
            ex::ScalarOperand::U64(value) => {
                asm(self.body.mov_imm(A, value))?;
                rp::ScalarType::U64
            }
            ex::ScalarOperand::U8(value) => {
                asm(self.body.mov_imm(A, value.into()))?;
                rp::ScalarType::U8
            }
            ex::ScalarOperand::Bool(value) => {
                asm(self.body.mov_imm(A, value.into()))?;
                rp::ScalarType::Bool
            }
        })
    }
    fn scalar_as(&mut self, value: ex::ScalarOperand, kind: rp::ScalarType) -> R<()> {
        if self.scalar(value)? != kind {
            Err(err("original scalar operand type differs"))
        } else {
            Ok(())
        }
    }
    fn scalar_store(&mut self, dest: ex::ScalarSlot, kind: rp::ScalarType) -> R<()> {
        let (slot, actual) = self.scalar_slot(dest.index())?;
        if actual != kind {
            return Err(err("original scalar destination type differs"));
        }
        self.canonical(kind)?;
        asm(self.body.store(slot, A))
    }
    fn owner_slot(&self, id: usize, mutable: bool) -> R<StackSlot> {
        if !matches!(self.frame.frame().slots.get(id),Some(ex::FrameSlot::Owner{slot,mutable:m}) if slot.index()==id && (!mutable||*m))
        {
            return Err(err("original owner role differs"));
        }
        self.frame.role(id)
    }
    fn handle(&mut self, id: usize, mutable: bool) -> R<()> {
        asm(self.body.load(A, self.owner_slot(id, mutable)?))?;
        self.positive()
    }
    fn vacant(&mut self, id: usize) -> R<()> {
        asm(self.body.load(A, self.owner_slot(id, false)?))?;
        self.exact(0)
    }
    fn clear(&mut self, id: usize) -> R<()> {
        asm(self.body.mov_imm(A, 0))?;
        asm(self.body.store(self.owner_slot(id, false)?, A))
    }
    fn owner_arg(&mut self, id: usize, mutable: bool) -> R<()> {
        self.handle(id, mutable)?;
        asm(self.body.mov_reg(FIRST, A))
    }
    fn read_arg(&mut self, owner: ex::ReadAccess) -> R<usize> {
        let id = match owner {
            ex::ReadAccess::Owned(o) => {
                self.handle(o.index(), false)?;
                o.index()
            }
            ex::ReadAccess::Shared(s) => {
                let id = s.index();
                if self.frame.frame().slots.get(id) != Some(&ex::FrameSlot::Shared(s)) {
                    return Err(err("shared read original formal role differs"));
                }
                asm(self.body.load(A, self.frame.role(id)?))?;
                self.positive()?;
                id
            }
            _ => return Err(err("read outside selected Owned/Shared profile")),
        };
        asm(self.body.mov_reg(FIRST, A))?;
        Ok(id)
    }
    fn write_owner(owner: ex::WriteAccess) -> R<usize> {
        match owner {
            ex::WriteAccess::Owned(owner) => Ok(owner.index()),
            _ => Err(err("borrowed write outside selected nested resource frame")),
        }
    }
    fn runtime(&mut self, block: usize, operation: usize, primitive: P, owner: usize) -> R<()> {
        let (site, planned) = self
            .frame
            .primitive_sites()
            .iter()
            .enumerate()
            .find(|(_, s)| s.block == block && s.operation == operation && s.primitive == primitive)
            .ok_or_else(|| err("runtime call not in exact original site catalog"))?;
        if planned.function != self.frame.frame().function
            || planned.owner != owner
            || !self.consumed.insert(site)
        {
            return Err(err("runtime call owner or source cardinality differs"));
        }
        let spec = PrimitiveAbi::new(primitive);
        let opcode_offset = self.body.position();
        asm(self.body.emit(&[0xe8, 0, 0, 0, 0]))?;
        self.relocations.push(Relocation {
            caller: self.frame.frame().function,
            block,
            operation,
            target: Target::Runtime {
                primitive: spec,
                owner,
                site,
                grow_if_needed: primitive == P::Grow,
            },
            opcode_offset,
            return_offset: self.body.position(),
        });
        Ok(())
    }
    fn try_status(&mut self, denied: i64) -> R<()> {
        let yes = asm(self.body.new_label())?;
        let no = asm(self.body.new_label())?;
        let end = asm(self.body.new_label())?;
        self.compare(0)?;
        asm(self.body.jcc(Condition::Eq, yes))?;
        self.compare(denied as u64)?;
        asm(self.body.jcc(Condition::Eq, no))?;
        asm(self.body.trap())?;
        asm(self.body.bind(yes))?;
        asm(self.body.mov_imm(A, 1))?;
        asm(self.body.jmp(end))?;
        asm(self.body.bind(no))?;
        asm(self.body.mov_imm(A, 0))?;
        asm(self.body.bind(end))
    }
    fn resource(&mut self, block: usize, operation: usize, source: &ex::Instruction) -> R<()> {
        match *source {
            ex::Instruction::Copy { dest, value } => {
                let kind = self.scalar(value)?;
                self.scalar_store(dest, kind)
            }
            ex::Instruction::Binary {
                dest,
                op: BinOp::Eq,
                left,
                right,
            } => {
                let kind = self.scalar(left)?;
                asm(self.body.store(self.frame.scratch(), A))?;
                self.scalar_as(right, kind)?;
                asm(self.body.mov_reg(C, A))?;
                asm(self.body.load(A, self.frame.scratch()))?;
                asm(self.body.cmp(A, C))?;
                asm(self.body.setcc(A, Condition::Eq))?;
                self.scalar_store(dest, rp::ScalarType::Bool)
            }
            ex::Instruction::Not { dest, value } => {
                self.scalar_as(value, rp::ScalarType::Bool)?;
                asm(self.body.mov_imm(C, 1))?;
                asm(self.body.xor(A, C))?;
                self.scalar_store(dest, rp::ScalarType::Bool)
            }
            ex::Instruction::Create { dest } => {
                let id = dest.index();
                self.vacant(id)?;
                asm(self.body.mov_imm(A, 0))?;
                asm(self.body.mov_reg(FIRST, A))?;
                self.runtime(block, operation, P::NewEmpty, id)?;
                self.positive()?;
                asm(self.body.store(self.owner_slot(id, false)?, A))
            }
            ex::Instruction::Transfer { source, dest } => {
                if source == dest {
                    return Err(err("owner move aliases original destination"));
                }
                self.vacant(dest.index())?;
                self.handle(source.index(), false)?;
                asm(self.body.store(self.frame.scratch(), A))?;
                self.clear(source.index())?;
                asm(self.body.load(A, self.frame.scratch()))?;
                asm(self.body.store(self.owner_slot(dest.index(), false)?, A))
            }
            ex::Instruction::ReserveTo {
                owner,
                capacity,
                success,
            } => {
                let id = Self::write_owner(owner)?;
                self.scalar_as(capacity, rp::ScalarType::U64)?;
                self.upper(64)?;
                asm(self.body.store(self.frame.scratch(), A))?;
                self.owner_arg(id, true)?;
                self.runtime(block, operation, P::Capacity, id)?;
                self.upper(64)?;
                if capacity == ex::ScalarOperand::U64(0) {
                    asm(self.body.mov_imm(A, 1))?;
                } else {
                    let no_grow = asm(self.body.new_label())?;
                    let done = asm(self.body.new_label())?;
                    asm(self.body.load(C, self.frame.scratch()))?;
                    asm(self.body.cmp(C, A))?;
                    asm(self.body.jcc(Condition::BelowEq, no_grow))?;
                    self.owner_arg(id, true)?;
                    asm(self.body.load(SECOND, self.frame.scratch()))?;
                    self.runtime(block, operation, P::Grow, id)?;
                    self.try_status(-7)?;
                    asm(self.body.jmp(done))?;
                    asm(self.body.bind(no_grow))?;
                    asm(self.body.mov_imm(A, 1))?;
                    asm(self.body.bind(done))?;
                }
                self.scalar_store(success, rp::ScalarType::Bool)
            }
            ex::Instruction::Push {
                owner,
                byte,
                success,
            } => {
                let id = Self::write_owner(owner)?;
                self.scalar_as(byte, rp::ScalarType::U8)?;
                asm(self.body.store(self.frame.scratch(), A))?;
                self.owner_arg(id, true)?;
                asm(self.body.load(SECOND, self.frame.scratch()))?;
                self.runtime(block, operation, P::Push, id)?;
                self.try_status(-4)?;
                self.scalar_store(success, rp::ScalarType::Bool)
            }
            ex::Instruction::Len { owner, dest } => {
                let id = self.read_arg(owner)?;
                self.runtime(block, operation, P::Len, id)?;
                self.upper(64)?;
                self.scalar_store(dest, rp::ScalarType::U64)
            }
            ex::Instruction::Retire { owner } => {
                let id = owner.index();
                self.owner_arg(id, false)?;
                self.runtime(block, operation, P::Release, id)?;
                self.exact(0)?;
                self.clear(id)
            }
            _ => Err(err(
                "unsupported resource operation in selected nested mixed source",
            )),
        }
    }
    fn pure(
        &mut self,
        block: usize,
        operation: usize,
        source: &ex::PureCallPlan,
        companion: &CompanionEmission<'_, '_>,
    ) -> R<()> {
        if !self.pure_seen.insert((block, operation))
            || source.site.caller != self.frame.frame().function
            || source.site.block != block
            || source.site.operation != operation
            || !self.plan.pure_sites().contains(source)
            || companion.site() != source.site
        {
            return Err(err(
                "ordinary call differs from exact original nested binding",
            ));
        }
        let ([arg], [kind]) = (source.args.as_slice(), source.params.as_slice()) else {
            return Err(err("ordinary arity differs"));
        };
        let (dest, actual) = self.scalar_slot(source.dest.index())?;
        if actual != source.result
            || companion.result() != word(actual)
            || companion.formals().len() != 1
            || companion.formals()[0].kind != word(*kind)
        {
            return Err(err("ordinary argument/result ABI differs"));
        }
        self.scalar_as(*arg, *kind)?;
        asm(self.body.mov_reg(FIRST, A))?;
        let opcode_offset = self.body.position();
        asm(self.body.emit(&[0xe8, 0, 0, 0, 0]))?;
        let return_offset = self.body.position();
        // Full two-register ordinary result. Do not repair noncanonical
        // narrow words or modify live roles while checking status/value.
        self.exact(0)?;
        if actual != rp::ScalarType::U64 {
            asm(self.body.mov_reg(A, D))?;
            self.canonical(actual)?;
        }
        let result_store = self.body.position();
        asm(self.body.store(dest, D))?;
        let result_store_end = self.body.position();
        self.relocations.push(Relocation {
            caller: self.frame.frame().function,
            block,
            operation,
            target: Target::Pure {
                source: source.site,
                selected: companion.selected(),
                dest: source.dest.index(),
                result_store,
                result_store_end,
            },
            opcode_offset,
            return_offset,
        });
        Ok(())
    }

    fn user_call(&mut self, block: usize, operation: usize, call: &ex::Call) -> R<()> {
        let caller = self.frame.frame().function;
        let known = self
            .plan
            .resource_sites()
            .iter()
            .find(|s| {
                s.site.caller == caller && s.site.block == block && s.site.operation == operation
            })
            .ok_or_else(|| err("original resource call site absent"))?;
        if known.call != *call
            || known.site.callee != call.callee
            || !self.resource_seen.insert((block, operation))
        {
            return Err(err("resource call differs from exact original site"));
        }
        let site = known.site;
        let target = self
            .plan
            .frame(call.callee)
            .ok_or_else(|| err("resource callee absent"))?;
        if target.frame().params.len() != call.bindings.len()
            || call.bindings.len() > 2
            || call.callee == self.plan.entry()
        {
            return Err(err("resource caller/callee formal inventory differs"));
        }
        if let ex::CallResult::Owner { dest, .. } = call.result {
            self.vacant(dest.index())?;
        }
        let mut bindings = Vec::new();
        // Complete all original argument reads before clearing any Take.
        for (position, (&binding, &formal)) in
            call.bindings.iter().zip(&target.frame().params).enumerate()
        {
            let actual = match (binding, formal) {
                (ex::CallBinding::Take { actual, formal }, ex::Parameter::Take(f))
                    if formal == f =>
                {
                    actual.index()
                }
                (ex::CallBinding::Share { actual, formal }, ex::Parameter::Share(f))
                    if formal == f =>
                {
                    actual.index()
                }
                _ => return Err(err("unsupported/different nested argument")),
            };
            self.handle(actual, false)?;
            let stage_store = self.body.position();
            asm(self.body.store(self.frame.stage(position)?, A))?;
            bindings.push(BindingCapture {
                binding,
                position,
                stage_store,
                take_clear: None,
            });
        }
        for b in &mut bindings {
            if let ex::CallBinding::Take { actual, .. } = b.binding {
                asm(self.body.mov_imm(A, 0))?;
                let take_clear = self.body.position();
                asm(self.body.store(self.owner_slot(actual.index(), false)?, A))?;
                b.take_clear = Some(take_clear);
            }
        }
        for b in &bindings {
            asm(self.body.load(
                asm(Register::sysv_argument(b.position))?,
                self.frame.stage(b.position)?,
            ))?;
        }
        let opcode_offset = self.body.position();
        asm(self.body.emit(&[0xe8, 0, 0, 0, 0]))?;
        let return_offset = self.body.position();
        // Return value stays in a private scratch slot while checking any
        // Shared lender and transfer witness. No role writes precede commit.
        let (dest, dest_slot) = match call.result {
            ex::CallResult::Scalar(dest) => {
                let (slot, kind) = self.scalar_slot(dest.index())?;
                if target.frame().result != rp::ResultMode::Scalar(kind) {
                    return Err(err("resource scalar return type differs"));
                }
                self.canonical(kind)?;
                (dest.index(), slot)
            }
            ex::CallResult::Owner {
                dest,
                identity: ex::CallIdentity::Transferred { formal, actual },
            } => {
                if target.frame().result != rp::ResultMode::Owner
                    || target.frame().return_identity
                        != Some(ex::ReturnIdentity::TransferParam(formal))
                {
                    return Err(err("resource transferred owner identity differs"));
                }
                self.positive()?;
                let witness = bindings
                    .iter()
                    .find(|b| b.binding == ex::CallBinding::Take { actual, formal })
                    .ok_or_else(|| err("transferred result lacks captured Take witness"))?;
                if witness.take_clear.is_none() {
                    return Err(err("Take was not cleared before call"));
                }
                asm(self.body.load(C, self.frame.stage(witness.position)?))?;
                asm(self.body.cmp(A, C))?;
                self.require(Condition::Eq)?;
                (dest.index(), self.owner_slot(dest.index(), false)?)
            }
            _ => return Err(err("resource return outside exact nested profile")),
        };
        asm(self.body.store(self.frame.scratch(), A))?;
        for b in &bindings {
            if let ex::CallBinding::Share { actual, .. } = b.binding {
                self.handle(actual.index(), false)?;
                asm(self.body.load(C, self.frame.stage(b.position)?))?;
                asm(self.body.cmp(A, C))?;
                self.require(Condition::Eq)?;
            }
        }
        if matches!(call.result, ex::CallResult::Owner { .. }) {
            self.vacant(dest)?;
        }
        asm(self.body.load(A, self.frame.scratch()))?;
        let result_store = self.body.position();
        asm(self.body.store(dest_slot, A))?;
        let result_store_end = self.body.position();
        self.relocations.push(Relocation {
            caller,
            block,
            operation,
            target: Target::Resource {
                source: site,
                bindings,
                result: call.result,
                dest,
                result_store,
                result_store_end,
            },
            opcode_offset,
            return_offset,
        });
        Ok(())
    }

    fn enter(&mut self) -> R<Vec<IngressCapture>> {
        let frame = self.frame.frame();
        asm(self.body.prologue(self.frame.layout()))?;
        asm(self.body.mov_imm(A, 0))?;
        for id in 0..frame.slots.len() {
            asm(self.body.store(self.frame.role(id)?, A))?;
        }
        let mut ingress = Vec::new();
        for (position, &formal) in frame.params.iter().enumerate() {
            let id = match formal {
                ex::Parameter::Take(slot) => {
                    self.owner_slot(slot.index(), false)?;
                    slot.index()
                }
                ex::Parameter::Share(slot)
                    if frame.slots.get(slot.index()) == Some(&ex::FrameSlot::Shared(slot)) =>
                {
                    slot.index()
                }
                _ => return Err(err("formal outside exact nested Take/Shared ABI")),
            };
            asm(self
                .body
                .mov_reg(A, asm(Register::sysv_argument(position))?))?;
            self.positive()?;
            let role_store = self.body.position();
            asm(self.body.store(self.frame.role(id)?, A))?;
            let take_witness_store = match formal {
                ex::Parameter::Take(_) => {
                    let witness = self
                        .frame
                        .take_witness(id)
                        .ok_or_else(|| err("missing original Take ingress witness"))?;
                    let offset = self.body.position();
                    asm(self.body.store(witness, A))?;
                    Some(offset)
                }
                _ => None,
            };
            ingress.push(IngressCapture {
                formal,
                position,
                role_store,
                take_witness_store,
            });
        }
        Ok(ingress)
    }
    fn close(&mut self, close: &ex::CloseFrame) -> R<()> {
        let frame = self.frame.frame();
        let returned = match close.result {
            ex::ReturnValue::Scalar(value) => {
                let rp::ResultMode::Scalar(kind) = frame.result else {
                    return Err(err("scalar return mode differs"));
                };
                self.scalar_as(value, kind)?;
                None
            }
            ex::ReturnValue::Owner {
                owner,
                identity: ex::ReturnIdentity::TransferParam(formal),
            } => {
                if frame.return_identity != Some(ex::ReturnIdentity::TransferParam(formal))
                    || frame.result != rp::ResultMode::Owner
                {
                    return Err(err("original owner return mode differs"));
                }
                self.handle(owner.index(), false)?;
                asm(self.body.load(
                    C,
                    self.frame
                        .take_witness(formal.index())
                        .ok_or_else(|| err("missing original return witness"))?,
                ))?;
                asm(self.body.cmp(A, C))?;
                self.require(Condition::Eq)?;
                Some(owner.index())
            }
            _ => return Err(err("return outside exact selected nested profile")),
        };
        asm(self.body.store(self.frame.scratch(), A))?;
        for (id, role) in frame.slots.iter().enumerate() {
            match role {
                ex::FrameSlot::Owner { .. } if Some(id) != returned => self.vacant(id)?,
                ex::FrameSlot::Owner { .. }
                | ex::FrameSlot::Scalar { .. }
                | ex::FrameSlot::Shared(_) => {}
                _ => return Err(err("role outside exact Take/Shared frame")),
            }
        }
        for &loan in &close.loans {
            let ex::LoanSlot::Shared(slot) = loan else {
                return Err(err("loan close outside Shared profile"));
            };
            if frame.slots.get(slot.index()) != Some(&ex::FrameSlot::Shared(slot)) {
                return Err(err("original Shared close role differs"));
            }
            asm(self.body.load(A, self.frame.role(slot.index())?))?;
            self.positive()?;
            asm(self.body.mov_imm(A, 0))?;
            asm(self.body.store(self.frame.role(slot.index())?, A))?;
        }
        if let Some(id) = returned {
            self.clear(id)?;
        }
        asm(self.body.load(A, self.frame.scratch()))?;
        let mut add = [0x48, 0x81, 0xc4, 0, 0, 0, 0];
        add[3..].copy_from_slice(&self.frame.layout().frame_bytes().to_le_bytes());
        asm(self.body.emit(&add))?;
        asm(self.body.epilogue())
    }
}

fn same_root(a: &CompanionEmission<'_, '_>, b: &CompanionEmission<'_, '_>) -> bool {
    a.selected() == b.selected()
        && a.formals() == b.formals()
        && a.result() == b.result()
        && a.canonical_ids() == b.canonical_ids()
        && a.metadata() == b.metadata()
        && a.calls() == b.calls()
        && a.wrapper().bytes() == b.wrapper().bytes()
        && a.wrapper().call_sites() == b.wrapper().call_sites()
        && a.functions().len() == b.functions().len()
        && a.functions().iter().zip(b.functions()).all(|(f, g)| {
            f.identity() == g.identity()
                && f.frame() == g.frame()
                && f.bytes() == g.bytes()
                && f.call_sites() == g.call_sites()
        })
}
fn bind_companions<'c, 'v, 'g>(
    plan: &NestedMixedPlan<'_, '_, '_>,
    companions: &'c [CompanionEmission<'v, 'g>],
) -> R<BTreeMap<(usize, usize, usize), &'c CompanionEmission<'v, 'g>>> {
    if companions.len() != plan.pure_sites().len() {
        return Err(err("original pure site inventory differs"));
    }
    let mut selected = BTreeMap::new();
    let mut roots = BTreeMap::new();
    for companion in companions {
        let site = companion.site();
        let source = plan
            .pure_sites()
            .iter()
            .find(|p| p.site == site)
            .ok_or_else(|| err("extraneous ordinary companion site"))?;
        if !std::ptr::eq(companion.verified(), plan.proof().pure())
            || !std::ptr::eq(companion.graph(), plan.proof().graph())
            || companion.formals().len() != source.params.len()
            || companion
                .formals()
                .iter()
                .zip(&source.params)
                .any(|(f, t)| f.kind != word(*t))
            || companion.result() != word(source.result)
            || companion.canonical_ids().get(&companion.selected()) != Some(&site.callee)
            || selected
                .insert((site.caller, site.block, site.operation), companion)
                .is_some()
        {
            return Err(err("ordinary companion proof/ABI/original site differs"));
        }
        if let Some(previous) = roots.insert(site.callee, companion)
            && !same_root(previous, companion)
        {
            return Err(err("repeated original root emitted different scalar bytes"));
        }
    }
    if roots.keys().copied().collect::<Vec<_>>() != [0, 2] {
        return Err(err("original nested ordinary roots differ"));
    }
    Ok(selected)
}

fn emit_frame(
    plan: &NestedMixedPlan<'_, '_, '_>,
    frame: &NestedFrame<'_>,
    companions: &BTreeMap<(usize, usize, usize), &CompanionEmission<'_, '_>>,
) -> R<FrameEmission> {
    let source = frame.frame();
    let mut e = Emitter {
        plan,
        frame,
        body: Assembler::new(),
        relocations: Vec::new(),
        consumed: BTreeSet::new(),
        pure_seen: BTreeSet::new(),
        resource_seen: BTreeSet::new(),
    };
    let ingress = e.enter()?;
    let mut labels: BTreeMap<usize, Label> = BTreeMap::new();
    for &block in frame.order() {
        if labels.insert(block, asm(e.body.new_label())?).is_some() {
            return Err(err("duplicate exact source block"));
        }
    }
    if frame.order().first() != Some(&source.entry) {
        return Err(err("original entry not first"));
    }
    let label = |id| {
        labels
            .get(&id)
            .copied()
            .ok_or_else(|| err("original target absent"))
    };
    let mut blocks = Vec::new();
    for &block in frame.order() {
        let original = source
            .blocks
            .get(block)
            .ok_or_else(|| err("original block missing"))?;
        asm(e.body.bind(label(block)?))?;
        let start = e.body.position();
        let mut instructions = Vec::new();
        for (operation, instruction) in original.instructions.iter().enumerate() {
            let start = e.body.position();
            match instruction {
                CanonicalInstruction::Resource(ex::Instruction::Call(call)) => {
                    e.user_call(block, operation, call)?
                }
                CanonicalInstruction::Resource(other) => e.resource(block, operation, other)?,
                CanonicalInstruction::PureCall(p) => {
                    let c = companions
                        .get(&(source.function, block, operation))
                        .ok_or_else(|| err("ordinary companion missing at original call"))?;
                    e.pure(block, operation, p, c)?;
                }
            }
            let end = e.body.position();
            if end <= start {
                return Err(err("empty original operation emission"));
            }
            instructions.push(InstructionRange {
                operation,
                start,
                end,
            });
        }
        let exit_start = e.body.position();
        match &original.exit {
            ex::Exit::Goto(to) => asm(e.body.jmp(label(*to)?))?,
            ex::Exit::Branch {
                condition,
                then_block,
                else_block,
            } => {
                e.scalar_as(*condition, rp::ScalarType::Bool)?;
                e.compare(0)?;
                asm(e.body.jcc(Condition::Ne, label(*then_block)?))?;
                asm(e.body.jmp(label(*else_block)?))?;
            }
            ex::Exit::Close(close) => e.close(close)?,
        }
        blocks.push(BlockRange {
            block,
            start,
            instructions,
            exit_start,
            end: e.body.position(),
        });
    }
    if e.consumed.len() != frame.primitive_sites().len()
        || e.pure_seen.len()
            != plan
                .pure_sites()
                .iter()
                .filter(|s| s.site.caller == source.function)
                .count()
        || e.resource_seen.len()
            != plan
                .resource_sites()
                .iter()
                .filter(|s| s.site.caller == source.function)
                .count()
    {
        return Err(err("original source site coverage differs"));
    }
    let relocations = e.relocations;
    let bytes = asm(e.body.finish())?;
    for r in &relocations {
        let range = blocks
            .iter()
            .find(|b| b.block == r.block)
            .and_then(|b| b.instructions.get(r.operation))
            .ok_or_else(|| err("call original operation range absent"))?;
        if r.return_offset != r.opcode_offset + 5
            || r.opcode_offset < range.start
            || r.return_offset > range.end
            || bytes.get(r.opcode_offset..r.return_offset) != Some(&[0xe8, 0, 0, 0, 0])
        {
            return Err(err("exact finalized E8 source extent differs"));
        }
        if let Target::Pure {
            result_store,
            result_store_end,
            ..
        }
        | Target::Resource {
            result_store,
            result_store_end,
            ..
        } = r.target
            && (result_store < r.return_offset
                || result_store_end > range.end
                || rable_semantics::capture_canonical_mixed_result_store(
                    &bytes,
                    u32::try_from(result_store).map_err(|_| err("result store offset"))?,
                    u32::try_from(result_store_end).map_err(|_| err("result store extent"))?,
                )? != result_store as u32)
        {
            return Err(err("independently decoded exact result store differs"));
        }
    }
    Ok(FrameEmission {
        id: source.function,
        layout: frame.layout(),
        slot_offset: frame.role_offset()?,
        roles: source.slots.clone(),
        params: source.params.clone(),
        result: source.result,
        return_identity: source.return_identity,
        entry: source.entry,
        ingress,
        blocks,
        bytes,
        relocations,
    })
}

pub(in super::super) fn emit_nested_mixed<'r, 'p, 'g>(
    proof: &'r VerifiedCanonicalResource<'p, 'g>,
    companions: &[CompanionEmission<'_, '_>],
) -> R<NestedMixedEmission<'r, 'p, 'g>> {
    let plan = plan_nested(proof)?;
    if !std::ptr::eq(plan.proof(), proof) {
        return Err(err("original canonical proof differs"));
    }
    let selected = bind_companions(&plan, companions)?;
    let entry = plan.entry();
    let mut frames = Vec::new();
    let mut total = 0usize;
    for id in std::iter::once(entry).chain(
        plan.frames()
            .iter()
            .map(|f| f.frame().function)
            .filter(|&id| id != entry),
    ) {
        let frame = plan
            .frame(id)
            .ok_or_else(|| err("original nested resource frame absent"))?;
        let emitted = emit_frame(&plan, frame, &selected)?;
        total = total
            .checked_add(emitted.bytes().len())
            .filter(|&n| n <= 1024 * 1024)
            .ok_or_else(|| err("whole nested text exceeds exact cap"))?;
        frames.push(emitted);
    }
    if frames.len() != plan.frames().len() {
        return Err(err("original frame coverage differs"));
    }
    Ok(NestedMixedEmission { proof, frames })
}

#[cfg(test)]
mod tests {
    use super::super::super::selected_companion::emit_selected_companion;
    use super::*;
    use rable_logic::canonical_pure::{VerifiedCanonicalPure, verify_canonical_pure};
    use rable_logic::canonical_resource::verify_canonical_resource;
    use rable_mir::canonical_program::{CallKind, lower_source};

    fn companions<'v, 'g>(pure: &'v VerifiedCanonicalPure<'g>) -> Vec<CompanionEmission<'v, 'g>> {
        pure.graph()
            .calls()
            .iter()
            .filter(|s| s.kind == CallKind::ResourceToPure)
            .map(|&s| emit_selected_companion(pure, s).unwrap())
            .collect()
    }
    #[test]
    fn exact_original_nested_frames_take_shared_and_all_result_stores() {
        let graph = lower_source(crate::canonical_mixed_native::NESTED_SOURCE).unwrap();
        let pure = verify_canonical_pure(&graph).unwrap();
        let proof = verify_canonical_resource(&pure).unwrap();
        let c = companions(&pure);
        let emission = emit_nested_mixed(&proof, &c).unwrap();
        let repeated = emit_nested_mixed(&proof, &c).unwrap();
        assert!(std::ptr::eq(emission.proof(), &proof));
        assert_eq!(emission.entry(), 4);
        assert_eq!(emission.frames(), repeated.frames());
        assert_eq!(
            emission.frames().iter().map(|f| f.id).collect::<Vec<_>>(),
            [4, 1, 3]
        );
        let original = plan_nested(&proof).unwrap();
        let mut pure_sites = BTreeSet::new();
        let mut resource_sites = BTreeSet::new();
        for f in emission.frames() {
            let plan = original.frame(f.id).unwrap();
            assert_eq!(f.params, plan.frame().params);
            assert_eq!(f.roles, plan.frame().slots);
            assert_eq!(f.layout, plan.layout());
            assert_eq!(f.slot_offset, plan.role_offset().unwrap());
            assert_eq!(f.result, plan.frame().result);
            assert_eq!(f.return_identity, plan.frame().return_identity);
            assert_eq!(
                f.blocks.iter().map(|b| b.block).collect::<Vec<_>>(),
                plan.order()
            );
            for ingress in &f.ingress {
                assert_eq!(f.params[ingress.position], ingress.formal);
                let local = match ingress.formal {
                    ex::Parameter::Take(slot) => {
                        assert!(ingress.take_witness_store.is_some());
                        slot.index()
                    }
                    ex::Parameter::Share(slot) => {
                        assert!(ingress.take_witness_store.is_none());
                        slot.index()
                    }
                    _ => panic!("unsupported ingress"),
                };
                let store = &f.bytes()[ingress.role_store..ingress.role_store + 7];
                let mut expected = vec![0x48, 0x89, 0x85];
                expected.extend(plan.observer_offset(local).unwrap().to_le_bytes());
                assert_eq!(store, expected);
            }
            let mut runtime_sites = BTreeSet::new();
            for r in f.relocations() {
                assert_eq!(
                    &f.bytes()[r.opcode_offset..r.return_offset],
                    &[0xe8, 0, 0, 0, 0]
                );
                assert_eq!(r.caller, f.id);
                match &r.target {
                    Target::Runtime {
                        primitive,
                        owner,
                        site,
                        grow_if_needed,
                    } => {
                        let s = &plan.primitive_sites()[*site];
                        assert!(runtime_sites.insert(*site));
                        assert_eq!(
                            (s.function, s.block, s.operation, s.primitive, s.owner),
                            (r.caller, r.block, r.operation, primitive.semantic(), *owner)
                        );
                        assert_eq!(*grow_if_needed, primitive.semantic() == P::Grow);
                    }
                    Target::Pure {
                        source,
                        selected,
                        dest,
                        result_store,
                        result_store_end,
                    } => {
                        assert!(pure_sites.insert((source.caller, source.callee)));
                        assert_eq!(graph.pure_function_index(source.callee), Some(*selected));
                        let mut expected = vec![0x48, 0x89, 0x95];
                        expected.extend(plan.observer_offset(*dest).unwrap().to_le_bytes());
                        assert_eq!(&f.bytes()[*result_store..*result_store_end], expected);
                        assert!(*result_store > r.return_offset);
                    }
                    Target::Resource {
                        source,
                        bindings,
                        result,
                        dest,
                        result_store,
                        result_store_end,
                    } => {
                        assert!(resource_sites.insert((source.caller, source.callee)));
                        let [binding] = bindings.as_slice() else {
                            panic!("one exact resource binding")
                        };
                        assert!(binding.stage_store < r.opcode_offset);
                        match binding.binding {
                            ex::CallBinding::Take { actual, .. } => {
                                let clear = binding.take_clear.unwrap();
                                assert!(binding.stage_store < clear && clear < r.opcode_offset);
                                let mut expected = vec![0x48, 0x89, 0x85];
                                expected.extend(
                                    plan.observer_offset(actual.index()).unwrap().to_le_bytes(),
                                );
                                assert_eq!(&f.bytes()[clear..clear + 7], expected);
                                assert!(matches!(
                                    result,
                                    ex::CallResult::Owner {
                                        identity: ex::CallIdentity::Transferred { .. },
                                        ..
                                    }
                                ));
                            }
                            ex::CallBinding::Share { .. } => {
                                assert!(binding.take_clear.is_none());
                                assert!(matches!(result, ex::CallResult::Scalar(_)));
                            }
                            _ => panic!("incorrect original binding"),
                        }
                        let mut expected = vec![0x48, 0x89, 0x85];
                        expected.extend(plan.observer_offset(*dest).unwrap().to_le_bytes());
                        assert_eq!(&f.bytes()[*result_store..*result_store_end], expected);
                    }
                }
            }
            assert_eq!(runtime_sites.len(), plan.primitive_sites().len());
        }
        assert_eq!(pure_sites, [(1, 0), (1, 2), (4, 0)].into_iter().collect());
        assert_eq!(resource_sites, [(4, 1), (4, 3)].into_iter().collect());
    }

    #[test]
    fn missing_repeated_or_wrong_original_companion_proof_refused() {
        let graph = lower_source(crate::canonical_mixed_native::NESTED_SOURCE).unwrap();
        let pure = verify_canonical_pure(&graph).unwrap();
        let proof = verify_canonical_resource(&pure).unwrap();
        let mut exact = companions(&pure);
        assert!(emit_nested_mixed(&proof, &exact[..2]).is_err());
        let repeated = emit_selected_companion(&pure, exact[0].site()).unwrap();
        exact[2] = repeated;
        assert!(emit_nested_mixed(&proof, &exact).is_err());
        let another = verify_canonical_pure(&graph).unwrap();
        let wrong = companions(&another);
        assert!(emit_nested_mixed(&proof, &wrong).is_err());
    }
}
