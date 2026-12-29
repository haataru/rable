//! Shared bounded resource role lowering and exact object/frame capture.
//! The original named record-builder fixture remains test-only; the
//! independent numeric graph build gate binds its own sealed source proof.
use super::*;
use cranelift_codegen::{
    CompiledCode, FinalizedRelocTarget,
    binemit::Reloc,
    ir::{InstBuilder, TrapCode, Value, condcodes::IntCC, types::I64},
};
use cranelift_module::FuncId;
use cranelift_object::object::{
    Object, ObjectSection, ObjectSymbol, SymbolKind, read::elf::ElfFile64,
};
use rable_logic::ClosedResourcePrimitive;
#[cfg(test)]
use rable_logic::PreparedClosedResourcePlan;
use rable_mir::{BinOp, resource_execution as ex, resource_program as rp};
use rable_semantics::{
    ResourceFixtureAllocation, ResourceFixtureArgument, ResourceFixturePrimitive,
    ResourceFixtureRole,
};
#[cfg(test)]
use rable_semantics::{
    ResourceFixtureFrame, ResourceFixtureFunction, ResourceFixtureObservation, ResourceFixtureSite,
    ResourceFixtureTarget, model_closed_resource_fixture_elf,
};

#[cfg(test)]
#[path = "closed_resource_fixture_cases.rs"]
mod cases;
#[path = "closed_resource_graph_fixture.rs"]
mod graph;
#[cfg(test)]
#[path = "closed_resource_mixed_fixture.rs"]
mod mixed;
#[cfg(test)]
pub(crate) use graph::compare_canonical_mixed_history;
#[cfg(test)]
pub(crate) use mixed::{
    bind_mixed_direct_call, bind_ordinary_functions, compiled_catalog, fixed_pure_site,
    ordinary_role, scalar_argument, scalar_role,
};
#[cfg(test)]
#[path = "closed_resource_nested_mixed_fixture.rs"]
mod nested_mixed;
pub use graph::{ClosedResourceArtifactReport, build_closed_resource_elf};
#[cfg(feature = "own-o0-resource-model")]
pub use graph::{
    OwnO0ByteResourceHistory, OwnO0ByteResourceLinkedArtifact, OwnO0ByteResourceModelReport,
    OwnO0ByteResourceOutcome, compile_experimental_own_byte_resource_linked,
    validate_experimental_own_byte_resource_model,
};

const TRAP: TrapCode = TrapCode::unwrap_user(1);
const CAPACITY: u64 = 64;
const FRAME_LIMIT: u32 = 64 * 1024;
const FUEL: u64 = 5_000_000;
#[cfg(test)]
const JOURNAL: &str =
    include_str!("../../../tests/spec/resource-record-builder/future-main.rb.txt");

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Primitive {
    New,
    Cap,
    Grow,
    Push,
    Len,
    Read,
    Release,
}
const PRIMITIVES: [Primitive; 7] = [
    Primitive::New,
    Primitive::Cap,
    Primitive::Grow,
    Primitive::Push,
    Primitive::Len,
    Primitive::Read,
    Primitive::Release,
];
impl Primitive {
    fn index(self) -> usize {
        match self {
            Self::New => 0,
            Self::Cap => 1,
            Self::Grow => 2,
            Self::Push => 3,
            Self::Len => 4,
            Self::Read => 5,
            Self::Release => 6,
        }
    }
    fn runtime(self) -> (&'static str, usize) {
        buffer_link::FUNCTIONS[match self {
            Self::New => 0,
            Self::Grow => 1,
            Self::Push => 2,
            Self::Read => 3,
            Self::Len => 5,
            Self::Cap => 6,
            Self::Release => 7,
        }]
    }
    fn target<F>(self) -> SiteTarget<F> {
        SiteTarget::Primitive(match self {
            Self::New => ResourceFixturePrimitive::New,
            Self::Cap => ResourceFixturePrimitive::Cap,
            Self::Grow => ResourceFixturePrimitive::Grow,
            Self::Push => ResourceFixturePrimitive::Push,
            Self::Len => ResourceFixturePrimitive::Len,
            Self::Read => ResourceFixturePrimitive::Read,
            Self::Release => ResourceFixturePrimitive::Release,
        })
    }
    fn requirement(self) -> ClosedResourcePrimitive {
        match self {
            Self::New => ClosedResourcePrimitive::NewEmpty,
            Self::Cap => ClosedResourcePrimitive::Capacity,
            Self::Grow => ClosedResourcePrimitive::Grow,
            Self::Push => ClosedResourcePrimitive::Push,
            Self::Len => ClosedResourcePrimitive::Len,
            Self::Read => ClosedResourcePrimitive::Read,
            Self::Release => ClosedResourcePrimitive::Release,
        }
    }
}

#[cfg(test)]
fn function(name: &str) -> Result<(ResourceFixtureFunction, &'static str), String> {
    Ok(match name {
        "make_empty" => (
            ResourceFixtureFunction::MakeEmpty,
            "rable_resource_make_empty",
        ),
        "identity" => (ResourceFixtureFunction::Identity, "rable_resource_identity"),
        "reserve_to" => (
            ResourceFixtureFunction::ReserveTo,
            "rable_resource_reserve_to",
        ),
        "append_byte" => (
            ResourceFixtureFunction::AppendByte,
            "rable_resource_append_byte",
        ),
        "inspect_len" => (
            ResourceFixtureFunction::InspectLen,
            "rable_resource_inspect_len",
        ),
        "inspect_byte" => (
            ResourceFixtureFunction::InspectByte,
            "rable_resource_inspect_byte",
        ),
        "main" => (ResourceFixtureFunction::Main, "rable_main"),
        _ => return Err("unsupported fixed resource fixture function".into()),
    })
}
fn role(slot: ex::FrameSlot) -> ResourceFixtureRole {
    match slot {
        ex::FrameSlot::Scalar {
            ty: rp::ScalarType::U8,
            ..
        } => ResourceFixtureRole::U8,
        ex::FrameSlot::Scalar {
            ty: rp::ScalarType::U64,
            ..
        } => ResourceFixtureRole::U64,
        ex::FrameSlot::Scalar {
            ty: rp::ScalarType::Bool,
            ..
        } => ResourceFixtureRole::Bool,
        ex::FrameSlot::Owner { .. } => ResourceFixtureRole::Owner,
        ex::FrameSlot::Shared(_) => ResourceFixtureRole::Shared,
        ex::FrameSlot::Exclusive(_) => ResourceFixtureRole::Exclusive,
    }
}
fn read_index(owner: ex::ReadAccess) -> usize {
    match owner {
        ex::ReadAccess::Owned(s) => s.index(),
        ex::ReadAccess::Shared(s) => s.index(),
        ex::ReadAccess::Exclusive(s) => s.index(),
    }
}
fn write_index(owner: ex::WriteAccess) -> usize {
    match owner {
        ex::WriteAccess::Owned(s) => s.index(),
        ex::WriteAccess::Exclusive(s) => s.index(),
    }
}
fn param_index(param: ex::Parameter) -> usize {
    match param {
        ex::Parameter::Scalar { slot, .. } => slot.index(),
        ex::Parameter::Take(s) => s.index(),
        ex::Parameter::Share(s) => s.index(),
        ex::Parameter::Mut(s) => s.index(),
    }
}
fn binding_index(binding: ex::CallBinding) -> usize {
    match binding {
        ex::CallBinding::Copy { formal, .. } => formal.index(),
        ex::CallBinding::Take { formal, .. } => formal.index(),
        ex::CallBinding::Share { formal, .. } => formal.index(),
        ex::CallBinding::Mut { formal, .. } => formal.index(),
    }
}
fn slot_offset(index: usize) -> Result<i32, String> {
    index
        .checked_mul(8)
        .and_then(|n| i32::try_from(n).ok())
        .ok_or("resource fixture slot overflow".into())
}

// The lowering and actual relocation capture are shared between the
// exact legacy fixture and the opt-in numeric graph descriptor. Only the
// compiler-owned function identity type differs.
#[derive(Clone, Copy)]
enum SiteTarget<F> {
    Function(F),
    Primitive(ResourceFixturePrimitive),
    #[cfg(test)]
    Ordinary {
        callee: u16,
        destination: u16,
    },
}

#[derive(Clone)]
struct SiteTag<F> {
    id: FuncId,
    target: SiteTarget<F>,
    owner: Option<u16>,
    block: u16,
    instruction: u16,
    arguments: Vec<ResourceFixtureArgument>,
    owner_result: Option<u16>,
}
// Borrow the role header only. The canonical plan has its own block and
// instruction types, so it must not fabricate a legacy FramePlan (even a
// temporary one) to reuse the existing resource lowering.
#[derive(Clone, Copy)]
struct RoleFrame<'a> {
    slots: &'a [ex::FrameSlot],
    params: &'a [ex::Parameter],
    return_identity: Option<ex::ReturnIdentity>,
}
impl<'a> From<&'a ex::FramePlan> for RoleFrame<'a> {
    fn from(frame: &'a ex::FramePlan) -> Self {
        Self {
            slots: &frame.slots,
            params: &frame.params,
            return_identity: frame.return_identity,
        }
    }
}
struct Lower<'a, F> {
    b: FunctionBuilder<'a>,
    frame: RoleFrame<'a>,
    // Global role catalog of actual resource frames only. Ordinary source
    // declarations are None, never fake FramePlans. Legacy callers supply
    // Some for each existing resource frame.
    frames: &'a [Option<RoleFrame<'a>>],
    functions: &'a [Option<(F, FuncId)>],
    locals: &'a [Option<ir::FuncRef>],
    runtime_ids: &'a [Option<FuncId>; 7],
    runtime: &'a [Option<ir::FuncRef>; 7],
    slot: ir::StackSlot,
    blocks: BTreeMap<usize, ir::Block>,
    incoming: BTreeMap<usize, Value>,
    tags: Vec<SiteTag<F>>,
    block: u16,
    instruction: u16,
}
impl<F: Copy> Lower<'_, F> {
    fn initialize(&mut self, entry: usize, args: Vec<Value>) -> Result<(), String> {
        // Scalar cells are initialized to a canonical physical zero as well;
        // definite source initialization is still established by the sealed
        // role plan, not by treating this backing storage as a source value.
        for i in 0..self.frame.slots.len() {
            self.clear(i)?;
        }
        if args.len() != self.frame.params.len() {
            return Err("resource frame parameter arity mismatch".into());
        }
        for (param, value) in self.frame.params.iter().copied().zip(args) {
            let index = param_index(param);
            match param {
                ex::Parameter::Scalar { ty, .. } => self.canonical(value, ty),
                ex::Parameter::Take(_) | ex::Parameter::Share(_) | ex::Parameter::Mut(_) => {
                    let positive = self.b.ins().icmp_imm(IntCC::SignedGreaterThan, value, 0);
                    self.require(positive);
                }
            }
            self.store(index, value)?;
            self.incoming.insert(index, value);
        }
        self.b.ins().jump(self.blocks[&entry], &[]);
        Ok(())
    }

    fn exit(&mut self, exit: &ex::Exit) -> Result<(), String> {
        match exit {
            ex::Exit::Goto(next) => {
                self.b.ins().jump(self.blocks[next], &[]);
            }
            ex::Exit::Branch {
                condition,
                then_block,
                else_block,
            } => {
                let v = self.scalar_value(*condition)?;
                self.upper(v, 1);
                self.b.ins().brif(
                    v,
                    self.blocks[then_block],
                    &[],
                    self.blocks[else_block],
                    &[],
                );
            }
            ex::Exit::Close(close) => self.close(close)?,
        }
        Ok(())
    }
    fn zero(&mut self) -> Value {
        self.b.ins().iconst(I64, 0)
    }
    fn require(&mut self, c: Value) {
        self.b.ins().trapz(c, TRAP);
    }
    fn equals(&mut self, v: Value, k: i64) -> Value {
        self.b.ins().icmp_imm(IntCC::Equal, v, k)
    }
    fn exact(&mut self, v: Value, k: i64) {
        let ok = self.equals(v, k);
        self.require(ok);
    }
    fn upper(&mut self, v: Value, k: i64) {
        let ok = self.b.ins().icmp_imm(IntCC::UnsignedLessThanOrEqual, v, k);
        self.require(ok);
    }
    fn load(&mut self, index: usize) -> Result<Value, String> {
        if self.frame.slots.get(index).is_none() {
            return Err("invalid resource fixture slot".into());
        }
        Ok(self.b.ins().stack_load(I64, self.slot, slot_offset(index)?))
    }
    fn store(&mut self, index: usize, v: Value) -> Result<(), String> {
        if self.frame.slots.get(index).is_none() {
            return Err("invalid resource fixture slot".into());
        }
        self.b.ins().stack_store(v, self.slot, slot_offset(index)?);
        Ok(())
    }
    fn clear(&mut self, index: usize) -> Result<(), String> {
        let zero = self.zero();
        self.store(index, zero)
    }
    fn vacant(&mut self, index: usize) -> Result<(), String> {
        let v = self.load(index)?;
        self.exact(v, 0);
        Ok(())
    }
    fn handle(&mut self, index: usize) -> Result<Value, String> {
        if !matches!(
            self.frame.slots.get(index),
            Some(
                ex::FrameSlot::Owner { .. }
                    | ex::FrameSlot::Shared(_)
                    | ex::FrameSlot::Exclusive(_)
            )
        ) {
            return Err("resource fixture handle from non-resource slot".into());
        }
        let v = self.load(index)?;
        let ok = self.b.ins().icmp_imm(IntCC::SignedGreaterThan, v, 0);
        self.require(ok);
        Ok(v)
    }
    fn scalar_type(&self, index: usize) -> Result<rp::ScalarType, String> {
        let Some(ex::FrameSlot::Scalar { ty, .. }) = self.frame.slots.get(index) else {
            return Err("resource fixture scalar slot mismatch".into());
        };
        Ok(*ty)
    }
    fn canonical(&mut self, v: Value, ty: rp::ScalarType) {
        match ty {
            rp::ScalarType::U8 => self.upper(v, 255),
            rp::ScalarType::Bool => self.upper(v, 1),
            rp::ScalarType::U64 => (),
        }
    }
    fn scalar_value(&mut self, operand: ex::ScalarOperand) -> Result<Value, String> {
        Ok(match operand {
            ex::ScalarOperand::U8(v) => self.b.ins().iconst(I64, i64::from(v)),
            ex::ScalarOperand::U64(v) => self.b.ins().iconst(I64, v as i64),
            ex::ScalarOperand::Bool(v) => self.b.ins().iconst(I64, i64::from(v)),
            ex::ScalarOperand::Slot(s) => {
                let ty = self.scalar_type(s.index())?;
                let v = self.load(s.index())?;
                self.canonical(v, ty);
                v
            }
        })
    }
    fn put_scalar(&mut self, slot: ex::ScalarSlot, v: Value) -> Result<(), String> {
        self.canonical(v, self.scalar_type(slot.index())?);
        self.store(slot.index(), v)
    }
    fn bool_word(&mut self, v: Value) -> Value {
        self.b.ins().uextend(I64, v)
    }
    fn call(
        &mut self,
        reference: ir::FuncRef,
        tag: SiteTag<F>,
        args: &[Value],
    ) -> Result<Value, String> {
        let location =
            u32::try_from(self.tags.len() + 1).map_err(|_| "resource call-site budget")?;
        self.tags.push(tag);
        self.b.set_srcloc(ir::SourceLoc::new(location));
        let inst = self.b.ins().call(reference, args);
        self.b.set_srcloc(ir::SourceLoc::default());
        let [v] = self.b.inst_results(inst) else {
            return Err("resource fixture call result arity".into());
        };
        Ok(*v)
    }
    fn primitive(&mut self, op: Primitive, owner: usize, args: &[Value]) -> Result<Value, String> {
        if args.len() != op.runtime().1 {
            return Err("resource fixture runtime arity".into());
        }
        let tag = SiteTag {
            id: self.runtime_ids[op.index()].ok_or("missing required resource primitive id")?,
            target: op.target(),
            owner: Some(u16::try_from(owner).map_err(|_| "resource owner role overflow")?),
            block: self.block,
            instruction: self.instruction,
            arguments: vec![],
            owner_result: None,
        };
        let reference =
            self.runtime[op.index()].ok_or("missing required resource primitive ref")?;
        self.call(reference, tag, args)
    }
    fn binary(&mut self, op: BinOp, left: Value, right: Value) -> Result<Value, String> {
        use BinOp::*;
        Ok(match op {
            Add => {
                let v = self.b.ins().iadd(left, right);
                let ok = self
                    .b
                    .ins()
                    .icmp(IntCC::UnsignedGreaterThanOrEqual, v, left);
                self.require(ok);
                v
            }
            Sub => {
                let ok = self
                    .b
                    .ins()
                    .icmp(IntCC::UnsignedGreaterThanOrEqual, left, right);
                self.require(ok);
                self.b.ins().isub(left, right)
            }
            And | Or => {
                self.upper(left, 1);
                self.upper(right, 1);
                if op == And {
                    self.b.ins().band(left, right)
                } else {
                    self.b.ins().bor(left, right)
                }
            }
            Eq | Ne | Lt | Le | Gt | Ge => {
                let cc = match op {
                    Eq => IntCC::Equal,
                    Ne => IntCC::NotEqual,
                    Lt => IntCC::UnsignedLessThan,
                    Le => IntCC::UnsignedLessThanOrEqual,
                    Gt => IntCC::UnsignedGreaterThan,
                    Ge => IntCC::UnsignedGreaterThanOrEqual,
                    _ => unreachable!(),
                };
                let truth = self.b.ins().icmp(cc, left, right);
                self.bool_word(truth)
            }
            _ => return Err("unsupported resource fixture scalar operation".into()),
        })
    }
    fn reserve(
        &mut self,
        owner: usize,
        target: Value,
        success: ex::ScalarSlot,
        literal_zero: bool,
    ) -> Result<(), String> {
        self.upper(target, CAPACITY as i64);
        let token = self.handle(owner)?;
        let cap = self.primitive(Primitive::Cap, owner, &[token])?;
        self.upper(cap, CAPACITY as i64);
        // A typed literal-zero target is necessarily a no-op, regardless
        // of the current nonnegative capacity. Keep its actual Cap query,
        // but do not emit an unreachable Grow relocation that an optimizer
        // could erase. The fixed journal uses the dynamic helper target.
        if literal_zero {
            self.exact(target, 0);
            let yes = self.b.ins().iconst(I64, 1);
            return self.put_scalar(success, yes);
        }
        let enough = self
            .b
            .ins()
            .icmp(IntCC::UnsignedLessThanOrEqual, target, cap);
        let noop = self.b.create_block();
        let grow = self.b.create_block();
        let join = self.b.create_block();
        self.b.append_block_param(join, I64);
        self.b.ins().brif(enough, noop, &[], grow, &[]);
        self.b.switch_to_block(noop);
        let yes = self.b.ins().iconst(I64, 1);
        self.b.ins().jump(join, &[yes]);
        self.b.switch_to_block(grow);
        let result = self.primitive(Primitive::Grow, owner, &[token, target])?;
        let ok = self.equals(result, 0);
        let denied = self.equals(result, -7);
        let known = self.b.ins().bor(ok, denied);
        self.require(known);
        let word = self.bool_word(ok);
        self.b.ins().jump(join, &[word]);
        self.b.switch_to_block(join);
        let value = self.b.block_params(join)[0];
        self.put_scalar(success, value)
    }
    fn user_call(&mut self, call: &ex::Call) -> Result<(), String> {
        self.user_call_marked(call, None)
    }

    fn store_result(
        &mut self,
        index: usize,
        value: Value,
        location: Option<ir::SourceLoc>,
    ) -> Result<(), String> {
        if let Some(location) = location {
            self.b.set_srcloc(location);
        }
        let result = self.store(index, value);
        if location.is_some() {
            self.b.set_srcloc(ir::SourceLoc::default());
        }
        result
    }

    fn user_call_marked(
        &mut self,
        call: &ex::Call,
        location: Option<ir::SourceLoc>,
    ) -> Result<(), String> {
        let callee = self
            .frames
            .get(call.callee)
            .and_then(|frame| *frame)
            .ok_or("missing exact resource callee frame")?;
        if call.bindings.len() != callee.params.len() {
            return Err("resource call binding arity mismatch".into());
        }
        let mut args = Vec::new();
        let mut taken = BTreeMap::new();
        for (binding, param) in call
            .bindings
            .iter()
            .copied()
            .zip(callee.params.iter().copied())
        {
            if binding_index(binding) != param_index(param) {
                return Err("resource call formal slot mismatch".into());
            }
            let value = match (binding, param) {
                (ex::CallBinding::Copy { actual, .. }, ex::Parameter::Scalar { ty, .. }) => {
                    let v = self.scalar_value(actual)?;
                    self.canonical(v, ty);
                    v
                }
                (ex::CallBinding::Take { actual, formal }, ex::Parameter::Take(_)) => {
                    let v = self.handle(actual.index())?;
                    if taken.insert((formal.index(), actual.index()), v).is_some() {
                        return Err("duplicate resource take binding".into());
                    }
                    self.clear(actual.index())?;
                    v
                }
                (ex::CallBinding::Share { actual, .. }, ex::Parameter::Share(_))
                | (ex::CallBinding::Mut { actual, .. }, ex::Parameter::Mut(_)) => {
                    self.handle(actual.index())?
                }
                _ => return Err("resource call binding role mismatch".into()),
            };
            args.push(value);
        }
        let narrow =
            |index: usize| u16::try_from(index).map_err(|_| "resource role index overflow");
        let arguments = call
            .bindings
            .iter()
            .map(|binding| {
                Ok(match *binding {
                    ex::CallBinding::Copy { actual, .. } => match actual {
                        ex::ScalarOperand::Slot(slot) => {
                            ResourceFixtureArgument::ScalarSlot(narrow(slot.index())?)
                        }
                        ex::ScalarOperand::U8(v) => {
                            ResourceFixtureArgument::ScalarLiteral(u64::from(v))
                        }
                        ex::ScalarOperand::U64(v) => ResourceFixtureArgument::ScalarLiteral(v),
                        ex::ScalarOperand::Bool(v) => {
                            ResourceFixtureArgument::ScalarLiteral(u64::from(v))
                        }
                    },
                    ex::CallBinding::Take { actual, .. } => {
                        ResourceFixtureArgument::Take(narrow(actual.index())?)
                    }
                    ex::CallBinding::Share { actual, .. } => {
                        ResourceFixtureArgument::Share(narrow(actual.index())?)
                    }
                    ex::CallBinding::Mut { actual, .. } => {
                        ResourceFixtureArgument::Mut(narrow(actual.index())?)
                    }
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        let owner_result = match call.result {
            ex::CallResult::Owner { dest, .. } => Some(narrow(dest.index())?),
            _ => None,
        };
        let (function, id) = self
            .functions
            .get(call.callee)
            .copied()
            .flatten()
            .ok_or("resource call outside compiled closure")?;
        let tag = SiteTag {
            id,
            target: SiteTarget::Function(function),
            owner: None,
            block: self.block,
            instruction: self.instruction,
            arguments,
            owner_result,
        };
        let reference = self
            .locals
            .get(call.callee)
            .copied()
            .flatten()
            .ok_or("missing compiled resource callee reference")?;
        let result = self.call(reference, tag, &args)?;
        match call.result {
            ex::CallResult::Unit => {
                if location.is_some() {
                    return Err("unit resource return has no result store".into());
                }
                self.exact(result, 0);
            }
            ex::CallResult::Scalar(dest) => {
                self.canonical(result, self.scalar_type(dest.index())?);
                self.store_result(dest.index(), result, location)?;
            }
            ex::CallResult::Owner { dest, identity } => {
                let positive = self.b.ins().icmp_imm(IntCC::SignedGreaterThan, result, 0);
                self.require(positive);
                self.vacant(dest.index())?;
                match identity {
                    ex::CallIdentity::Transferred { formal, actual } => {
                        let token = *taken
                            .get(&(formal.index(), actual.index()))
                            .ok_or("missing transferred resource identity")?;
                        let equal = self.b.ins().icmp(IntCC::Equal, result, token);
                        self.require(equal);
                    }
                    ex::CallIdentity::Fresh => {
                        for i in 0..self.frame.slots.len() {
                            if matches!(self.frame.slots[i], ex::FrameSlot::Owner { .. }) {
                                let current = self.load(i)?;
                                let distinct = self.b.ins().icmp(IntCC::NotEqual, result, current);
                                self.require(distinct);
                            }
                        }
                    }
                }
                self.store_result(dest.index(), result, location)?;
            }
        }
        Ok(())
    }
    fn op(&mut self, op: &ex::Instruction) -> Result<(), String> {
        match *op {
            ex::Instruction::Copy { dest, value } => {
                let v = self.scalar_value(value)?;
                self.put_scalar(dest, v)?;
            }
            ex::Instruction::Binary {
                dest,
                op,
                left,
                right,
            } => {
                let a = self.scalar_value(left)?;
                let b = self.scalar_value(right)?;
                let v = self.binary(op, a, b)?;
                self.put_scalar(dest, v)?;
            }
            ex::Instruction::Not { dest, value } => {
                let v = self.scalar_value(value)?;
                self.upper(v, 1);
                let truth = self.equals(v, 0);
                let word = self.bool_word(truth);
                self.put_scalar(dest, word)?;
            }
            ex::Instruction::Create { dest } => {
                self.vacant(dest.index())?;
                let zero = self.zero();
                let token = self.primitive(Primitive::New, dest.index(), &[zero])?;
                let positive = self.b.ins().icmp_imm(IntCC::SignedGreaterThan, token, 0);
                self.require(positive);
                self.store(dest.index(), token)?;
            }
            ex::Instruction::Transfer { source, dest } => {
                let token = self.handle(source.index())?;
                self.vacant(dest.index())?;
                self.clear(source.index())?;
                self.store(dest.index(), token)?;
            }
            ex::Instruction::ReserveTo {
                owner,
                capacity,
                success,
            } => {
                let cap = self.scalar_value(capacity)?;
                self.reserve(
                    write_index(owner),
                    cap,
                    success,
                    capacity == ex::ScalarOperand::U64(0),
                )?;
            }
            ex::Instruction::Push {
                owner,
                byte,
                success,
            } => {
                let index = write_index(owner);
                let token = self.handle(index)?;
                let value = self.scalar_value(byte)?;
                self.upper(value, 255);
                let result = self.primitive(Primitive::Push, index, &[token, value])?;
                let ok = self.equals(result, 0);
                let full = self.equals(result, -4);
                let valid = self.b.ins().bor(ok, full);
                self.require(valid);
                let word = self.bool_word(ok);
                self.put_scalar(success, word)?;
            }
            ex::Instruction::Len { owner, dest } => {
                let index = read_index(owner);
                let token = self.handle(index)?;
                let len = self.primitive(Primitive::Len, index, &[token])?;
                self.upper(len, CAPACITY as i64);
                self.put_scalar(dest, len)?;
            }
            ex::Instruction::At { owner, index, dest } => {
                let role = read_index(owner);
                let token = self.handle(role)?;
                let offset = self.scalar_value(index)?;
                self.upper(offset, (CAPACITY - 1) as i64);
                let value = self.primitive(Primitive::Read, role, &[token, offset])?;
                self.upper(value, 255);
                self.put_scalar(dest, value)?;
            }
            ex::Instruction::Retire { owner } => {
                let token = self.handle(owner.index())?;
                let result = self.primitive(Primitive::Release, owner.index(), &[token])?;
                self.exact(result, 0);
                self.clear(owner.index())?;
            }
            ex::Instruction::Call(ref call) => self.user_call(call)?,
        }
        Ok(())
    }
    fn close(&mut self, close: &ex::CloseFrame) -> Result<(), String> {
        let (value, returned) = match close.result {
            ex::ReturnValue::Unit => (self.zero(), None),
            ex::ReturnValue::Scalar(value) => (self.scalar_value(value)?, None),
            ex::ReturnValue::Owner { owner, identity } => {
                if self.frame.return_identity != Some(identity) {
                    return Err("resource return identity mismatch".into());
                }
                let token = self.handle(owner.index())?;
                match identity {
                    ex::ReturnIdentity::TransferParam(param) => {
                        let original = *self
                            .incoming
                            .get(&param.index())
                            .ok_or("missing original taken parameter")?;
                        let same = self.b.ins().icmp(IntCC::Equal, token, original);
                        self.require(same);
                    }
                    ex::ReturnIdentity::Fresh => {
                        let taken = self
                            .frame
                            .params
                            .iter()
                            .filter_map(|p| {
                                if let ex::Parameter::Take(slot) = p {
                                    Some(slot.index())
                                } else {
                                    None
                                }
                            })
                            .collect::<Vec<_>>();
                        for param in taken {
                            let original = *self
                                .incoming
                                .get(&param)
                                .ok_or("missing original taken parameter")?;
                            let distinct = self.b.ins().icmp(IntCC::NotEqual, token, original);
                            self.require(distinct);
                        }
                    }
                }
                (token, Some(owner.index()))
            }
        };
        // There is no implicit release. Every nonreturned owning role
        // must already have been retired or transferred by the actual plan.
        for i in 0..self.frame.slots.len() {
            if matches!(self.frame.slots[i], ex::FrameSlot::Owner { .. }) && Some(i) != returned {
                self.vacant(i)?;
            }
        }
        let loans = close
            .loans
            .iter()
            .map(|loan| match loan {
                ex::LoanSlot::Shared(s) => s.index(),
                ex::LoanSlot::Exclusive(s) => s.index(),
            })
            .collect::<BTreeSet<_>>();
        let formal_loans = self
            .frame
            .params
            .iter()
            .filter_map(|p| match p {
                ex::Parameter::Share(s) => Some(s.index()),
                ex::Parameter::Mut(s) => Some(s.index()),
                _ => None,
            })
            .collect::<BTreeSet<_>>();
        if loans != formal_loans || loans.len() != close.loans.len() {
            return Err("resource closing loan roles mismatch".into());
        }
        for index in loans {
            self.handle(index)?;
            self.clear(index)?;
        }
        if let Some(index) = returned {
            self.clear(index)?;
        }
        self.b.ins().return_(&[value]);
        Ok(())
    }
}

fn lower_frame<F: Copy>(
    module: &mut ObjectModule,
    ctx: &mut cranelift_codegen::Context,
    frame: &ex::FramePlan,
    frames: &[ex::FramePlan],
    order: &[usize],
    functions: &[Option<(F, FuncId)>],
    runtime_ids: &[Option<FuncId>; 7],
) -> Result<Vec<SiteTag<F>>, String> {
    if frame.slots.is_empty()
        || frame.slots.len() > 256
        || frame.params.len() > 6
        || order.first() != Some(&frame.entry)
    {
        return Err("unsupported first resource fixture frame".into());
    }
    let locals = functions
        .iter()
        .map(|function| function.map(|(_, id)| module.declare_func_in_func(id, &mut ctx.func)))
        .collect::<Vec<_>>();
    let runtime = runtime_ids.map(|id| {
        id.map(|id| {
            let rf = module.declare_func_in_func(id, &mut ctx.func);
            // Fixed compiler-owned support object is linked in the same private
            // static model image; keep direct PC-relative calls only.
            ctx.func.dfg.ext_funcs[rf].colocated = true;
            rf
        })
    });
    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
    let slot = b.create_sized_stack_slot(ir::StackSlotData::new(
        ir::StackSlotKind::ExplicitSlot,
        (frame.slots.len() * 8) as u32,
        3,
    ));
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    let blocks = order
        .iter()
        .map(|id| (*id, b.create_block()))
        .collect::<BTreeMap<_, _>>();
    b.switch_to_block(entry);
    let args = b.block_params(entry).to_vec();
    let role_frames = frames
        .iter()
        .map(|frame| Some(frame.into()))
        .collect::<Vec<_>>();
    let mut lower = Lower {
        b,
        frame: frame.into(),
        frames: &role_frames,
        functions,
        locals: &locals,
        runtime_ids,
        runtime: &runtime,
        slot,
        blocks,
        incoming: BTreeMap::new(),
        tags: Vec::new(),
        block: 0,
        instruction: 0,
    };
    lower.initialize(frame.entry, args)?;
    for &id in order {
        lower.block = u16::try_from(id).map_err(|_| "resource CFG block index overflow")?;
        lower.b.switch_to_block(lower.blocks[&id]);
        let block = &frame.blocks[id];
        for (i, op) in block.instructions.iter().enumerate() {
            lower.instruction =
                u16::try_from(i).map_err(|_| "resource operation index overflow")?;
            lower.op(op)?;
        }
        lower.exit(&block.exit)?;
    }
    lower.b.seal_all_blocks();
    lower.b.finalize();
    Ok(lower.tags)
}

struct CapturedSite<F> {
    offset: u32,
    target: SiteTarget<F>,
    owner: Option<u16>,
    block: u16,
    instruction: u16,
    arguments: Vec<ResourceFixtureArgument>,
    owner_result: Option<u16>,
}

struct Captured<F> {
    function: F,
    frame_size: u32,
    slot_offset: u32,
    slot_words: u16,
    roles: Vec<ResourceFixtureRole>,
    parameter_slots: Vec<u16>,
    return_owner: Option<u16>,
    calls: Vec<CapturedSite<F>>,
    symbol: String,
    bytes: Vec<u8>,
}
fn target_id(f: &ir::Function, name: &ir::ExternalName) -> Result<u32, String> {
    let ir::ExternalName::User(name) = name else {
        return Err("non-user resource fixture call symbol".into());
    };
    let id = f
        .params
        .user_named_funcs()
        .get(*name)
        .ok_or("missing resource fixture external name")?;
    if id.namespace != 0 {
        return Err("unexpected resource fixture external namespace".into());
    }
    Ok(id.index)
}

fn capture<F: Copy>(
    function: F,
    symbol: &str,
    frame: &ex::FramePlan,
    order: &[usize],
    before: &ir::Function,
    code: &CompiledCode,
    tags: &[SiteTag<F>],
) -> Result<Captured<F>, String> {
    let narrow = |index: usize| u16::try_from(index).map_err(|_| "resource role index overflow");
    let mut returned = BTreeSet::new();
    for &id in order {
        if let ex::Exit::Close(close) = &frame.blocks[id].exit
            && let ex::ReturnValue::Owner { owner, .. } = close.result
        {
            returned.insert(narrow(owner.index())?);
        }
    }
    let return_owner = if frame.result == rp::ResultMode::Owner {
        if returned.len() != 1 {
            return Err("fixed resource fixture requires one returned owner role".into());
        }
        returned.first().copied()
    } else {
        if !returned.is_empty() {
            return Err("unexpected resource owner return role".into());
        }
        None
    };
    capture_roles(
        function,
        symbol,
        frame.into(),
        return_owner,
        before,
        code,
        tags,
    )
}

fn capture_roles<F: Copy>(
    function: F,
    symbol: &str,
    frame: RoleFrame<'_>,
    return_owner: Option<u16>,
    before: &ir::Function,
    code: &CompiledCode,
    tags: &[SiteTag<F>],
) -> Result<Captured<F>, String> {
    let mut slots = before.sized_stack_slots.iter();
    let (slot, data) = slots
        .next()
        .ok_or("missing resource fixture role storage")?;
    let slot_words =
        u16::try_from(frame.slots.len()).map_err(|_| "resource role count overflow")?;
    if slots.next().is_some()
        || data.kind != ir::StackSlotKind::ExplicitSlot
        || data.size != u32::from(slot_words) * 8
        || data.align_shift < 3
        || !code.dynamic_stackslot_offsets.is_empty()
        || code.sized_stackslot_offsets.len() != 1
        || code.frame_size > FRAME_LIMIT
    {
        return Err("unsupported compiled resource fixture role frame".into());
    }
    let slot_offset = *code
        .sized_stackslot_offsets
        .get(slot)
        .ok_or("missing compiled role slot")?;
    if !slot_offset.is_multiple_of(8)
        || slot_offset
            .checked_add(data.size)
            .is_none_or(|end| end > code.frame_size)
    {
        return Err("resource role slot outside compiled frame".into());
    }
    let narrow = |index: usize| u16::try_from(index).map_err(|_| "resource role index overflow");
    let parameter_slots = frame
        .params
        .iter()
        .map(|p| narrow(param_index(*p)))
        .collect::<Result<Vec<_>, _>>()?;
    // Every actual call has a compiler-owned unique CLIF source location
    // inserted at the exact scheduled plan operation. Do not recover site
    // associations by assuming relocation or source block ordering.
    let mut found = BTreeSet::new();
    for block in before.layout.blocks() {
        for inst in before.layout.block_insts(block) {
            let ir::InstructionData::Call {
                func_ref,
                opcode: ir::Opcode::Call,
                ..
            } = before.dfg.insts[inst]
            else {
                continue;
            };
            let loc = before.srcloc(inst).bits();
            let index = usize::try_from(
                loc.checked_sub(1)
                    .ok_or("missing resource CLIF call location")?,
            )
            .map_err(|_| "resource call location overflow")?;
            let tag = tags
                .get(index)
                .ok_or("unknown resource CLIF call location")?;
            if !found.insert(index)
                || target_id(before, &before.dfg.ext_funcs[func_ref].name)? != tag.id.as_u32()
            {
                return Err("resource CLIF call identity differs from role plan".into());
            }
        }
    }
    if found.len() != tags.len() {
        return Err("missing resource CLIF call identity".into());
    }

    let caller = code.code_buffer();
    let mut relocs = code.buffer.relocs().iter().collect::<Vec<_>>();
    relocs.sort_unstable_by_key(|r| r.offset);
    if relocs.len() != tags.len() {
        return Err("resource fixture finalized call count differs from role plan".into());
    }
    let mut previous = None;
    let mut captured_tags = BTreeSet::new();
    let mut calls = Vec::new();
    for reloc in relocs {
        let FinalizedRelocTarget::ExternalName(name) = &reloc.target else {
            return Err("unexpected resource fixture relocation target".into());
        };
        let site = reloc
            .offset
            .checked_sub(1)
            .ok_or("resource relocation lacks opcode")?;
        let end = site
            .checked_add(5)
            .ok_or("resource relocation extent overflow")?;
        let at = usize::try_from(site).map_err(|_| "resource call offset overflow")?;
        let mut locs = code
            .buffer
            .get_srclocs_sorted()
            .iter()
            .filter(|loc| loc.start <= site && end <= loc.end);
        let loc = locs
            .next()
            .ok_or("resource direct call not bound to finalized source location")?;
        if locs.next().is_some() {
            return Err("ambiguous finalized resource call location".into());
        }
        let index = usize::try_from(
            loc.loc
                .bits()
                .checked_sub(1)
                .ok_or("missing resource call tag location")?,
        )
        .map_err(|_| "resource call tag overflow")?;
        let tag = tags
            .get(index)
            .ok_or("unknown finalized resource call tag")?;
        if reloc.kind != Reloc::X86CallPCRel4
            || reloc.addend != -4
            || caller
                .get(at..at + 5)
                .is_none_or(|b| b != [0xe8, 0, 0, 0, 0])
            || previous.is_some_and(|last| site < last + 5)
            || target_id(before, name)? != tag.id.as_u32()
            || !captured_tags.insert(index)
        {
            return Err(format!(
                "invalid exact resource direct call relocation: {reloc:?}"
            ));
        }
        previous = Some(site);
        calls.push(CapturedSite {
            offset: site,
            target: tag.target,
            owner: tag.owner,
            block: tag.block,
            instruction: tag.instruction,
            arguments: tag.arguments.clone(),
            owner_result: tag.owner_result,
        });
    }
    if captured_tags.len() != tags.len() {
        return Err("missing finalized resource call site".into());
    }
    Ok(Captured {
        function,
        frame_size: code.frame_size,
        slot_offset,
        slot_words,
        roles: frame.slots.iter().copied().map(role).collect(),
        parameter_slots,
        return_owner,
        calls,
        symbol: symbol.to_owned(),
        bytes: caller.to_vec(),
    })
}
impl<F> Captured<F> {
    fn bind(&self, image: &[u8], linked: bool) -> Result<(), String> {
        let file = ElfFile64::<cranelift_object::object::Endianness>::parse(image)
            .map_err(|e| e.to_string())?;
        let mut symbols = file
            .symbols()
            .filter(|s| s.name() == Ok(self.symbol.as_str()));
        let f = symbols
            .next()
            .ok_or("missing exact resource fixture function")?;
        if symbols.next().is_some()
            || !f.is_definition()
            || f.is_global() != (self.symbol == "rable_main")
            || f.kind() != SymbolKind::Text
        {
            return Err("resource fixture function symbol identity mismatch".into());
        }
        let section = file
            .section_by_index(
                f.section_index()
                    .ok_or("missing resource function section")?,
            )
            .map_err(|e| e.to_string())?;
        let actual = section
            .data_range(f.address(), f.size())
            .map_err(|e| e.to_string())?
            .ok_or("resource function outside its section")?;
        if actual.len() != self.bytes.len() {
            return Err("resource fixture function size mismatch".into());
        }
        let mut expected = self.bytes.clone();
        if linked {
            // The exact independent observer checks actual linked call
            // targets. Only their compiler-identified displacement bytes
            // may differ from the captured compiled function.
            for site in &self.calls {
                let start = usize::try_from(site.offset)
                    .map_err(|_| "resource offset overflow")?
                    .checked_add(1)
                    .ok_or("resource offset overflow")?;
                let end = start
                    .checked_add(4)
                    .ok_or("resource call extent overflow")?;
                expected
                    .get_mut(start..end)
                    .ok_or("call outside captured resource code")?
                    .copy_from_slice(
                        actual
                            .get(start..end)
                            .ok_or("call outside linked resource code")?,
                    );
            }
        }
        if actual != expected {
            return Err(
                "resource fixture function bytes differ from captured compiler output".into(),
            );
        }
        Ok(())
    }
}

#[cfg(test)]
impl Captured<ResourceFixtureFunction> {
    fn into_fixed(self) -> Result<ResourceFixtureFrame, String> {
        Ok(ResourceFixtureFrame {
            function: self.function,
            frame_size: self.frame_size,
            slot_offset: self.slot_offset,
            slot_words: self.slot_words,
            roles: self.roles,
            parameter_slots: self.parameter_slots,
            return_owner: self.return_owner,
            calls: self
                .calls
                .into_iter()
                .map(|site| {
                    Ok(ResourceFixtureSite {
                        offset: site.offset,
                        target: match site.target {
                            SiteTarget::Function(function) => {
                                ResourceFixtureTarget::Function(function)
                            }
                            SiteTarget::Primitive(primitive) => {
                                ResourceFixtureTarget::Primitive(primitive)
                            }
                            SiteTarget::Ordinary { .. } => {
                                return Err(
                                    "ordinary companion is outside legacy resource fixture".into(),
                                );
                            }
                        },
                        owner: site.owner,
                        block: site.block,
                        instruction: site.instruction,
                        arguments: site.arguments,
                        owner_result: site.owner_result,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?,
        })
    }
}

#[cfg(test)]
fn object(
    prepared: &PreparedClosedResourcePlan<'_>,
) -> Result<(Vec<u8>, Vec<Captured<ResourceFixtureFunction>>), String> {
    let plan = prepared.verified_plan().plan();
    // This first private machine witness is deliberately the exact checked
    // record-builder program, not an arbitrary resource ABI consumer.
    let expected = rp::lower_source(
        &rable_syntax::parse(JOURNAL).map_err(|why| format!("fixture source parse: {why:?}"))?,
    )
    .map_err(|why| format!("fixture source lowering: {why:?}"))?;
    if plan.source() != &expected
        || prepared.capacity_limit() != CAPACITY
        || prepared.owner_limit() != 4
        || plan.frames().len() != 7
        || plan.source().functions[plan.entry()].name != "main"
        || prepared.required_primitives()
            != &PRIMITIVES
                .into_iter()
                .map(Primitive::requirement)
                .collect::<BTreeSet<_>>()
    {
        return Err("private resource fixture is not the exact sealed record-builder plan".into());
    }
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(
            isa,
            "rable-private-closed-resource",
            default_libcall_names(),
        )
        .map_err(|e| e.to_string())?,
    );
    let mut functions = Vec::new();
    let mut signatures = Vec::new();
    let mut names = Vec::new();
    for (i, (f, frame)) in plan
        .source()
        .functions
        .iter()
        .zip(plan.frames())
        .enumerate()
    {
        let (kind, symbol) = function(&f.name)?;
        if (i == plan.entry()) != (symbol == "rable_main")
            || frame.params.len() > 6
            || names.contains(&symbol)
        {
            return Err("unsupported exact resource frame ABI".into());
        }
        let mut sig = ir::Signature::new(isa::CallConv::SystemV);
        sig.params = vec![ir::AbiParam::new(I64); frame.params.len()];
        sig.returns.push(ir::AbiParam::new(I64));
        let linkage = if i == plan.entry() {
            Linkage::Export
        } else {
            Linkage::Local
        };
        let id = module
            .declare_function(symbol, linkage, &sig)
            .map_err(|e| e.to_string())?;
        functions.push(Some((kind, id)));
        signatures.push(sig);
        names.push(symbol);
    }
    let mut runtime = Vec::new();
    for op in PRIMITIVES {
        let (name, arity) = op.runtime();
        let mut sig = ir::Signature::new(isa::CallConv::SystemV);
        sig.params = vec![ir::AbiParam::new(I64); arity];
        sig.returns.push(ir::AbiParam::new(I64));
        runtime.push(Some(
            module
                .declare_function(name, Linkage::Import, &sig)
                .map_err(|e| e.to_string())?,
        ));
    }
    let runtime_ids: [Option<FuncId>; 7] = runtime
        .try_into()
        .map_err(|_| "missing exact resource runtime symbols")?;
    let mut captured = Vec::new();
    for (i, frame) in plan.frames().iter().enumerate() {
        let (kind, id) = functions[i].ok_or("missing fixed resource fixture definition")?;
        let order = prepared
            .frame_schedule(i)
            .ok_or("missing exact resource block schedule")?;
        let mut ctx = module.make_context();
        ctx.func = ir::Function::with_name_signature(
            ir::UserFuncName::user(0, id.as_u32()),
            signatures[i].clone(),
        );
        let tags = lower_frame(
            &mut module,
            &mut ctx,
            frame,
            plan.frames(),
            order,
            &functions,
            &runtime_ids,
        )?;
        let before = ctx.func.clone();
        ctx.verify(module.isa()).map_err(|e| e.to_string())?;
        module
            .define_function(id, &mut ctx)
            .map_err(|e| e.to_string())?;
        let code = ctx
            .compiled_code()
            .ok_or("missing compiled resource frame")?;
        captured.push(capture(kind, names[i], frame, order, &before, code, &tags)?);
    }
    let object = module.finish().emit().map_err(|e| e.to_string())?;
    buffer_link::validate_object(
        &object,
        &PRIMITIVES.into_iter().map(|op| op.runtime().0).collect(),
        &["rable_main"].into(),
    )?;
    for f in &captured {
        f.bind(&object, false)?;
    }
    Ok((object, captured))
}

// Private test-only proof/bytes/metadata pairing. No caller path or
// outside object; retain the exact original linked image for the controlled
// test gate, never restore it from bytes or publish it.
#[cfg(test)]
struct PreparedFixture<'p, 'proof> {
    proof: &'p PreparedClosedResourcePlan<'proof>,
    bytes: Vec<u8>,
    frames: Vec<ResourceFixtureFrame>,
    directory: tempfile::TempDir,
    path: std::path::PathBuf,
}

fn read_fixture_image(path: &Path) -> Result<Vec<u8>, String> {
    // Bound every read independently of compiler output. Reject symlinks
    // and nonregular files, and check the actual complete byte count.
    use std::io::Read;
    const MAX_IMAGE: u64 = 16 * 1024 * 1024;
    if !fs::symlink_metadata(path)
        .map_err(|e| e.to_string())?
        .is_file()
    {
        return Err("private resource fixture is not a regular file".into());
    }
    let file = fs::File::open(path).map_err(|e| e.to_string())?;
    let meta = file.metadata().map_err(|e| e.to_string())?;
    if !meta.is_file() || meta.len() > MAX_IMAGE {
        return Err("private resource fixture image outside budget".into());
    }
    let mut bytes = Vec::new();
    file.take(MAX_IMAGE + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes.len() as u64 != meta.len() || bytes.len() as u64 > MAX_IMAGE {
        return Err("private resource fixture image outside budget or changed length".into());
    }
    Ok(bytes)
}

#[cfg(test)]
fn prepare_fixture<'p, 'proof>(
    proof: &'p PreparedClosedResourcePlan<'proof>,
) -> Result<PreparedFixture<'p, 'proof>, String> {
    let (object, captured) = object(proof)?;
    let runtime = buffer_link::compile_buffer_runtime(false, false)?;
    let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
    let output = directory.path().join("model-only-resource");
    link_parts(&object, Some(&runtime), None, &output)?;
    let bytes = read_fixture_image(&output)?;
    let path = fs::canonicalize(&output).map_err(|e| e.to_string())?;
    for f in &captured {
        f.bind(&bytes, true)?;
    }
    let fixture = PreparedFixture {
        proof,
        bytes,
        frames: captured
            .into_iter()
            .map(Captured::into_fixed)
            .collect::<Result<Vec<_>, _>>()?,
        directory,
        path,
    };
    fixture.check_bytes()?;
    Ok(fixture)
}
#[cfg(test)]
impl PreparedFixture<'_, '_> {
    fn check_bytes(&self) -> Result<(), String> {
        if fs::canonicalize(&self.path).map_err(|e| e.to_string())? != self.path
            || self.path.parent()
                != Some(
                    fs::canonicalize(self.directory.path())
                        .map_err(|e| e.to_string())?
                        .as_path(),
                )
            || read_fixture_image(&self.path)? != self.bytes
        {
            return Err(
                "private resource candidate changed or escaped its temporary directory".into(),
            );
        }
        Ok(())
    }

    fn observe(
        &self,
        schedule: &[ResourceFixtureAllocation],
    ) -> Result<ResourceFixtureObservation, String> {
        if self.proof.verified_plan().plan().frames().len() != self.frames.len() {
            return Err("private resource fixture frame binding changed".into());
        }
        self.check_bytes()?;
        let observed = model_closed_resource_fixture_elf(&self.bytes, FUEL, &self.frames, schedule);
        self.check_bytes()?;
        observed
    }
}

#[cfg(test)]
pub(crate) use graph::{FixedMixedModel, FixedRecordModel};
