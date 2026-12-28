//! Own O0 canonical mixed caller, restricted to the exact existing K1
//! fixture and retained full canonical resource proof. The separate pure
//! companion has its own original proof-selected wrapper. Unlinked bytes,
//! no runtime implementation, legacy graph conversion, object, or host.
use super::super::mixed_lower::{MixedPlan, plan_mixed};
use super::super::resource_abi::PrimitiveAbi;
use super::super::selected_companion::CompanionEmission;
use super::super::word_width::{Signedness, Width, WordKind};
use super::{AsmError, Assembler, Condition, FrameLayout, Label, Register, StackSlot};
use rable_logic::{ClosedResourcePrimitive as P, canonical_resource::VerifiedCanonicalResource};
use rable_mir::{
    canonical_program::CallSite,
    resource_execution::{self as ex, CanonicalInstruction},
    resource_program as rp,
};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
fn err(reason: &str) -> String {
    format!("private own O0 mixed caller: {reason}")
}
fn asm<T>(result: Result<T, AsmError>) -> R<T> {
    result.map_err(|why| err(&why.to_string()))
}
const A: Register = Register::Rax;
const C: Register = Register::Rcx;
const D: Register = Register::Rdx;
const FIRST: Register = Register::Rdi;
const SECOND: Register = Register::Rsi;
const U64_KIND: WordKind = WordKind::Integer {
    width: Width::W64,
    sign: Signedness::Unsigned,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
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
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct Relocation {
    pub(in super::super) caller: usize,
    pub(in super::super) block: usize,
    pub(in super::super) operation: usize,
    pub(in super::super) target: Target,
    pub(in super::super) opcode_offset: usize,
    pub(in super::super) return_offset: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct InstructionRange {
    pub(in super::super) operation: usize,
    pub(in super::super) start: usize,
    pub(in super::super) end: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in super::super) struct BlockRange {
    pub(in super::super) block: usize,
    pub(in super::super) start: usize,
    pub(in super::super) instructions: Vec<InstructionRange>,
    pub(in super::super) exit_start: usize,
    pub(in super::super) end: usize,
}
/// Retains the exact canonical resource proof; cannot be passed to the
/// ordinary local linker (which would discard the external-call catalog).
#[derive(Debug)]
pub(in super::super) struct MixedCaller<'r, 'p, 'g> {
    proof: &'r VerifiedCanonicalResource<'p, 'g>,
    bytes: Vec<u8>,
    relocations: Vec<Relocation>,
    layout: FrameLayout,
    slot_offset: u32,
    function: usize,
    roles: Vec<ex::FrameSlot>,
    blocks: Vec<BlockRange>,
}
impl<'r, 'p, 'g> MixedCaller<'r, 'p, 'g> {
    pub(in super::super) fn proof(&self) -> &'r VerifiedCanonicalResource<'p, 'g> {
        self.proof
    }
    pub(in super::super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(in super::super) fn relocations(&self) -> &[Relocation] {
        &self.relocations
    }
    pub(in super::super) fn layout(&self) -> FrameLayout {
        self.layout
    }
    pub(in super::super) fn slot_offset(&self) -> u32 {
        self.slot_offset
    }
    pub(in super::super) fn function(&self) -> usize {
        self.function
    }
    pub(in super::super) fn roles(&self) -> &[ex::FrameSlot] {
        &self.roles
    }
    pub(in super::super) fn blocks(&self) -> &[BlockRange] {
        &self.blocks
    }
}

struct Emitter<'a, 'r, 'p, 'g> {
    plan: &'a MixedPlan<'r, 'p, 'g>,
    body: Assembler,
    relocations: Vec<Relocation>,
    consumed: BTreeSet<usize>,
    pure_seen: bool,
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
        let Some(ex::FrameSlot::Scalar { slot, ty, .. }) = self.plan.frame().slots.get(local)
        else {
            return Err(err("non-scalar original local"));
        };
        if slot.index() != local {
            return Err(err("original scalar slot ID differs"));
        }
        Ok((self.plan.role(local)?, *ty))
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
        if !matches!(self.plan.frame().slots.get(id),Some(ex::FrameSlot::Owner{slot,mutable:m}) if slot.index()==id && (!mutable||*m))
        {
            return Err(err("original owner role differs"));
        }
        self.plan.role(id)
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
    fn read_owner(owner: ex::ReadAccess) -> R<usize> {
        match owner {
            ex::ReadAccess::Owned(owner) => Ok(owner.index()),
            _ => Err(err("borrowed read outside exact single resource frame")),
        }
    }
    fn write_owner(owner: ex::WriteAccess) -> R<usize> {
        match owner {
            ex::WriteAccess::Owned(owner) => Ok(owner.index()),
            _ => Err(err("borrowed write outside exact single resource frame")),
        }
    }
    fn runtime(&mut self, block: usize, operation: usize, primitive: P, owner: usize) -> R<()> {
        let (site, planned) = self
            .plan
            .primitive_sites()
            .iter()
            .enumerate()
            .find(|(_, s)| s.block == block && s.operation == operation && s.primitive == primitive)
            .ok_or_else(|| err("runtime call not in exact original site catalog"))?;
        if planned.owner != Some(owner) || !self.consumed.insert(site) {
            return Err(err("runtime call owner or source cardinality differs"));
        }
        let spec = PrimitiveAbi::new(primitive);
        let opcode_offset = self.body.position();
        asm(self.body.emit(&[0xe8, 0, 0, 0, 0]))?;
        self.relocations.push(Relocation {
            caller: self.plan.frame().function,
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
            ex::Instruction::ReserveTo {
                owner,
                capacity,
                success,
            } => {
                let id = Self::write_owner(owner)?;
                self.scalar_as(capacity, rp::ScalarType::U64)?;
                self.upper(64)?;
                asm(self.body.store(self.plan.scratch(), A))?;
                self.owner_arg(id, true)?;
                self.runtime(block, operation, P::Capacity, id)?;
                self.upper(64)?;
                if capacity == ex::ScalarOperand::U64(0) {
                    asm(self.body.mov_imm(A, 1))?;
                } else {
                    let no_grow = asm(self.body.new_label())?;
                    let done = asm(self.body.new_label())?;
                    asm(self.body.load(C, self.plan.scratch()))?;
                    asm(self.body.cmp(C, A))?;
                    asm(self.body.jcc(Condition::BelowEq, no_grow))?;
                    self.owner_arg(id, true)?;
                    asm(self.body.load(SECOND, self.plan.scratch()))?;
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
                asm(self.body.store(self.plan.scratch(), A))?;
                self.owner_arg(id, true)?;
                asm(self.body.load(SECOND, self.plan.scratch()))?;
                self.runtime(block, operation, P::Push, id)?;
                self.try_status(-4)?;
                self.scalar_store(success, rp::ScalarType::Bool)
            }
            ex::Instruction::Len { owner, dest } => {
                let id = Self::read_owner(owner)?;
                self.owner_arg(id, false)?;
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
            _ => Err(err("unsupported resource operation in fixed mixed source")),
        }
    }
    fn pure(
        &mut self,
        block: usize,
        operation: usize,
        source: &ex::PureCallPlan,
        selected: usize,
    ) -> R<()> {
        if self.pure_seen
            || source != self.plan.pure()
            || source.site.caller != self.plan.frame().function
            || source.site.block != block
            || source.site.operation != operation
            || source.params != [rp::ScalarType::U64]
            || source.result != rp::ScalarType::U64
        {
            return Err(err(
                "ordinary call differs from exact original source binding",
            ));
        }
        let [arg] = source.args.as_slice() else {
            return Err(err("ordinary argument arity differs"));
        };
        let (dest, kind) = self.scalar_slot(source.dest.index())?;
        if kind != rp::ScalarType::U64 {
            return Err(err("ordinary result destination differs"));
        }
        self.scalar_as(*arg, rp::ScalarType::U64)?;
        asm(self.body.mov_reg(FIRST, A))?;
        let opcode_offset = self.body.position();
        asm(self.body.emit(&[0xe8, 0, 0, 0, 0]))?;
        let return_offset = self.body.position();
        // Full status check, with no role writes between return and result
        // store. RDX is never normalized, moved through a narrow register,
        // or overwritten by the status/branch instructions.
        self.exact(0)?;
        let result_store = self.body.position();
        asm(self.body.store(dest, D))?;
        let result_store_end = self.body.position();
        self.pure_seen = true;
        self.relocations.push(Relocation {
            caller: self.plan.frame().function,
            block,
            operation,
            target: Target::Pure {
                source: source.site,
                selected,
                dest: source.dest.index(),
                result_store,
                result_store_end,
            },
            opcode_offset,
            return_offset,
        });
        Ok(())
    }
    fn close(&mut self, close: &ex::CloseFrame) -> R<()> {
        if !close.loans.is_empty() {
            return Err(err("loans outside exact mixed frame"));
        }
        let ex::ReturnValue::Scalar(value) = close.result else {
            return Err(err("non-scalar mixed exit"));
        };
        self.scalar_as(value, rp::ScalarType::U64)?;
        asm(self.body.store(self.plan.scratch(), A))?;
        for (id, role) in self.plan.frame().slots.iter().enumerate() {
            match role {
                ex::FrameSlot::Owner { .. } => self.vacant(id)?,
                ex::FrameSlot::Scalar { .. } => {}
                _ => return Err(err("unexpected loan role in fixed mixed frame")),
            }
        }
        asm(self.body.load(A, self.plan.scratch()))?;
        // Existing resource decoder requires explicit restoration before
        // the ordinary RBP epilogue.
        let mut add = [0x48, 0x81, 0xc4, 0, 0, 0, 0];
        add[3..].copy_from_slice(&self.plan.layout().frame_bytes().to_le_bytes());
        asm(self.body.emit(&add))?;
        asm(self.body.epilogue())
    }
}

pub(in super::super) fn emit_mixed_caller<'r, 'p, 'g>(
    proof: &'r VerifiedCanonicalResource<'p, 'g>,
    companion: &CompanionEmission<'_, '_>,
) -> R<MixedCaller<'r, 'p, 'g>> {
    let plan = plan_mixed(proof)?;
    let pure = plan.pure();
    if !std::ptr::eq(plan.proof(), proof)
        || !std::ptr::eq(companion.verified(), proof.pure())
        || !std::ptr::eq(companion.graph(), proof.graph())
        || companion.site() != pure.site
        || companion.symbol() != crate::canonical_mixed_native::SYMBOL
        || companion.canonical_ids().get(&companion.selected()) != Some(&pure.site.callee)
        || companion.formals().len() != 1
        || companion.formals()[0].kind != U64_KIND
        || companion.result() != U64_KIND
    {
        return Err(err(
            "selected scalar companion is not the exact original pure proof/site",
        ));
    }
    let mut emitter = Emitter {
        plan: &plan,
        body: Assembler::new(),
        relocations: Vec::new(),
        consumed: BTreeSet::new(),
        pure_seen: false,
    };
    let frame = plan.frame();
    asm(emitter.body.prologue(plan.layout()))?;
    // Roles physically start zero; scalar source definite initialization
    // remains an independent proof obligation.
    asm(emitter.body.mov_imm(A, 0))?;
    for id in 0..frame.slots.len() {
        asm(emitter.body.store(plan.role(id)?, A))?;
    }
    let mut labels: BTreeMap<usize, Label> = BTreeMap::new();
    for &block in plan.order() {
        if labels
            .insert(block, asm(emitter.body.new_label())?)
            .is_some()
        {
            return Err(err("duplicate exact source block"));
        }
    }
    if plan.order().first() != Some(&frame.entry) {
        return Err(err("source entry is not first scheduled block"));
    }
    let label = |id| {
        labels
            .get(&id)
            .copied()
            .ok_or_else(|| err("source branch target absent"))
    };
    let mut blocks = Vec::new();
    for &block in plan.order() {
        let source = frame
            .blocks
            .get(block)
            .ok_or_else(|| err("original block absent"))?;
        asm(emitter.body.bind(label(block)?))?;
        let start = emitter.body.position();
        let mut instructions = Vec::new();
        for (operation, instruction) in source.instructions.iter().enumerate() {
            let start = emitter.body.position();
            match instruction {
                CanonicalInstruction::Resource(r) => emitter.resource(block, operation, r)?,
                CanonicalInstruction::PureCall(p) => {
                    emitter.pure(block, operation, p, companion.selected())?
                }
            }
            let end = emitter.body.position();
            if end <= start {
                return Err(err("empty source instruction emission"));
            }
            instructions.push(InstructionRange {
                operation,
                start,
                end,
            });
        }
        let exit_start = emitter.body.position();
        match &source.exit {
            ex::Exit::Goto(to) => asm(emitter.body.jmp(label(*to)?))?,
            ex::Exit::Branch {
                condition,
                then_block,
                else_block,
            } => {
                emitter.scalar_as(*condition, rp::ScalarType::Bool)?;
                emitter.compare(0)?;
                asm(emitter.body.jcc(Condition::Ne, label(*then_block)?))?;
                asm(emitter.body.jmp(label(*else_block)?))?;
            }
            ex::Exit::Close(close) => emitter.close(close)?,
        }
        blocks.push(BlockRange {
            block,
            start,
            instructions,
            exit_start,
            end: emitter.body.position(),
        });
    }
    if emitter.consumed.len() != plan.primitive_sites().len() || !emitter.pure_seen {
        return Err(err("original runtime/pure site coverage differs"));
    }
    let relocations = emitter.relocations;
    let bytes = asm(emitter.body.finish())?;
    for r in &relocations {
        if r.return_offset != r.opcode_offset + 5
            || bytes.get(r.opcode_offset..r.return_offset) != Some(&[0xe8, 0, 0, 0, 0])
        {
            return Err(err("finalized exact E8 placeholder differs"));
        }
        if let Target::Pure {
            result_store,
            result_store_end,
            ..
        } = r.target
        {
            if result_store < r.return_offset
                || rable_semantics::capture_canonical_mixed_result_store(
                    &bytes,
                    u32::try_from(result_store).map_err(|_| err("result store offset"))?,
                    u32::try_from(result_store_end).map_err(|_| err("result store extent"))?,
                )? != result_store as u32
            {
                return Err(err("independently decoded pure result store differs"));
            }
        }
    }
    let slot_offset = i32::try_from(plan.layout().frame_bytes())
        .map_err(|_| err("frame size"))?
        .checked_add(plan.observer_offset(0)?)
        .and_then(|n| u32::try_from(n).ok())
        .ok_or_else(|| err("observer slot base differs"))?;
    if slot_offset != plan.role_offset()? {
        return Err(err("observer role base mismatch"));
    }
    Ok(MixedCaller {
        proof,
        bytes,
        relocations,
        layout: plan.layout(),
        slot_offset,
        function: frame.function,
        roles: frame.slots.clone(),
        blocks,
    })
}

#[cfg(test)]
mod tests {
    use super::super::super::selected_companion::emit_selected_companion;
    use super::*;
    use rable_logic::canonical_pure::verify_canonical_pure;
    use rable_logic::canonical_resource::verify_canonical_resource;
    use rable_mir::canonical_program::{CallKind, lower_source};

    #[test]
    fn exact_original_mixed_caller_all_runtime_and_pure_sites() {
        let graph = lower_source(crate::canonical_mixed_native::MIXED_SOURCE).unwrap();
        let pure = verify_canonical_pure(&graph).unwrap();
        let proof = verify_canonical_resource(&pure).unwrap();
        let site = *graph
            .calls()
            .iter()
            .find(|s| s.kind == CallKind::ResourceToPure)
            .unwrap();
        let companion = emit_selected_companion(&pure, site).unwrap();
        let mixed = emit_mixed_caller(&proof, &companion).unwrap();
        let second = emit_mixed_caller(&proof, &companion).unwrap();
        assert!(std::ptr::eq(mixed.proof(), &proof));
        assert_eq!(mixed.function(), 1);
        assert_eq!(mixed.bytes(), second.bytes());
        assert_eq!(mixed.relocations(), second.relocations());
        let plan = plan_mixed(&proof).unwrap();
        assert_eq!(mixed.roles(), plan.frame().slots);
        assert_eq!(mixed.layout(), plan.layout());
        assert_eq!(mixed.slot_offset(), plan.role_offset().unwrap());
        assert_eq!(
            mixed.blocks().iter().map(|b| b.block).collect::<Vec<_>>(),
            plan.order()
        );
        assert_eq!(mixed.relocations().len(), plan.primitive_sites().len() + 1);
        let mut used = BTreeSet::new();
        let mut pure_calls = 0;
        for import in mixed.relocations() {
            assert_eq!(import.caller, mixed.function());
            assert_eq!(import.return_offset, import.opcode_offset + 5);
            let block = mixed
                .blocks()
                .iter()
                .find(|b| b.block == import.block)
                .unwrap();
            let instruction = &block.instructions[import.operation];
            assert!(
                import.opcode_offset >= instruction.start
                    && import.return_offset <= instruction.end
            );
            assert_eq!(
                &mixed.bytes()[import.opcode_offset..import.return_offset],
                &[0xe8, 0, 0, 0, 0]
            );
            match import.target {
                Target::Runtime {
                    primitive,
                    owner,
                    site,
                    grow_if_needed,
                } => {
                    let source = &plan.primitive_sites()[site];
                    assert!(used.insert(site));
                    assert_eq!(
                        (
                            source.block,
                            source.operation,
                            source.primitive,
                            source.owner
                        ),
                        (
                            import.block,
                            import.operation,
                            primitive.semantic(),
                            Some(owner)
                        )
                    );
                    assert_eq!(grow_if_needed, primitive.semantic() == P::Grow);
                }
                Target::Pure {
                    source,
                    selected,
                    dest,
                    result_store,
                    result_store_end,
                } => {
                    pure_calls += 1;
                    assert_eq!(source, site);
                    assert_eq!(selected, companion.selected());
                    assert_eq!(dest, plan.pure().dest.index());
                    let mut expected = vec![0x48, 0x89, 0x95];
                    expected.extend(plan.observer_offset(dest).unwrap().to_le_bytes());
                    assert_eq!(&mixed.bytes()[result_store..result_store_end], expected);
                    let mut status = vec![0x48, 0xb9];
                    status.extend(0u64.to_le_bytes());
                    status.extend([0x48, 0x39, 0xc8, 0x0f, 0x84, 0x02, 0, 0, 0, 0x0f, 0x0b]);
                    assert_eq!(&mixed.bytes()[import.return_offset..result_store], status);
                }
            }
        }
        assert_eq!(pure_calls, 1);
        assert_eq!(used.len(), plan.primitive_sites().len());
        let mut epilogue = vec![0x48, 0x81, 0xc4];
        epilogue.extend(mixed.layout().frame_bytes().to_le_bytes());
        epilogue.extend([0x48, 0x89, 0xec, 0x5d, 0xc3]);
        assert_eq!(
            mixed
                .bytes()
                .windows(epilogue.len())
                .filter(|w| *w == epilogue)
                .count(),
            plan.order()
                .iter()
                .filter(|&&b| matches!(&plan.frame().blocks[b].exit, ex::Exit::Close(_)))
                .count()
        );
    }

    #[test]
    fn same_source_different_ordinary_proof_cannot_authorize_companion() {
        let graph = lower_source(crate::canonical_mixed_native::MIXED_SOURCE).unwrap();
        let pure = verify_canonical_pure(&graph).unwrap();
        let proof = verify_canonical_resource(&pure).unwrap();
        let equal_but_different_pure = verify_canonical_pure(&graph).unwrap();
        let site = *graph
            .calls()
            .iter()
            .find(|s| s.kind == CallKind::ResourceToPure)
            .unwrap();
        let wrong = emit_selected_companion(&equal_but_different_pure, site).unwrap();
        assert!(emit_mixed_caller(&proof, &wrong).is_err());
    }
}
