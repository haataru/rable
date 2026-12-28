//! Whole private own-O0 byte-resource emission. Rebuild the plan from the
//! original sealed graph; resource fragments use only its exact ABI catalog.
//! This produces unlinked text and evidence, not an executable or admission.
use super::abi::ScalarWord;
use super::asm::resource::ResourceAssembler;
use super::asm::{AsmError, Assembler, Condition, FrameLayout, Label, Register};
use super::resource_abi::{Phase, PrimitiveAbi, ResourceAbi, ResourceFrame, RoleSlot, SiteKind};
use super::resource_lower::{Exit, Frame, Operation, ScalarValue, plan_resource};
use rable_logic::PreparedBoundedResourceGraph;
use rable_mir::{BinOp, resource_execution as ex, resource_program as rp};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
fn err(reason: &str) -> String {
    format!("private O0 resource emission: {reason}")
}
fn asm<T>(result: Result<T, AsmError>) -> R<T> {
    result.map_err(|why| format!("O0 resource scalar assembler: {why:?}"))
}
const A: Register = Register::Rax;
const C: Register = Register::Rcx;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Target {
    Primitive(PrimitiveAbi),
    Function(usize),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Relocation {
    pub(super) site: usize,
    pub(super) caller: usize,
    pub(super) block: usize,
    pub(super) instruction: usize,
    pub(super) phase: Phase,
    pub(super) target: Target,
    pub(super) opcode_offset: usize,
    pub(super) return_offset: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ScalarGuardKind {
    Canonical(ScalarWord),
    NoCarry,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ScalarGuard {
    pub(super) kind: ScalarGuardKind,
    pub(super) start: usize,
    pub(super) branch_offset: usize,
    pub(super) trap_offset: usize,
    pub(super) end: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct InstructionRange {
    pub(super) ordinal: usize,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) sites: Vec<usize>,
    pub(super) scalar_guards: Vec<ScalarGuard>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct BlockRange {
    pub(super) id: usize,
    pub(super) start: usize,
    pub(super) instructions: Vec<InstructionRange>,
    pub(super) exit_start: usize,
    pub(super) exit_guards: Vec<ScalarGuard>,
    pub(super) end: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct FunctionEmission {
    pub(super) id: usize,
    pub(super) layout: FrameLayout,
    pub(super) role_offset: u32,
    pub(super) entry_block: usize,
    pub(super) prologue_end: usize,
    pub(super) blocks: Vec<BlockRange>,
    bytes: Vec<u8>,
    relocations: Vec<Relocation>,
}
impl FunctionEmission {
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(super) fn relocations(&self) -> &[Relocation] {
        &self.relocations
    }
}
/// Identity of the original immutable graph remains attached to every
/// function and call site through this private artifact. No caller-supplied
/// lower plan, symbol string, relocation or machine bytes are accepted.
#[derive(Debug)]
pub(super) struct ResourceEmission<'g, 'prepared, 'proof> {
    graph: &'g PreparedBoundedResourceGraph<'prepared, 'proof>,
    functions: Vec<FunctionEmission>,
}
impl<'g, 'prepared, 'proof> ResourceEmission<'g, 'prepared, 'proof> {
    pub(super) fn graph(&self) -> &'g PreparedBoundedResourceGraph<'prepared, 'proof> {
        self.graph
    }
    pub(super) fn entry(&self) -> usize {
        self.graph.entry()
    }
    pub(super) fn functions(&self) -> &[FunctionEmission] {
        &self.functions
    }
}

fn scalar_slot(frame: &ResourceFrame<'_>, role: RoleSlot) -> R<ScalarWord> {
    let ex::FrameSlot::Scalar { slot, ty, .. } = role.source else {
        return Err(err("non-scalar role"));
    };
    if frame.role(slot.index())? != role {
        return Err(err("role does not match exact original frame"));
    }
    Ok(match ty {
        rp::ScalarType::U8 => ScalarWord::U8,
        rp::ScalarType::U64 => ScalarWord::U64,
        rp::ScalarType::Bool => ScalarWord::Bool,
    })
}

struct ScalarEmitter<'a, 'g> {
    a: &'a mut Assembler,
    frame: &'a ResourceFrame<'g>,
    guards: &'a mut Vec<ScalarGuard>,
}
impl ScalarEmitter<'_, '_> {
    fn require(&mut self, kind: ScalarGuardKind, start: usize, condition: Condition) -> R<()> {
        let good = asm(self.a.new_label())?;
        let branch_offset = self.a.position();
        asm(self.a.jcc(condition, good))?;
        let trap_offset = self.a.position();
        asm(self.a.trap())?;
        asm(self.a.bind(good))?;
        self.guards.push(ScalarGuard {
            kind,
            start,
            branch_offset,
            trap_offset,
            end: self.a.position(),
        });
        Ok(())
    }
    /// Validate the complete original word; do not truncate to repair a
    /// value which is out of source range.
    fn canonical(&mut self, kind: ScalarWord) -> R<()> {
        let max = match kind {
            ScalarWord::U64 => return Ok(()),
            ScalarWord::U8 => 255,
            ScalarWord::Bool => 1,
        };
        let start = self.a.position();
        asm(self.a.mov_imm(C, max))?;
        asm(self.a.cmp(A, C))?;
        self.require(ScalarGuardKind::Canonical(kind), start, Condition::BelowEq)
    }
    fn value(&mut self, value: ScalarValue) -> R<()> {
        match (value.source, value.slot) {
            (ex::ScalarOperand::Slot(source), Some(role)) => {
                if self.frame.role(source.index())? != role
                    || scalar_slot(self.frame, role)? != value.kind
                {
                    return Err(err("scalar source slot mismatch"));
                }
                asm(self.a.load(A, role.slot))?;
                self.canonical(value.kind)
            }
            (ex::ScalarOperand::U64(n), None) if value.kind == ScalarWord::U64 => {
                asm(self.a.mov_imm(A, n))
            }
            (ex::ScalarOperand::U8(n), None) if value.kind == ScalarWord::U8 => {
                asm(self.a.mov_imm(A, u64::from(n)))
            }
            (ex::ScalarOperand::Bool(n), None) if value.kind == ScalarWord::Bool => {
                asm(self.a.mov_imm(A, u64::from(n)))
            }
            _ => Err(err("scalar operand type/provenance mismatch")),
        }
    }
    fn store(&mut self, destination: RoleSlot, kind: ScalarWord) -> R<()> {
        if scalar_slot(self.frame, destination)? != kind {
            return Err(err("scalar destination mismatch"));
        }
        self.canonical(kind)?;
        asm(self.a.store(destination.slot, A))
    }
    fn binary(
        &mut self,
        destination: RoleSlot,
        op: BinOp,
        left: ScalarValue,
        right: ScalarValue,
    ) -> R<()> {
        if left.kind != right.kind {
            return Err(err("scalar binary operand mismatch"));
        }
        // Capture the lhs before checking/evaluating rhs. A private scratch
        // word is disjoint from roles, formals and call staging.
        let scratch = self.frame.scratch()?;
        self.value(left)?;
        asm(self.a.store(scratch, A))?;
        self.value(right)?;
        asm(self.a.mov_reg(C, A))?;
        asm(self.a.load(A, scratch))?;
        let result = match op {
            BinOp::Add | BinOp::Sub if left.kind != ScalarWord::Bool => {
                let start = self.a.position();
                match op {
                    BinOp::Add => asm(self.a.add(A, C))?,
                    BinOp::Sub => asm(self.a.sub(A, C))?,
                    _ => return Err(err("unexpected arithmetic op")),
                }
                // ADD sets CF on carry and SUB on borrow. JAE immediately
                // consumes !CF, before any subsequent flag-changing op.
                self.require(ScalarGuardKind::NoCarry, start, Condition::AboveEq)?;
                left.kind
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                if left.kind != ScalarWord::Bool || matches!(op, BinOp::Eq | BinOp::Ne) =>
            {
                let condition = match op {
                    BinOp::Eq => Condition::Eq,
                    BinOp::Ne => Condition::Ne,
                    BinOp::Lt => Condition::Below,
                    BinOp::Le => Condition::BelowEq,
                    BinOp::Gt => Condition::Above,
                    BinOp::Ge => Condition::AboveEq,
                    _ => return Err(err("unexpected comparison")),
                };
                asm(self.a.cmp(A, C))?;
                asm(self.a.setcc(A, condition))?;
                ScalarWord::Bool
            }
            BinOp::And | BinOp::Or if left.kind == ScalarWord::Bool => {
                match op {
                    BinOp::And => asm(self.a.and(A, C))?,
                    BinOp::Or => asm(self.a.or(A, C))?,
                    _ => return Err(err("unexpected Boolean op")),
                }
                ScalarWord::Bool
            }
            _ => return Err(err("unsupported scalar arithmetic operation")),
        };
        self.store(destination, result)
    }
}

fn expected_sites(operation: &Operation) -> Vec<usize> {
    match operation {
        Operation::Primitive(p) => vec![p.site],
        Operation::Reserve { cap, grow, .. } => {
            let mut sites = vec![cap.site];
            if let Some(grow) = grow {
                sites.push(grow.site);
            }
            sites
        }
        Operation::User(call) => vec![call.site],
        _ => vec![],
    }
}

fn emit_function(abi: &ResourceAbi<'_, '_, '_>, plan: &Frame<'_>) -> R<FunctionEmission> {
    let frame = abi.frame(plan.id).ok_or_else(|| err("missing frame"))?;
    if plan.layout != frame.layout()
        || plan.zero_roles != frame.roles()
        || plan.formals != frame.formals()
        || plan.entry != frame.source().entry
        || !plan
            .blocks
            .iter()
            .map(|b| b.id)
            .eq(frame.schedule().iter().copied())
        || frame.schedule().first() != Some(&plan.entry)
    {
        return Err(err("frame plan does not match original schedule"));
    }
    let mut emitter = ResourceAssembler::new(abi, plan.id)?;
    let prologue_end = emitter.body().position();
    let mut labels: BTreeMap<usize, Label> = BTreeMap::new();
    for block in &plan.blocks {
        if labels
            .insert(block.id, asm(emitter.body().new_label())?)
            .is_some()
        {
            return Err(err("duplicate original block"));
        }
    }
    let label = |id| {
        labels
            .get(&id)
            .copied()
            .ok_or_else(|| err("target absent from sealed schedule"))
    };
    let mut blocks = Vec::new();
    let mut expected = Vec::new();
    for block in &plan.blocks {
        let source = frame
            .source()
            .blocks
            .get(block.id)
            .ok_or_else(|| err("missing source block"))?;
        if block.instructions.len() != source.instructions.len() {
            return Err(err("source instruction coverage differs"));
        }
        asm(emitter.body().bind(label(block.id)?))?;
        let start = emitter.body().position();
        let mut instructions = Vec::new();
        for (ordinal, instruction) in block.instructions.iter().enumerate() {
            if instruction.ordinal != ordinal
                || !std::ptr::eq(instruction.source, &source.instructions[ordinal])
            {
                return Err(err("source instruction identity differs"));
            }
            let start = emitter.body().position();
            let mut scalar_guards = Vec::new();
            let mut scalar = ScalarEmitter {
                a: emitter.body(),
                frame,
                guards: &mut scalar_guards,
            };
            match &instruction.operation {
                Operation::ScalarCopy { destination, value } => {
                    scalar.value(*value)?;
                    scalar.store(*destination, value.kind)?;
                }
                Operation::ScalarBinary {
                    destination,
                    op,
                    left,
                    right,
                } => {
                    scalar.binary(*destination, *op, *left, *right)?;
                }
                Operation::ScalarNot { destination, value } => {
                    if value.kind != ScalarWord::Bool {
                        return Err(err("non-bool not operand"));
                    }
                    scalar.value(*value)?;
                    asm(scalar.a.mov_imm(C, 1))?;
                    asm(scalar.a.xor(A, C))?;
                    scalar.store(*destination, ScalarWord::Bool)?;
                }
                Operation::Move { .. } => emitter.emit_transfer(block.id, ordinal)?,
                Operation::Primitive(_) | Operation::Reserve { .. } => {
                    emitter.emit_primitive(block.id, ordinal)?
                }
                Operation::User(_) => emitter.emit_user_call(block.id, ordinal)?,
            }
            let sites = expected_sites(&instruction.operation);
            let end = emitter.body().position();
            if end <= start {
                return Err(err("empty instruction emission"));
            }
            for &site in &sites {
                expected.push((site, block.id, ordinal, start, end));
            }
            instructions.push(InstructionRange {
                ordinal,
                start,
                end,
                sites,
                scalar_guards,
            });
        }
        let exit_start = emitter.body().position();
        let mut exit_guards = Vec::new();
        match &block.exit {
            Exit::Goto(target) => {
                if !matches!(&source.exit, ex::Exit::Goto(original) if original == target) {
                    return Err(err("source goto target differs"));
                }
                asm(emitter.body().jmp(label(*target)?))?;
            }
            Exit::Branch { condition, yes, no } => {
                if !matches!(&source.exit, ex::Exit::Branch { condition: original, then_block, else_block } if *original == condition.source && then_block == yes && else_block == no)
                {
                    return Err(err("source branch differs"));
                }
                // Source plan was derived and validated inside this route;
                // use full canonical Boolean value, never low-byte truth.
                if condition.kind != ScalarWord::Bool {
                    return Err(err("non-bool branch"));
                }
                let mut scalar = ScalarEmitter {
                    a: emitter.body(),
                    frame,
                    guards: &mut exit_guards,
                };
                scalar.value(*condition)?;
                asm(scalar.a.mov_imm(C, 0))?;
                asm(scalar.a.cmp(A, C))?;
                asm(scalar.a.jcc(Condition::Ne, label(*yes)?))?;
                asm(scalar.a.jmp(label(*no)?))?;
            }
            Exit::Close(close) => {
                if !matches!(&source.exit, ex::Exit::Close(original) if std::ptr::eq(original,close.source))
                {
                    return Err(err("source close differs"));
                }
                emitter.emit_close(block.id)?;
            }
        }
        let end = emitter.body().position();
        blocks.push(BlockRange {
            id: block.id,
            start,
            instructions,
            exit_start,
            exit_guards,
            end,
        });
    }
    let output = emitter.finish()?;
    if !std::ptr::eq(output.frame(), frame) || output.calls().len() != expected.len() {
        return Err(err("captured frame/call inventory differs"));
    }
    let mut relocations = Vec::new();
    for (capture, (site, block, instruction, start, end)) in output.calls().iter().zip(expected) {
        let original = abi
            .sites()
            .get(site)
            .ok_or_else(|| err("site absent from exact ABI"))?;
        if !std::ptr::eq(capture.site, original)
            || original.function != plan.id
            || original.block != block
            || original.instruction != instruction
            || capture.opcode_offset < start
            || capture.return_offset > end
            || capture.return_offset != capture.opcode_offset + 5
            || output
                .bytes()
                .get(capture.opcode_offset..capture.return_offset)
                != Some(&[0xe8, 0, 0, 0, 0])
        {
            return Err(err("captured E8 differs from exact source site"));
        }
        let (target, phase) = match &original.kind {
            SiteKind::Primitive(p) => (Target::Primitive(p.abi), p.phase),
            SiteKind::User(u) => (Target::Function(u.source.callee), Phase::Always),
        };
        relocations.push(Relocation {
            site,
            caller: plan.id,
            block,
            instruction,
            phase,
            target,
            opcode_offset: capture.opcode_offset,
            return_offset: capture.return_offset,
        });
    }
    Ok(FunctionEmission {
        id: plan.id,
        layout: frame.layout(),
        role_offset: frame.role_offset(),
        entry_block: plan.entry,
        prologue_end,
        blocks,
        bytes: output.bytes().to_vec(),
        relocations,
    })
}

pub(super) fn emit_resource<'g, 'prepared, 'proof>(
    graph: &'g PreparedBoundedResourceGraph<'prepared, 'proof>,
) -> R<ResourceEmission<'g, 'prepared, 'proof>> {
    let plan = plan_resource(graph)?;
    let mut functions = Vec::new();
    let mut consumed = BTreeSet::new();
    let mut sites = BTreeSet::new();
    // Entry first, remaining original function IDs in deterministic order.
    let entry = plan.abi.entry();
    for id in std::iter::once(entry).chain(
        graph
            .reachable_functions()
            .iter()
            .copied()
            .filter(|&id| id != entry),
    ) {
        let source = plan
            .frames
            .iter()
            .find(|f| f.id == id)
            .ok_or_else(|| err("missing planned function"))?;
        if !consumed.insert(id) {
            return Err(err("duplicate planned function"));
        }
        let function = emit_function(&plan.abi, source)?;
        for relocation in function.relocations() {
            if !sites.insert(relocation.site)
                || matches!(relocation.target, Target::Function(target) if !graph.reachable_functions().contains(&target))
            {
                return Err(err("duplicate or unknown call relocation"));
            }
        }
        functions.push(function);
    }
    if consumed.len() != plan.frames.len() || sites.len() != plan.abi.sites().len() {
        return Err(err("original function/relocation coverage differs"));
    }
    Ok(ResourceEmission { graph, functions })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::{
        VerifiedResourceProgram, prepare_bounded_resource_graph, prepare_closed_resource_plan,
        verify_resource_program,
    };
    use rable_mir::resource_program as rp;

    fn proof(source: &str) -> VerifiedResourceProgram {
        verify_resource_program(&rp::lower_source(&rable_syntax::parse(source).unwrap()).unwrap())
            .unwrap()
    }

    fn assert_provenance(emission: &ResourceEmission<'_, '_, '_>) {
        let graph = emission.graph();
        let abi = ResourceAbi::new(graph).unwrap();
        assert_eq!(emission.functions()[0].id, emission.entry());
        assert_eq!(
            emission.functions().len(),
            graph.reachable_functions().len()
        );
        let mut sites = BTreeSet::new();
        for f in emission.functions() {
            let frame = abi.frame(f.id).unwrap();
            assert_eq!(f.layout, frame.layout());
            assert_eq!(f.role_offset, frame.role_offset());
            assert_eq!(f.entry_block, frame.source().entry);
            assert_eq!(f.blocks[0].start, f.prologue_end);
            assert_eq!(
                f.blocks.iter().map(|b| b.id).collect::<Vec<_>>(),
                frame.schedule()
            );
            let mut cursor = f.prologue_end;
            for b in &f.blocks {
                assert_eq!(b.start, cursor);
                assert_eq!(
                    b.instructions.len(),
                    frame.source().blocks[b.id].instructions.len()
                );
                for i in &b.instructions {
                    assert_eq!(i.start, cursor);
                    assert!(i.end > i.start);
                    for g in &i.scalar_guards {
                        assert!(g.start >= i.start && g.end <= i.end);
                        assert_eq!(&f.bytes()[g.trap_offset..g.end], &[0x0f, 0x0b]);
                    }
                    cursor = i.end;
                }
                assert_eq!(b.exit_start, cursor);
                assert!(b.end > cursor);
                cursor = b.end;
            }
            assert_eq!(cursor, f.bytes().len());
            for call in f.relocations() {
                assert!(sites.insert(call.site));
                let source = &abi.sites()[call.site];
                assert_eq!(
                    (call.caller, call.block, call.instruction),
                    (source.function, source.block, source.instruction)
                );
                let i = &f
                    .blocks
                    .iter()
                    .find(|b| b.id == call.block)
                    .unwrap()
                    .instructions[call.instruction];
                assert!(i.sites.contains(&call.site));
                assert!(call.opcode_offset >= i.start && call.return_offset <= i.end);
                assert_eq!(
                    &f.bytes()[call.opcode_offset..call.return_offset],
                    &[0xe8, 0, 0, 0, 0]
                );
                match &source.kind {
                    SiteKind::Primitive(p) => assert_eq!(
                        (call.phase, call.target),
                        (p.phase, Target::Primitive(p.abi))
                    ),
                    SiteKind::User(u) => assert_eq!(
                        (call.phase, call.target),
                        (Phase::Always, Target::Function(u.source.callee))
                    ),
                }
            }
        }
        assert_eq!(sites.len(), abi.sites().len());
    }

    #[test]
    fn exact_graph_emits_all_original_frames_and_conditional_relocations() {
        let proof = proof(include_str!(
            "../../../../tests/spec/resource-record-builder/future-main.rb.txt"
        ));
        let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
        let graph = prepare_bounded_resource_graph(&prepared).unwrap();
        let first = emit_resource(&graph).unwrap();
        let second = emit_resource(&graph).unwrap();
        assert!(std::ptr::eq(first.graph(), &graph));
        assert_eq!(first.functions(), second.functions());
        assert_provenance(&first);
        assert!(
            first
                .functions()
                .iter()
                .flat_map(FunctionEmission::relocations)
                .any(|r| r.phase == Phase::GrowIfNeeded)
        );
        assert!(
            first
                .functions()
                .iter()
                .flat_map(FunctionEmission::relocations)
                .any(|r| matches!(r.target, Target::Function(_)))
        );
    }

    #[test]
    fn checked_arithmetic_has_carry_and_full_narrow_guard_before_store() {
        let proof = proof(
            "#[verified] fn main()->u8 effects [Alloc] ensures{result==42}{let v:Vec<u8>=vec_empty::<u8>();let a:u8=40;let b:u8=2;let c:u8=a+b;vec_drop(v);return c;}",
        );
        let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
        let graph = prepare_bounded_resource_graph(&prepared).unwrap();
        let emission = emit_resource(&graph).unwrap();
        assert_provenance(&emission);
        let f = &emission.functions()[0];
        let i = f
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .find(|i| {
                i.scalar_guards
                    .iter()
                    .any(|g| g.kind == ScalarGuardKind::NoCarry)
            })
            .unwrap();
        let carry = i
            .scalar_guards
            .iter()
            .find(|g| g.kind == ScalarGuardKind::NoCarry)
            .unwrap();
        assert_eq!(
            &f.bytes()[carry.start..carry.branch_offset],
            &[0x48, 0x01, 0xc8]
        );
        assert_eq!(
            &f.bytes()[carry.branch_offset..carry.trap_offset],
            &[0x0f, 0x83, 0x02, 0, 0, 0]
        );
        let narrow = i.scalar_guards.last().unwrap();
        assert_eq!(narrow.kind, ScalarGuardKind::Canonical(ScalarWord::U8));
        assert!(carry.end <= narrow.start && narrow.end < i.end);
        assert_eq!(
            &f.bytes()[narrow.branch_offset..narrow.trap_offset],
            &[0x0f, 0x86, 0x02, 0, 0, 0]
        );
    }

    #[test]
    fn scalar_slot_source_cannot_be_forged_and_unsupported_operation_rejects() {
        let proof = proof(
            "#[verified] fn main()->u8 effects [Alloc] ensures{result==42}{let v:Vec<u8>=vec_empty::<u8>();let x:u8=42;vec_drop(v);return x;}",
        );
        let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
        let graph = prepare_bounded_resource_graph(&prepared).unwrap();
        let abi = ResourceAbi::new(&graph).unwrap();
        let frame = abi.frame(graph.entry()).unwrap();
        let dest = *frame
            .roles()
            .iter()
            .find(|r| scalar_slot(frame, **r) == Ok(ScalarWord::U8))
            .unwrap();
        let mut a = Assembler::new();
        asm(a.prologue(frame.layout())).unwrap();
        let mut guards = Vec::new();
        let mut e = ScalarEmitter {
            a: &mut a,
            frame,
            guards: &mut guards,
        };
        let malformed = ScalarValue {
            source: ex::ScalarOperand::U64(7),
            kind: ScalarWord::U8,
            slot: None,
        };
        assert!(e.value(malformed).is_err());
        let value = ScalarValue {
            source: ex::ScalarOperand::U8(7),
            kind: ScalarWord::U8,
            slot: None,
        };
        assert!(e.binary(dest, BinOp::Mul, value, value).is_err());
    }
}
