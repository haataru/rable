//! Private resource-specific assembler adapter. It emits only the existing
//! source-bound Vec<u8> operation recipes and keeps runtime call relocations
//! separate from ordinary function IDs. No linked image/host execution.
//! The existing resource observer, runtime and default O0 emitter are unchanged.
use super::super::resource_abi::{
    MoveSite, Phase, PrimitiveSite, ResourceAbi, ResourceFrame, Site, SiteKind,
};
use super::{AsmError, Assembler, CallSite, Condition, FunctionId, Register, StackSlot};
use rable_logic::ClosedResourcePrimitive as P;
use rable_mir::{resource_execution as ex, resource_program as rp};
use std::collections::BTreeSet;

type R<T> = Result<T, String>;
fn err(reason: &str) -> String {
    format!("private O0 resource encode: {reason}")
}
fn asm<T>(result: Result<T, AsmError>) -> R<T> {
    result.map_err(|why| format!("O0 resource assembler: {why:?}"))
}
const A: Register = Register::Rax;
const C: Register = Register::Rcx;

#[derive(Debug)]
pub(in super::super) struct CapturedResourceCall<'a, 'g> {
    pub(in super::super) site: &'a Site<'g>,
    pub(in super::super) opcode_offset: usize,
    pub(in super::super) return_offset: usize,
}

/// Data-only, cannot be passed as an ordinary linked function and thereby
/// silently lose external runtime relocations. A later source-bound linker
/// must match every E8 placeholder and the exact fixed runtime symbol.
#[derive(Debug)]
pub(in super::super) struct ResourceRelocatable<'a, 'g> {
    frame: &'a ResourceFrame<'g>,
    bytes: Vec<u8>,
    calls: Vec<CapturedResourceCall<'a, 'g>>,
}
impl<'a, 'g> ResourceRelocatable<'a, 'g> {
    pub(in super::super) fn frame(&self) -> &'a ResourceFrame<'g> {
        self.frame
    }
    pub(in super::super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(in super::super) fn calls(&self) -> &[CapturedResourceCall<'a, 'g>] {
        &self.calls
    }
}

/// Whole-frame scalar/control lowering remains with the separately verified
/// resource planner. This adapter supplies exact initialization, resource
/// operations, calls and close fragments; its captures are not admission.
pub(in super::super) struct ResourceAssembler<'a, 'g> {
    body: Assembler,
    frame: &'a ResourceFrame<'g>,
    sites: Vec<&'a Site<'g>>,
    moves: Vec<&'a MoveSite<'g>>,
    calls: Vec<CapturedResourceCall<'a, 'g>>,
    local_calls: Vec<CallSite>,
    consumed: BTreeSet<(usize, usize)>,
    closed: BTreeSet<usize>,
    poisoned: bool,
}
impl<'a, 'g> ResourceAssembler<'a, 'g> {
    pub(in super::super) fn new<'p, 'proof>(
        abi: &'a ResourceAbi<'g, 'p, 'proof>,
        function: usize,
    ) -> R<Self> {
        let frame = abi
            .frame(function)
            .ok_or_else(|| err("function outside original sealed resource closure"))?;
        let mut this = Self {
            body: Assembler::new(),
            frame,
            sites: abi
                .sites()
                .iter()
                .filter(|s| s.function == function)
                .collect(),
            moves: abi
                .transfers()
                .iter()
                .filter(|s| s.function == function)
                .collect(),
            calls: Vec::new(),
            local_calls: Vec::new(),
            consumed: BTreeSet::new(),
            closed: BTreeSet::new(),
            poisoned: false,
        };
        asm(this.body.prologue(frame.layout()))?;
        // Physical initialization is not source definite initialization.
        asm(this.body.mov_imm(A, 0))?;
        for role in frame.roles() {
            asm(this.body.store(role.slot, A))?;
        }
        for formal in frame.formals() {
            let register = asm(Register::sysv_argument(formal.position))?;
            asm(this.body.mov_reg(A, register))?;
            match formal.source {
                ex::Parameter::Scalar { ty, .. } => this.canonical(ty)?,
                ex::Parameter::Take(_) | ex::Parameter::Share(_) | ex::Parameter::Mut(_) => {
                    this.positive()?
                }
            }
            asm(this.body.store(formal.received.slot, A))?;
            if let Some(snapshot) = formal.original_take {
                asm(this.body.store(snapshot, A))?;
            }
        }
        Ok(this)
    }
    /// Only for the private exact CFG/scalar emitter. Untagged local calls
    /// are rejected by finish; actual whole-image independent validation is
    /// still mandatory, including frame writes and control-flow.
    pub(in super::super) fn body(&mut self) -> &mut Assembler {
        &mut self.body
    }
    /// A failed fragment may already have emitted bytes or consumed a
    /// source marker. The assembler cannot be finalized after that failure.
    fn checked(&mut self, emit: impl FnOnce(&mut Self) -> R<()>) -> R<()> {
        if self.poisoned {
            return Err(err("resource assembler already rejected a fragment"));
        }
        let result = emit(self);
        if result.is_err() {
            self.poisoned = true;
        }
        result
    }
    fn require(&mut self, condition: Condition) -> R<()> {
        let okay = asm(self.body.new_label())?;
        asm(self.body.jcc(condition, okay))?;
        asm(self.body.trap())?;
        asm(self.body.bind(okay))
    }
    fn compare_imm(&mut self, word: u64) -> R<()> {
        asm(self.body.mov_imm(C, word))?;
        asm(self.body.cmp(A, C))
    }
    fn upper(&mut self, maximum: u64) -> R<()> {
        self.compare_imm(maximum)?;
        self.require(Condition::BelowEq)
    }
    fn exact(&mut self, value: u64) -> R<()> {
        self.compare_imm(value)?;
        self.require(Condition::Eq)
    }
    fn positive(&mut self) -> R<()> {
        self.compare_imm(0)?;
        self.require(Condition::Greater)
    }
    fn canonical(&mut self, ty: rp::ScalarType) -> R<()> {
        match ty {
            rp::ScalarType::U8 => self.upper(255),
            rp::ScalarType::Bool => self.upper(1),
            rp::ScalarType::U64 => Ok(()),
        }
    }
    fn role_slot(&self, id: usize) -> R<StackSlot> {
        Ok(self.frame.role(id)?.slot)
    }
    fn scalar_value(&mut self, value: ex::ScalarOperand) -> R<()> {
        match value {
            ex::ScalarOperand::Slot(slot) => {
                let role = self.frame.role(slot.index())?;
                let ex::FrameSlot::Scalar { ty, .. } = role.source else {
                    return Err(err("non-scalar operand role"));
                };
                asm(self.body.load(A, role.slot))?;
                self.canonical(ty)
            }
            ex::ScalarOperand::U8(v) => asm(self.body.mov_imm(A, u64::from(v))),
            ex::ScalarOperand::U64(v) => asm(self.body.mov_imm(A, v)),
            ex::ScalarOperand::Bool(v) => asm(self.body.mov_imm(A, u64::from(v))),
        }
    }
    fn scalar_store(&mut self, slot: ex::ScalarSlot) -> R<()> {
        let role = self.frame.role(slot.index())?;
        let ex::FrameSlot::Scalar { ty, .. } = role.source else {
            return Err(err("non-scalar destination role"));
        };
        self.canonical(ty)?;
        asm(self.body.store(role.slot, A))
    }
    fn handle(&mut self, id: usize) -> R<()> {
        let role = self.frame.role(id)?;
        if matches!(role.source, ex::FrameSlot::Scalar { .. }) {
            return Err(err("scalar used as handle"));
        }
        asm(self.body.load(A, role.slot))?;
        self.positive()
    }
    fn vacant(&mut self, id: usize) -> R<()> {
        let role = self.frame.role(id)?;
        if matches!(role.source, ex::FrameSlot::Scalar { .. }) {
            return Err(err("scalar used as vacant owner role"));
        }
        asm(self.body.load(A, role.slot))?;
        self.exact(0)
    }
    fn clear(&mut self, id: usize) -> R<()> {
        let role = self.frame.role(id)?;
        if matches!(role.source, ex::FrameSlot::Scalar { .. }) {
            return Err(err("resource clear on scalar role"));
        }
        asm(self.body.mov_imm(A, 0))?;
        asm(self.body.store(role.slot, A))
    }
    fn stage(&mut self, ordinal: usize) -> R<()> {
        asm(self.body.store(self.frame.stage(ordinal)?, A))
    }
    fn load_stage(&mut self, dst: Register, ordinal: usize) -> R<()> {
        asm(self.body.load(dst, self.frame.stage(ordinal)?))
    }
    fn install_args(&mut self, arity: usize) -> R<()> {
        if arity > 2 {
            return Err(err("runtime/user argument arity outside exact observer"));
        }
        for position in 0..arity {
            self.load_stage(asm(Register::sysv_argument(position))?, position)?;
        }
        Ok(())
    }
    fn claim(&mut self, block: usize, instruction: usize) -> R<&'g ex::Instruction> {
        if !self.frame.schedule().contains(&block) || !self.consumed.insert((block, instruction)) {
            return Err(err(
                "operation absent from scheduled source or emitted twice",
            ));
        }
        self.frame
            .source()
            .blocks
            .get(block)
            .and_then(|b| b.instructions.get(instruction))
            .ok_or_else(|| err("source instruction absent"))
    }
    fn sites_at(&self, block: usize, instruction: usize) -> Vec<&'a Site<'g>> {
        self.sites
            .iter()
            .copied()
            .filter(|s| s.block == block && s.instruction == instruction)
            .collect()
    }
    fn primitive_site(
        &self,
        sites: &[&'a Site<'g>],
        ordinal: usize,
        p: P,
        phase: Phase,
    ) -> R<(&'a Site<'g>, PrimitiveSite)> {
        let site = *sites
            .get(ordinal)
            .ok_or_else(|| err("missing original primitive site"))?;
        let SiteKind::Primitive(primitive) = &site.kind else {
            return Err(err("not a primitive source site"));
        };
        if primitive.abi.semantic() != p || primitive.phase != phase {
            return Err(err("primitive source phase/target differs"));
        }
        Ok((site, *primitive))
    }
    fn capture(&mut self, site: &'a Site<'g>, opcode: usize, next: usize) -> R<()> {
        if self.calls.iter().any(|c| std::ptr::eq(c.site, site)) || next != opcode + 5 {
            return Err(err("duplicate or malformed source call capture"));
        }
        self.calls.push(CapturedResourceCall {
            site,
            opcode_offset: opcode,
            return_offset: next,
        });
        Ok(())
    }
    /// Only fixed runtime sites, never ordinary function IDs or raw addresses.
    fn primitive_call(&mut self, site: &'a Site<'g>, expected: PrimitiveSite) -> R<()> {
        if !matches!(&site.kind,SiteKind::Primitive(actual) if *actual==expected) {
            return Err(err("runtime site identity differs"));
        }
        self.install_args(expected.abi.signature().1)?;
        let opcode = self.body.position();
        // This is the one narrowly typed runtime placeholder. The normal
        // Assembler local-call catalog cannot authorize or resolve it.
        asm(self.body.emit(&[0xe8, 0, 0, 0, 0]))?;
        self.capture(site, opcode, self.body.position())
    }
    fn recoverable_status(&mut self, denied: i64) -> R<()> {
        let yes = asm(self.body.new_label())?;
        let no = asm(self.body.new_label())?;
        let end = asm(self.body.new_label())?;
        self.compare_imm(0)?;
        asm(self.body.jcc(Condition::Eq, yes))?;
        self.compare_imm(denied as u64)?;
        asm(self.body.jcc(Condition::Eq, no))?;
        asm(self.body.trap())?;
        asm(self.body.bind(yes))?;
        asm(self.body.mov_imm(A, 1))?;
        asm(self.body.jmp(end))?;
        asm(self.body.bind(no))?;
        asm(self.body.mov_imm(A, 0))?;
        asm(self.body.bind(end))
    }
    fn stage_handle(&mut self, owner: usize) -> R<()> {
        self.handle(owner)?;
        self.stage(0)
    }
    /// Emit one complete exact source storage operation. Cap and conditional
    /// Grow retain distinct primitive captures at the same original site.
    pub(in super::super) fn emit_primitive(&mut self, block: usize, instruction: usize) -> R<()> {
        self.checked(|emitter| emitter.emit_primitive_inner(block, instruction))
    }
    fn emit_primitive_inner(&mut self, block: usize, instruction: usize) -> R<()> {
        let source = self.claim(block, instruction)?;
        let sites = self.sites_at(block, instruction);
        if sites.iter().any(|s| !std::ptr::eq(s.source, source)) {
            return Err(err("primitive source pointer differs"));
        }
        let one = |sites: &[&Site<'_>]| {
            if sites.len() == 1 {
                Ok(())
            } else {
                Err(err("source primitive count differs"))
            }
        };
        match *source {
            ex::Instruction::Create { dest } => {
                one(&sites)?;
                let (s, p) = self.primitive_site(&sites, 0, P::NewEmpty, Phase::Always)?;
                if p.owner != dest.index() || p.operand != Some(ex::ScalarOperand::U64(0)) {
                    return Err(err("creation role differs"));
                }
                self.vacant(p.owner)?;
                asm(self.body.mov_imm(A, 0))?;
                self.stage(0)?;
                self.primitive_call(s, p)?;
                self.positive()?;
                asm(self.body.store(self.role_slot(p.owner)?, A))
            }
            ex::Instruction::ReserveTo {
                owner,
                capacity,
                success,
            } => {
                let owner = write_id(owner);
                let zero = capacity == ex::ScalarOperand::U64(0);
                if sites.len() != if zero { 1 } else { 2 } {
                    return Err(err("reserve exact primitive count differs"));
                }
                let (cap, cp) = self.primitive_site(&sites, 0, P::Capacity, Phase::Always)?;
                if cp.owner != owner || cp.operand.is_some() {
                    return Err(err("capacity site role differs"));
                }
                self.stage_handle(owner)?;
                self.scalar_value(capacity)?;
                self.upper(64)?;
                self.stage(1)?;
                self.primitive_call(cap, cp)?;
                self.upper(64)?;
                if zero {
                    asm(self.body.mov_imm(A, 1))?;
                } else {
                    let (grow, gp) =
                        self.primitive_site(&sites, 1, P::Grow, Phase::GrowIfNeeded)?;
                    if gp.owner != owner || gp.operand != Some(capacity) {
                        return Err(err("growth site role differs"));
                    }
                    let noop = asm(self.body.new_label())?;
                    let done = asm(self.body.new_label())?;
                    self.load_stage(C, 1)?;
                    // Compare requested capacity (RCX) with actual capacity (RAX).
                    asm(self.body.cmp(C, A))?;
                    asm(self.body.jcc(Condition::BelowEq, noop))?;
                    self.primitive_call(grow, gp)?;
                    self.recoverable_status(-7)?;
                    asm(self.body.jmp(done))?;
                    asm(self.body.bind(noop))?;
                    asm(self.body.mov_imm(A, 1))?;
                    asm(self.body.bind(done))?;
                }
                self.scalar_store(success)
            }
            ex::Instruction::Push {
                owner,
                byte,
                success,
            } => {
                one(&sites)?;
                let (s, p) = self.primitive_site(&sites, 0, P::Push, Phase::Always)?;
                if p.owner != write_id(owner) || p.operand != Some(byte) {
                    return Err(err("push role/operand differs"));
                }
                self.stage_handle(p.owner)?;
                self.scalar_value(byte)?;
                self.upper(255)?;
                self.stage(1)?;
                self.primitive_call(s, p)?;
                self.recoverable_status(-4)?;
                self.scalar_store(success)
            }
            ex::Instruction::Len { owner, dest } => {
                one(&sites)?;
                let (s, p) = self.primitive_site(&sites, 0, P::Len, Phase::Always)?;
                if p.owner != read_id(owner) || p.operand.is_some() {
                    return Err(err("length role differs"));
                }
                self.stage_handle(p.owner)?;
                self.primitive_call(s, p)?;
                self.upper(64)?;
                self.scalar_store(dest)
            }
            ex::Instruction::At { owner, index, dest } => {
                one(&sites)?;
                let (s, p) = self.primitive_site(&sites, 0, P::Read, Phase::Always)?;
                if p.owner != read_id(owner) || p.operand != Some(index) {
                    return Err(err("read role/operand differs"));
                }
                self.stage_handle(p.owner)?;
                self.scalar_value(index)?;
                self.upper(63)?;
                self.stage(1)?;
                self.primitive_call(s, p)?;
                self.upper(255)?;
                self.scalar_store(dest)
            }
            ex::Instruction::Retire { owner } => {
                one(&sites)?;
                let (s, p) = self.primitive_site(&sites, 0, P::Release, Phase::Always)?;
                if p.owner != owner.index() || p.operand.is_some() {
                    return Err(err("release role differs"));
                }
                self.stage_handle(p.owner)?;
                self.primitive_call(s, p)?;
                self.exact(0)?;
                self.clear(p.owner)
            }
            _ => Err(err("not source storage operation")),
        }
    }
    pub(in super::super) fn emit_transfer(&mut self, block: usize, instruction: usize) -> R<()> {
        self.checked(|emitter| emitter.emit_transfer_inner(block, instruction))
    }
    fn emit_transfer_inner(&mut self, block: usize, instruction: usize) -> R<()> {
        let source = self.claim(block, instruction)?;
        let ex::Instruction::Transfer {
            source: from,
            dest: to,
        } = *source
        else {
            return Err(err("not exact source transfer"));
        };
        let m = self
            .moves
            .iter()
            .copied()
            .find(|m| m.block == block && m.instruction == instruction)
            .ok_or_else(|| err("missing exact move metadata"))?;
        if !std::ptr::eq(m.source, source)
            || m.from != self.frame.role(from.index())?
            || m.to != self.frame.role(to.index())?
        {
            return Err(err("move source roles differ"));
        }
        self.vacant(to.index())?;
        self.stage_handle(from.index())?;
        self.clear(from.index())?;
        self.load_stage(A, 0)?;
        asm(self.body.store(m.to.slot, A))
    }
    pub(in super::super) fn emit_user_call(&mut self, block: usize, instruction: usize) -> R<()> {
        self.checked(|emitter| emitter.emit_user_call_inner(block, instruction))
    }
    fn emit_user_call_inner(&mut self, block: usize, instruction: usize) -> R<()> {
        let source = self.claim(block, instruction)?;
        let ex::Instruction::Call(call) = source else {
            return Err(err("not exact source user call"));
        };
        let sites = self.sites_at(block, instruction);
        let [site] = sites.as_slice() else {
            return Err(err("one exact user call site required"));
        };
        let site = *site;
        let SiteKind::User(user) = &site.kind else {
            return Err(err("not user site metadata"));
        };
        if !std::ptr::eq(site.source, source)
            || !std::ptr::eq(user.source, call)
            || user.bindings.len() != call.bindings.len()
        {
            return Err(err("user call exact source binding differs"));
        }
        for binding in &user.bindings {
            match binding.source {
                ex::CallBinding::Copy { actual, .. } => self.scalar_value(actual)?,
                ex::CallBinding::Take { actual, .. }
                | ex::CallBinding::Share { actual, .. }
                | ex::CallBinding::Mut { actual, .. } => self.handle(actual.index())?,
            }
            self.stage(binding.position)?;
        }
        // Every operand evaluated/staged before any Take loses ownership.
        for binding in &user.bindings {
            if let ex::CallBinding::Take { actual, .. } = binding.source {
                self.clear(actual.index())?;
            }
        }
        self.install_args(user.bindings.len())?;
        let call_site = asm(self.body.call_local(FunctionId::new(call.callee)))?;
        self.local_calls.push(call_site);
        self.capture(site, call_site.opcode_offset, call_site.return_offset)?;
        match call.result {
            ex::CallResult::Unit => self.exact(0),
            ex::CallResult::Scalar(dest) => self.scalar_store(dest),
            ex::CallResult::Owner { dest, identity } => {
                self.positive()?;
                // Save return word across vacancy check.
                asm(self.body.store(self.frame.scratch()?, A))?;
                self.vacant(dest.index())?;
                asm(self.body.load(A, self.frame.scratch()?))?;
                match identity {
                    ex::CallIdentity::Transferred { formal, actual } => {
                        let binding = user
                            .bindings
                            .iter()
                            .find(|b| b.source == ex::CallBinding::Take { formal, actual })
                            .ok_or_else(|| err("transfer result lacks exact Take stage"))?;
                        self.load_stage(C, binding.position)?;
                        asm(self.body.cmp(A, C))?;
                        self.require(Condition::Eq)?;
                    }
                    ex::CallIdentity::Fresh => {
                        // Distinct from still-held and all just-taken words.
                        // Actual new issuance is checked by existing observer.
                        for role in self.frame.roles() {
                            if matches!(role.source, ex::FrameSlot::Owner { .. }) {
                                asm(self.body.load(C, role.slot))?;
                                asm(self.body.cmp(A, C))?;
                                self.require(Condition::Ne)?;
                            }
                        }
                        for binding in &user.bindings {
                            if matches!(binding.source, ex::CallBinding::Take { .. }) {
                                self.load_stage(C, binding.position)?;
                                asm(self.body.cmp(A, C))?;
                                self.require(Condition::Ne)?;
                            }
                        }
                    }
                }
                asm(self.body.store(self.role_slot(dest.index())?, A))
            }
        }
    }
    pub(in super::super) fn emit_close(&mut self, block: usize) -> R<()> {
        self.checked(|emitter| emitter.emit_close_inner(block))
    }
    fn emit_close_inner(&mut self, block: usize) -> R<()> {
        if !self.closed.insert(block) {
            return Err(err("source close emitted twice"));
        }
        let close_plan = self
            .frame
            .closes()
            .iter()
            .find(|c| c.block == block)
            .ok_or_else(|| err("source close absent"))?;
        let ex::Exit::Close(close) = &self.frame.source().blocks[block].exit else {
            return Err(err("not original close"));
        };
        if close_plan.result != close.result {
            return Err(err("close source result differs"));
        }
        let returned = match close.result {
            ex::ReturnValue::Unit => {
                asm(self.body.mov_imm(A, 0))?;
                None
            }
            ex::ReturnValue::Scalar(value) => {
                self.scalar_value(value)?;
                None
            }
            ex::ReturnValue::Owner { owner, identity } => {
                self.handle(owner.index())?;
                match identity {
                    ex::ReturnIdentity::TransferParam(param) => {
                        let snapshot = self
                            .frame
                            .formals()
                            .iter()
                            .find(|f| f.source == ex::Parameter::Take(param))
                            .and_then(|f| f.original_take)
                            .ok_or_else(|| err("missing original Take snapshot"))?;
                        asm(self.body.load(C, snapshot))?;
                        asm(self.body.cmp(A, C))?;
                        self.require(Condition::Eq)?;
                    }
                    ex::ReturnIdentity::Fresh => {
                        for formal in self.frame.formals() {
                            if let Some(snapshot) = formal.original_take {
                                asm(self.body.load(C, snapshot))?;
                                asm(self.body.cmp(A, C))?;
                                self.require(Condition::Ne)?;
                            }
                        }
                    }
                }
                Some(owner.index())
            }
        };
        if returned != close_plan.returned {
            return Err(err("close return role differs"));
        }
        asm(self.body.store(self.frame.scratch()?, A))?;
        for (i, role) in self.frame.roles().iter().enumerate() {
            if matches!(role.source, ex::FrameSlot::Owner { .. }) && Some(i) != returned {
                self.vacant(i)?;
            }
        }
        for &loan in &close.loans {
            let i = match loan {
                ex::LoanSlot::Shared(s) => s.index(),
                ex::LoanSlot::Exclusive(s) => s.index(),
            };
            self.handle(i)?;
            self.clear(i)?;
        }
        if let Some(i) = returned {
            self.clear(i)?;
        }
        asm(self.body.load(A, self.frame.scratch()?))?;
        // Mandatory ADD is part of the unchanged resource observer protocol.
        let mut add = [0x48, 0x81, 0xc4, 0, 0, 0, 0];
        add[3..].copy_from_slice(&self.frame.layout().frame_bytes().to_le_bytes());
        asm(self.body.emit(&add))?;
        asm(self.body.epilogue())
    }

    pub(in super::super) fn finish(self) -> R<ResourceRelocatable<'a, 'g>> {
        let expected: BTreeSet<_> = self
            .sites
            .iter()
            .map(|s| (s.block, s.instruction))
            .chain(self.moves.iter().map(|m| (m.block, m.instruction)))
            .collect();
        let closes: BTreeSet<_> = self.frame.closes().iter().map(|c| c.block).collect();
        if self.poisoned
            || self.consumed != expected
            || self.closed != closes
            || self.calls.len() != self.sites.len()
            || self.body.calls != self.local_calls
        {
            return Err(err("source call/transfer/close capture coverage differs"));
        }
        let function = asm(self
            .body
            .finish_relocatable(FunctionId::new(self.frame.id())))?;
        if function.identity.index() != self.frame.id()
            || function.frame != self.frame.layout()
            || function.calls != self.local_calls
        {
            return Err(err("finalized resource function identity/frame differs"));
        }
        let mut prior_end = 0;
        for call in &self.calls {
            if call.opcode_offset < prior_end
                || call.return_offset != call.opcode_offset + 5
                || function.text.get(call.opcode_offset..call.return_offset)
                    != Some(&[0xe8, 0, 0, 0, 0])
            {
                return Err(err("finalized resource call placeholder differs"));
            }
            prior_end = call.return_offset;
        }
        Ok(ResourceRelocatable {
            frame: self.frame,
            bytes: function.text,
            calls: self.calls,
        })
    }
}
fn read_id(value: ex::ReadAccess) -> usize {
    match value {
        ex::ReadAccess::Owned(s) => s.index(),
        ex::ReadAccess::Shared(s) => s.index(),
        ex::ReadAccess::Exclusive(s) => s.index(),
    }
}
fn write_id(value: ex::WriteAccess) -> usize {
    match value {
        ex::WriteAccess::Owned(s) => s.index(),
        ex::WriteAccess::Exclusive(s) => s.index(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::{
        VerifiedResourceProgram, prepare_bounded_resource_graph, prepare_closed_resource_plan,
        verify_resource_program,
    };
    use rable_semantics::ResourceGraphTarget;

    fn proof(source: &str) -> VerifiedResourceProgram {
        let parsed = rable_syntax::parse(source).unwrap();
        let program = rp::lower_source(&parsed).unwrap();
        verify_resource_program(&program).unwrap()
    }

    /// Check isolated source fragments and their exact byte/relocation
    /// ownership. This does not emit scalar bodies or CFG edges and must
    /// not be linked or executed as a complete function.
    fn fragments<'a, 'g, 'p, 'proof>(
        abi: &'a ResourceAbi<'g, 'p, 'proof>,
        id: usize,
    ) -> R<ResourceRelocatable<'a, 'g>> {
        let frame = abi.frame(id).ok_or_else(|| err("missing test frame"))?;
        let mut emitter = ResourceAssembler::new(abi, id)?;
        for &block in frame.schedule() {
            for (instruction, op) in frame.source().blocks[block].instructions.iter().enumerate() {
                match op {
                    ex::Instruction::Copy { .. }
                    | ex::Instruction::Binary { .. }
                    | ex::Instruction::Not { .. } => (),
                    ex::Instruction::Transfer { .. } => {
                        emitter.emit_transfer(block, instruction)?
                    }
                    ex::Instruction::Call(_) => emitter.emit_user_call(block, instruction)?,
                    _ => emitter.emit_primitive(block, instruction)?,
                }
            }
            if matches!(frame.source().blocks[block].exit, ex::Exit::Close(_)) {
                emitter.emit_close(block)?;
            }
        }
        emitter.finish()
    }

    #[test]
    fn exact_existing_observer_frame_and_journal_call_fragments() {
        let verified = proof(include_str!(
            "../../../../../tests/spec/resource-record-builder/future-main.rb.txt"
        ));
        let prepared = prepare_closed_resource_plan(verified.execution_plan().unwrap()).unwrap();
        let graph = prepare_bounded_resource_graph(&prepared).unwrap();
        let abi = ResourceAbi::new(&graph).unwrap();
        let mut primitive = BTreeSet::new();
        let mut user_count = 0;
        let mut saw_grow_denial = false;
        let mut saw_push_full = false;
        for &id in graph.reachable_functions() {
            let output = fragments(&abi, id).unwrap();
            let frame = abi.frame(id).unwrap();
            assert!(std::ptr::eq(output.frame(), frame));
            let mut prefix = vec![0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec];
            prefix.extend(frame.layout().frame_bytes().to_le_bytes());
            assert!(output.bytes().starts_with(&prefix));
            // Role zeroing is exactly one full-word store into each original
            // ascending observer role, before any parameter spill.
            let mut start = prefix.len() + 10; // MOV RAX, imm64 0
            for role in frame.roles() {
                let mut expected = vec![0x48, 0x89, 0x85];
                expected.extend(role.slot.displacement().to_le_bytes());
                assert_eq!(&output.bytes()[start..start + 7], expected);
                start += 7;
            }
            let mut epilogue = vec![0x48, 0x81, 0xc4];
            epilogue.extend(frame.layout().frame_bytes().to_le_bytes());
            epilogue.extend([0x48, 0x89, 0xec, 0x5d, 0xc3]);
            assert_eq!(
                output
                    .bytes()
                    .windows(epilogue.len())
                    .filter(|w| *w == epilogue)
                    .count(),
                frame.closes().len()
            );
            assert!(output.bytes().ends_with(&epilogue));
            let expected: Vec<_> = abi.sites().iter().filter(|s| s.function == id).collect();
            assert_eq!(output.calls().len(), expected.len());
            for (emitted, source) in output.calls().iter().zip(expected) {
                assert!(std::ptr::eq(emitted.site, source));
                assert_eq!(emitted.return_offset, emitted.opcode_offset + 5);
                assert_eq!(
                    &output.bytes()[emitted.opcode_offset..emitted.return_offset],
                    &[0xe8, 0, 0, 0, 0]
                );
                match &emitted.site.kind {
                    SiteKind::Primitive(p) => {
                        primitive.insert(p.abi.semantic());
                        if p.abi.semantic() == P::Grow {
                            assert_eq!(p.phase, Phase::GrowIfNeeded);
                            saw_grow_denial = true;
                            let mut check = vec![0x48, 0xb9];
                            check.extend((-7i64).to_le_bytes());
                            assert!(output.bytes().windows(check.len()).any(|w| w == check));
                        }
                        if p.abi.semantic() == P::Push {
                            saw_push_full = true;
                            let mut check = vec![0x48, 0xb9];
                            check.extend((-4i64).to_le_bytes());
                            assert!(output.bytes().windows(check.len()).any(|w| w == check));
                        }
                    }
                    SiteKind::User(u) => {
                        user_count += 1;
                        assert_eq!(
                            emitted.site.observer_target(),
                            ResourceGraphTarget::Function(u.source.callee as u16)
                        );
                    }
                }
            }
        }
        assert_eq!(&primitive, abi.primitives());
        assert_eq!(primitive.len(), 7);
        assert!(user_count > 0 && saw_grow_denial && saw_push_full);
    }

    #[test]
    fn zero_reserve_move_and_capture_negative_cases() {
        let verified = proof(
            r#"
#[verified] fn main()->u8 effects [Alloc] ensures {result==42} {
    let v:Vec<u8>=vec_empty::<u8>();
    let mut renamed:Vec<u8>=v;
    let ready:bool=vec_try_reserve(&mut renamed,0);
    vec_drop(renamed);
    if ready { return 42; }
    return 99;
}
"#,
        );
        let prepared = prepare_closed_resource_plan(verified.execution_plan().unwrap()).unwrap();
        let graph = prepare_bounded_resource_graph(&prepared).unwrap();
        let abi = ResourceAbi::new(&graph).unwrap();
        let id = abi.entry();
        let output = fragments(&abi, id).unwrap();
        assert_eq!(output.calls().len(), 3);
        assert!(
            output.calls().iter().all(
                |c| matches!(&c.site.kind,SiteKind::Primitive(p) if p.abi.semantic()!=P::Grow)
            )
        );
        assert!(ResourceAssembler::new(&abi, 64).is_err());
        assert!(ResourceAssembler::new(&abi, id).unwrap().finish().is_err());
        let mut bad = ResourceAssembler::new(&abi, id).unwrap();
        let source = &abi.sites()[0];
        bad.emit_primitive(source.block, source.instruction)
            .unwrap();
        assert!(
            bad.emit_primitive(source.block, source.instruction)
                .is_err()
        );
        let mut bad = ResourceAssembler::new(&abi, id).unwrap();
        assert!(bad.emit_close(usize::MAX).is_err());
        let mut bad = ResourceAssembler::new(&abi, id).unwrap();
        // Scalar planner cannot sneak in an unbound local call.
        asm(bad.body().call_local(FunctionId::new(id))).unwrap();
        let frame = abi.frame(id).unwrap();
        for &block in frame.schedule() {
            for (i, op) in frame.source().blocks[block].instructions.iter().enumerate() {
                match op {
                    ex::Instruction::Copy { .. }
                    | ex::Instruction::Binary { .. }
                    | ex::Instruction::Not { .. } => (),
                    ex::Instruction::Transfer { .. } => bad.emit_transfer(block, i).unwrap(),
                    ex::Instruction::Call(_) => bad.emit_user_call(block, i).unwrap(),
                    _ => bad.emit_primitive(block, i).unwrap(),
                }
            }
            if matches!(frame.source().blocks[block].exit, ex::Exit::Close(_)) {
                bad.emit_close(block).unwrap();
            }
        }
        assert!(bad.finish().is_err());
    }
}
