//! First closed scalar O0 lowering. This module consumes only a sealed
//! verification token, never deserialized or caller-supplied code plans.
//! Arithmetic is ordinary Rable *checked* arithmetic: the proof establishes
//! representability, so fixed-width x86 instructions are equivalent on every
//! admitted execution. This does not introduce wrapping source arithmetic.
use super::Text;
use super::abi::ClosedFrame;
use super::asm::{Assembler, Condition, Register, StackSlot};
use rable_logic::VerifiedProgram;
use rable_mir::{BinOp, BlockId, Expr, ExprKind, Function, Place, Statement, Terminator, Ty, UnOp};
use std::collections::{BTreeSet, VecDeque};

pub(super) const MAX_BLOCKS: usize = 256;
pub(super) const MAX_LOCALS: usize = 256;
const MAX_DEPTH: usize = 64;
pub(super) const MAX_ACTIONS: usize = 16_384;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Binary {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Eq,
    Ne,
    Below,
    BelowEq,
    Above,
    AboveEq,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Action {
    Imm(u64),
    Load(usize),
    Store(usize),
    // Left operand is saved before evaluation of the right operand in RAX.
    Binary { op: Binary, lhs: usize },
    Complement(u64),
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum StatementPlan {
    Checked(u32),
    Assign(Vec<Action>),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Tail {
    Jump(BlockId),
    Branch {
        condition: Vec<Action>,
        yes: BlockId,
        no: BlockId,
    },
    Return(Vec<Action>),
    Trap,
}
#[derive(Clone, Debug, Eq, PartialEq)]
struct BlockPlan {
    statements: Vec<StatementPlan>,
    tail: Tail,
}
#[derive(Debug)]
struct Plan<'p> {
    proof: &'p VerifiedProgram,
    function: usize,
    entry: BlockId,
    locals: usize,
    slots: usize,
    blocks: Vec<BlockPlan>,
}

fn error(why: &str) -> String {
    format!("private scalar O0: {why}")
}
pub(super) fn scalar(t: &Ty) -> bool {
    matches!(t, Ty::U64 | Ty::Bool)
}
fn unsigned(t: &Ty) -> bool {
    *t == Ty::U64
}

pub(super) struct Planner<'a> {
    pub(super) function: &'a Function,
    pub(super) slots: usize,
    pub(super) actions: usize,
}
impl Planner<'_> {
    pub(super) fn append(&mut self, to: &mut Vec<Action>, op: Action) -> Result<(), String> {
        self.actions = self
            .actions
            .checked_add(1)
            .ok_or_else(|| error("action overflow"))?;
        if self.actions > MAX_ACTIONS {
            return Err(error("action limit"));
        }
        to.push(op);
        Ok(())
    }

    pub(super) fn local(&self, id: usize, ty: &Ty) -> Result<(), String> {
        if self.function.locals.get(id).is_none_or(|l| &l.ty != ty) {
            return Err(error("local identity/type mismatch"));
        }
        Ok(())
    }

    fn expression(
        &mut self,
        e: &Expr,
        depth: usize,
        scratch: usize,
        out: &mut Vec<Action>,
    ) -> Result<(), String> {
        if depth > MAX_DEPTH || !scalar(&e.ty) {
            return Err(error("expression depth or scalar type outside subset"));
        }
        match &e.kind {
            ExprKind::Int(n) if unsigned(&e.ty) => {
                let (_, max) = e.ty.integer_bounds().ok_or_else(|| error("integer type"))?;
                if *n < 0 || *n > max {
                    return Err(error("integer literal out of range"));
                }
                self.append(out, Action::Imm(*n as u64))
            }
            ExprKind::Bool(b) if e.ty == Ty::Bool => self.append(out, Action::Imm(u64::from(*b))),
            ExprKind::Local(id) => {
                self.local(*id, &e.ty)?;
                self.append(out, Action::Load(*id))
            }
            // Only a same-U64 cast is admitted; narrower/signed source
            // representations are outside this first ABI.
            ExprKind::Cast(x) if unsigned(&e.ty) && unsigned(&x.ty) => {
                self.expression(x, depth + 1, scratch, out)
            }
            ExprKind::Unary(op, x) => {
                let mask = match (op, &e.ty, &x.ty) {
                    (UnOp::Not, Ty::Bool, Ty::Bool) => 1,
                    (UnOp::BitNot, Ty::U64, Ty::U64) => u64::MAX,
                    _ => return Err(error("unsupported unary expression")),
                };
                self.expression(x, depth + 1, scratch, out)?;
                self.append(out, Action::Complement(mask))
            }
            ExprKind::Binary(op, a, b) => {
                if a.ty != b.ty {
                    return Err(error("binary operand types differ"));
                }
                let op = match op {
                    BinOp::Add if unsigned(&a.ty) && e.ty == a.ty => Binary::Add,
                    BinOp::Sub if unsigned(&a.ty) && e.ty == a.ty => Binary::Sub,
                    BinOp::Mul if unsigned(&a.ty) && e.ty == a.ty => Binary::Mul,
                    BinOp::BitAnd if unsigned(&a.ty) && e.ty == a.ty => Binary::And,
                    BinOp::BitOr if unsigned(&a.ty) && e.ty == a.ty => Binary::Or,
                    BinOp::BitXor if unsigned(&a.ty) && e.ty == a.ty => Binary::Xor,
                    BinOp::Eq if scalar(&a.ty) && e.ty == Ty::Bool => Binary::Eq,
                    BinOp::Ne if scalar(&a.ty) && e.ty == Ty::Bool => Binary::Ne,
                    BinOp::Lt if unsigned(&a.ty) && e.ty == Ty::Bool => Binary::Below,
                    BinOp::Le if unsigned(&a.ty) && e.ty == Ty::Bool => Binary::BelowEq,
                    BinOp::Gt if unsigned(&a.ty) && e.ty == Ty::Bool => Binary::Above,
                    BinOp::Ge if unsigned(&a.ty) && e.ty == Ty::Bool => Binary::AboveEq,
                    // Source &&/|| already lower to real CFG branches.
                    // Never silently implement raw short-circuit MIR eagerly.
                    _ => return Err(error("unsupported binary expression")),
                };
                self.expression(a, depth + 1, scratch, out)?;
                self.slots = self.slots.max(
                    scratch
                        .checked_add(1)
                        .ok_or_else(|| error("slot overflow"))?,
                );
                self.append(out, Action::Store(scratch))?;
                self.expression(b, depth + 1, scratch + 1, out)?;
                self.append(out, Action::Binary { op, lhs: scratch })
            }
            _ => Err(error("unsupported executable expression")),
        }
    }

    pub(super) fn value(&mut self, expr: &Expr) -> Result<Vec<Action>, String> {
        let mut out = vec![];
        self.expression(expr, 0, self.function.locals.len(), &mut out)?;
        Ok(out)
    }
}

pub(super) fn edges(tail: &Tail) -> Vec<BlockId> {
    match tail {
        Tail::Jump(to) => vec![*to],
        Tail::Branch { yes, no, .. } if yes == no => vec![*yes],
        Tail::Branch { yes, no, .. } => vec![*yes, *no],
        Tail::Return(_) | Tail::Trap => vec![],
    }
}

pub(super) fn read_write(
    actions: &[Action],
    initialized: &mut BTreeSet<usize>,
    locals: usize,
    slots: usize,
) -> Result<(), String> {
    let mut temporary = BTreeSet::new();
    for action in actions {
        match *action {
            Action::Load(id) if id < locals && initialized.contains(&id) => {}
            Action::Load(_) => return Err(error("uninitialized source local at CFG join")),
            Action::Store(id) if id < locals => {
                initialized.insert(id);
            }
            Action::Store(id) if id < slots => {
                temporary.insert(id);
            }
            Action::Store(_) => return Err(error("stack slot outside frame")),
            Action::Binary { lhs, .. } if temporary.contains(&lhs) => {}
            Action::Binary { .. } => return Err(error("uninitialized scratch operand")),
            _ => {}
        }
    }
    Ok(())
}

// Independently enforce a simple acyclic CFG and conservative definite
// initialization. Dead blocks are exact proof exclusions only. A source
// program needing path-sensitive initialization can fail closed here rather
// than using uninitialized native stack bytes.
fn validate_flow(plan: &Plan<'_>) -> Result<(), String> {
    let n = plan.blocks.len();
    let mut incoming = vec![0usize; n];
    for b in &plan.blocks {
        for to in edges(&b.tail) {
            if to >= n {
                return Err(error("branch target outside source CFG"));
            }
            if !matches!(plan.blocks[to].tail, Tail::Trap) {
                incoming[to] += 1;
            }
        }
    }
    if incoming[plan.entry] != 0 || matches!(plan.blocks[plan.entry].tail, Tail::Trap) {
        return Err(error("entry has predecessor or is dead"));
    }
    let mut queue = VecDeque::from([plan.entry]);
    let mut states: Vec<Option<BTreeSet<usize>>> = vec![None; n];
    states[plan.entry] = Some(BTreeSet::new());
    let mut visited = 0;
    while let Some(id) = queue.pop_front() {
        let mut initialized = states[id]
            .take()
            .ok_or_else(|| error("missing predecessor state"))?;
        let b = &plan.blocks[id];
        visited += 1;
        for s in &b.statements {
            if let StatementPlan::Assign(actions) = s {
                read_write(actions, &mut initialized, plan.locals, plan.slots)?;
            }
        }
        if let Tail::Branch { condition, .. } | Tail::Return(condition) = &b.tail {
            read_write(condition, &mut initialized, plan.locals, plan.slots)?;
        }
        for to in edges(&b.tail) {
            if matches!(plan.blocks[to].tail, Tail::Trap) {
                continue;
            }
            if let Some(state) = &mut states[to] {
                state.retain(|local| initialized.contains(local));
            } else {
                states[to] = Some(initialized.clone());
            }
            incoming[to] = incoming[to]
                .checked_sub(1)
                .ok_or_else(|| error("invalid acyclic edge"))?;
            if incoming[to] == 0 {
                queue.push_back(to);
            }
        }
    }
    if visited
        != plan
            .blocks
            .iter()
            .filter(|b| !matches!(b.tail, Tail::Trap))
            .count()
    {
        return Err(error("cyclic or disconnected non-dead blocks"));
    }
    Ok(())
}

fn plan(proof: &VerifiedProgram) -> Result<Plan<'_>, String> {
    let [f] = proof.program().functions.as_slice() else {
        return Err(error("exactly one closed main required"));
    };
    if f.name != "main" {
        return Err(error(
            "main signature/contract/shape outside closed total scalar subset",
        ));
    }
    plan_for(proof, 0)
}

// Select the function by index in the retained original proof. The public
// Linux route still uses the main-only wrapper above; the private object
// route obtains its index from the shared original freestanding policy.
fn plan_for(proof: &VerifiedProgram, function: usize) -> Result<Plan<'_>, String> {
    let f = proof
        .program()
        .functions
        .get(function)
        .ok_or_else(|| error("selected source function absent"))?;
    if !f.params.is_empty()
        || !f.verified
        || !f.total
        || !scalar(&f.ret)
        || f.locals.len() > MAX_LOCALS
        || f.locals.iter().any(|l| !scalar(&l.ty))
        || f.blocks.is_empty()
        || f.blocks.len() > MAX_BLOCKS
        || f.entry >= f.blocks.len()
        || f.requires
            .iter()
            .any(|p| p.ty != Ty::Bool || p.kind != ExprKind::Bool(true))
    {
        return Err(error(
            "entry signature/contract/shape outside closed total scalar subset",
        ));
    }
    let mut p = Planner {
        function: f,
        slots: f.locals.len(),
        actions: 0,
    };
    let mut blocks = vec![];
    let mut check_ids = BTreeSet::new();
    for (id, source) in f.blocks.iter().enumerate() {
        let dead = proof.block_unreachable(&f.name, id);
        // Reject unsupported executable constructs even in proven-dead
        // source blocks. A dead block's check is never treated as proved.
        let mut statements = vec![];
        for statement in &source.statements {
            p.actions = p
                .actions
                .checked_add(1)
                .ok_or_else(|| error("statement overflow"))?;
            if p.actions > MAX_ACTIONS {
                return Err(error("statement limit"));
            }
            match statement {
                Statement::Call { .. } => return Err(error("calls not admitted")),
                Statement::Assign {
                    place: Place::Local(local),
                    value,
                } => {
                    p.local(*local, &value.ty)?;
                    let mut actions = p.value(value)?;
                    p.append(&mut actions, Action::Store(*local))?;
                    statements.push(StatementPlan::Assign(actions));
                }
                Statement::Assign { .. } => return Err(error("nonlocal place not admitted")),
                Statement::Check { id, .. } => {
                    if !check_ids.insert(*id) || (!dead && !proof.check_proved(&f.name, *id)) {
                        return Err(error("unbound source check"));
                    }
                    statements.push(StatementPlan::Checked(*id));
                }
            }
        }
        let target = |to: BlockId| -> Result<BlockId, String> {
            if to >= f.blocks.len() {
                Err(error("invalid source block target"))
            } else {
                Ok(to)
            }
        };
        let tail = match &source.terminator {
            Terminator::Goto(to) => Tail::Jump(target(*to)?),
            Terminator::Branch {
                condition,
                then_block,
                else_block,
            } if condition.ty == Ty::Bool => Tail::Branch {
                condition: p.value(condition)?,
                yes: target(*then_block)?,
                no: target(*else_block)?,
            },
            Terminator::Return(expr) if expr.ty == f.ret => Tail::Return(p.value(expr)?),
            Terminator::Unreachable if dead => Tail::Trap,
            _ => return Err(error("unsupported executable terminator")),
        };
        blocks.push(if dead {
            BlockPlan {
                statements: vec![],
                tail: Tail::Trap,
            }
        } else {
            BlockPlan { statements, tail }
        });
    }
    if p.slots > MAX_LOCALS {
        return Err(error("combined local/scratch frame exceeds 256 slots"));
    }
    let plan = Plan {
        proof,
        function,
        entry: f.entry,
        locals: f.locals.len(),
        slots: p.slots,
        blocks,
    };
    validate_flow(&plan)?;
    Ok(plan)
}

pub(super) fn asm_error(e: super::asm::AsmError) -> String {
    format!("private scalar O0 assembler: {e:?}")
}
fn slot(frame: &ClosedFrame, id: usize) -> Result<StackSlot, String> {
    if id < frame.local_count() {
        frame.local_slot(id)
    } else {
        frame.scratch_slot(id - frame.local_count())
    }
}
fn emit_actions(a: &mut Assembler, frame: &ClosedFrame, actions: &[Action]) -> Result<(), String> {
    emit_actions_with(a, actions, |id| slot(frame, id))
}

pub(super) fn emit_actions_with(
    a: &mut Assembler,
    actions: &[Action],
    role: impl Fn(usize) -> Result<StackSlot, String>,
) -> Result<(), String> {
    use Register::{Rax, Rcx};
    for &op in actions {
        match op {
            Action::Imm(n) => a.mov_imm(Rax, n).map_err(asm_error)?,
            Action::Load(i) => a.load(Rax, role(i)?).map_err(asm_error)?,
            Action::Store(i) => a.store(role(i)?, Rax).map_err(asm_error)?,
            Action::Complement(mask) => {
                a.mov_imm(Rcx, mask).map_err(asm_error)?;
                a.xor(Rax, Rcx).map_err(asm_error)?;
            }
            Action::Binary { op, lhs } => {
                a.load(Rcx, role(lhs)?).map_err(asm_error)?;
                match op {
                    Binary::Add => a.add(Rcx, Rax).map_err(asm_error)?,
                    Binary::Sub => a.sub(Rcx, Rax).map_err(asm_error)?,
                    Binary::Mul => a.imul(Rcx, Rax).map_err(asm_error)?,
                    Binary::And => a.and(Rcx, Rax).map_err(asm_error)?,
                    Binary::Or => a.or(Rcx, Rax).map_err(asm_error)?,
                    Binary::Xor => a.xor(Rcx, Rax).map_err(asm_error)?,
                    op => {
                        a.cmp(Rcx, Rax).map_err(asm_error)?;
                        let condition = match op {
                            Binary::Eq => Condition::Eq,
                            Binary::Ne => Condition::Ne,
                            Binary::Below => Condition::Below,
                            Binary::BelowEq => Condition::BelowEq,
                            Binary::Above => Condition::Above,
                            Binary::AboveEq => Condition::AboveEq,
                            _ => return Err(error("unrecognized compare")),
                        };
                        a.setcc(Rcx, condition).map_err(asm_error)?;
                    }
                }
                a.mov_reg(Rax, Rcx).map_err(asm_error)?;
            }
        }
    }
    Ok(())
}

/// Exact private function text, not an executable admission. A separate
/// independent decoder/model comparator is required before any wider use.
pub(super) fn lower(proof: &VerifiedProgram) -> Result<Text, String> {
    let plan = plan(proof)?;
    let frame = ClosedFrame::new(&plan.proof.program().functions[0], plan.slots - plan.locals)?;
    emit_plan(&plan, &frame)
}

/// Separate selected original entry, no synthetic `main`, source clone or
/// proof regeneration. Restrict to a closed function with no calls in this
/// first object subset. All unreachable/unselected source still belongs to
/// the same original proof-bearing program.
#[cfg(test)]
pub(super) fn lower_selected(proof: &VerifiedProgram, name: &str) -> Result<(usize, Text), String> {
    let program = proof.program();
    let selected = rable_mir::freestanding_entry(program, name)?;
    let function = program
        .functions
        .iter()
        .position(|f| std::ptr::eq(f, selected))
        .ok_or_else(|| error("selected function is not in original proof"))?;
    let plan = plan_for(proof, function)?;
    let frame = ClosedFrame::new_selected(selected, plan.slots - plan.locals)?;
    Ok((function, emit_plan(&plan, &frame)?))
}

fn emit_plan(plan: &Plan<'_>, frame: &ClosedFrame) -> Result<Text, String> {
    let source = &plan.proof.program().functions[plan.function];
    if frame.local_count() != plan.locals
        || frame.scratch_words() != plan.slots - plan.locals
        || frame.result() != super::abi::ScalarWord::from_ty(&source.ret)?
    {
        return Err(error(
            "ABI frame role geometry differs from verified scalar plan",
        ));
    }
    let mut a = Assembler::new();
    let labels = (0..plan.blocks.len())
        .map(|_| a.new_label().map_err(asm_error))
        .collect::<Result<Vec<_>, _>>()?;
    a.prologue(frame.layout()).map_err(asm_error)?;
    a.jmp(labels[plan.entry]).map_err(asm_error)?;
    for (id, b) in plan.blocks.iter().enumerate() {
        a.bind(labels[id]).map_err(asm_error)?;
        for s in &b.statements {
            match s {
                StatementPlan::Checked(check) => {
                    if !plan.proof.check_proved(&source.name, *check) {
                        return Err(error("retained check proof differs during emission"));
                    }
                }
                StatementPlan::Assign(actions) => emit_actions(&mut a, frame, actions)?,
            }
        }
        match &b.tail {
            Tail::Jump(to) => a.jmp(labels[*to]).map_err(asm_error)?,
            Tail::Branch { condition, yes, no } => {
                emit_actions(&mut a, frame, condition)?;
                a.test(Register::Rax, Register::Rax).map_err(asm_error)?;
                a.jcc(Condition::Ne, labels[*yes]).map_err(asm_error)?;
                a.jmp(labels[*no]).map_err(asm_error)?;
            }
            Tail::Return(actions) => {
                emit_actions(&mut a, frame, actions)?;
                a.epilogue().map_err(asm_error)?;
            }
            Tail::Trap => a.trap().map_err(asm_error)?,
        }
    }
    Text::new(a.finish().map_err(asm_error)?, 0)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn verify(source: &str) -> VerifiedProgram {
        let parsed = rable_syntax::parse(source).unwrap();
        let mir = rable_mir::lower(&parsed).unwrap();
        let report = rable_logic::verify(&mir);
        report
            .verified
            .unwrap_or_else(|| panic!("verified original source {source}: {:?}", report.findings))
    }
    #[test]
    fn scalar_plan_checks_exact_mir_and_stack_evaluation_order() {
        let proof = verify(
            "#[verified] #[total] fn main()->u64 ensures{result==42}{let x:u64=6;let y:u64=7;return x*y;}",
        );
        let p = plan(&proof).unwrap();
        assert_eq!(p.locals, proof.program().functions[0].locals.len());
        assert!(p.slots > p.locals);
        assert!(
            p.blocks
                .iter()
                .flat_map(|b| &b.statements)
                .any(|s| matches!(s,StatementPlan::Checked(id) if proof.check_proved("main",*id)))
        );
        assert!(p.blocks.iter().flat_map(|b| &b.statements).any(|s| match s {
            StatementPlan::Assign(a) => a.windows(4).any(|w| matches!(w,[Action::Load(_),Action::Store(i),Action::Load(_),Action::Binary{op:Binary::Mul,lhs}] if i==lhs)),
            _=>false,
        }));
        assert!(lower(&proof).is_ok());
    }
    #[test]
    fn unsigned_branch_and_bool_are_scalar_and_dead_blocks_are_exactly_excluded() {
        let proof = verify(
            "#[verified] #[total] fn main()->bool ensures{result==true}{let a:u64=18446744073709551615;let b:u64=1;if a>b{return true;}else{return false;}}",
        );
        let p = plan(&proof).unwrap();
        assert!(
            p.blocks
                .iter()
                .enumerate()
                .any(|(i, b)| matches!(b.tail, Tail::Trap) && proof.block_unreachable("main", i))
        );
        assert!(lower(&proof).is_ok());
    }
    #[test]
    fn unsupported_verified_operations_and_contracts_do_not_lower() {
        for source in [
            "#[verified] #[total] fn main()->u64 ensures{result==2}{let a:u64=4;return a/2;}",
            "#[verified] #[total] fn main()->u64 requires{1==1} ensures{result==1}{return 1;}",
            "#[verified] #[total] fn main()->i64 ensures{result==1}{return 1;}",
            "#[verified] #[total] fn main()->u8 ensures{result==1}{return 1;}",
            "#[verified] #[total] fn main(x:u64)->u64 ensures{result==x}{return x;}",
            "#[verified] #[total] fn main()->u64 ensures{result==1}{let a:[u64;1]=[1];return a[0];}",
            "#[verified] #[total] fn main()->u64 ensures{result==2}{let mut x:u64=0;while x<2 invariant{x<=2} decreases{2-x}{x=x+1;}return x;}",
            "#[verified] #[total] fn helper()->u64 ensures{result==1}{return 1;} #[verified] #[total] fn main()->u64 ensures{result==1}{return helper();}",
        ] {
            let proof = verify(source);
            assert!(
                plan(&proof).is_err(),
                "unsupported source admitted: {source}"
            );
        }
        // A contradictory entry precondition is not a verified program at
        // all: the original verifier already refuses vacuous assumptions.
        let source = rable_syntax::parse(
            "#[verified] #[total] fn main()->u64 requires{false} ensures{result==1}{return 1;}",
        )
        .unwrap();
        let mir = rable_mir::lower(&source).unwrap();
        assert!(rable_logic::verify(&mir).verified.is_none());
    }
    #[test]
    fn exact_bitwise_condition_and_checked_arithmetic_scope() {
        let proof = verify(
            "#[verified] #[total] fn main()->u64 ensures{result==42}{let a:u64=0x70;let b:u64=0x50;return ((a ^ b) & 0x30) | 0x0a;}",
        );
        assert!(lower(&proof).is_ok());
        let proof = verify(
            "#[verified] #[total] fn main()->bool ensures{result==true}{let a:bool=true;let b:bool=false;return a && !b;}",
        );
        assert!(lower(&proof).is_ok());
        let bad=rable_syntax::parse("#[verified] #[total] fn main()->u64 ensures{result==0}{let x:u64=18446744073709551615;return x+1;}").unwrap();
        let bad = rable_mir::lower(&bad).unwrap();
        assert!(rable_logic::verify(&bad).verified.is_none());
    }
    #[test]
    fn admission_is_bound_to_retained_verified_mir_not_original_mutable_program() {
        let source = rable_syntax::parse(
            "#[verified] #[total] fn main()->u64 ensures{result==42}{return 42;}",
        )
        .unwrap();
        let mut mir = rable_mir::lower(&source).unwrap();
        let proof = rable_logic::verify(&mir).verified.unwrap();
        let f = &mut mir.functions[0];
        let last = f
            .blocks
            .iter_mut()
            .find(|b| matches!(b.terminator, Terminator::Return(_)))
            .unwrap();
        last.terminator = Terminator::Return(Expr {
            ty: Ty::U64,
            kind: ExprKind::Int(7),
        });
        assert_ne!(&mir, proof.program());
        assert!(rable_logic::verify(&mir).verified.is_none());
        let retained = plan(&proof).unwrap();
        assert!(
            retained
                .blocks
                .iter()
                .any(|b| b.tail == Tail::Return(vec![Action::Imm(42)]))
        );
        assert!(lower(&proof).is_ok());
    }
}
