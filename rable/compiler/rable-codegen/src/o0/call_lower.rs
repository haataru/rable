//! Separate private direct-call extension of the accepted scalar O0 path.
//! Source proof and ABI metadata own exact source identities; the first
//! single-main emitter is unchanged. No public admission or host execution.
use super::abi::ScalarWord;
use super::asm::{
    Assembler, Condition, FunctionId as AssemblyId, Register, StackSlot, link_functions,
};
use super::direct::{DirectCallSite, DirectText, FunctionEntry};
use super::direct_abi::{DirectAbiPlan, FunctionFrame, FunctionId};
use super::lower::{
    Action, MAX_ACTIONS, MAX_BLOCKS, MAX_LOCALS, Planner, Tail, asm_error, edges,
    emit_actions_with, read_write, scalar,
};
use rable_logic::VerifiedProgram;
use rable_mir::{BlockId, ExprKind, Function, Place, Statement, Terminator, Ty};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

const MAX_FUNCTIONS: usize = 16;
const MAX_STATEMENTS: usize = 4096;

fn error(why: &str) -> String {
    format!("private direct O0 lowering: {why}")
}

#[derive(Debug)]
enum Step {
    Checked(u32),
    Assign(Vec<Action>),
    Call {
        destination: usize,
        // Exact argument order; each expression uses only the existing
        // scalar evaluation scratch bank. No staged value is overwritten.
        arguments: Vec<Vec<Action>>,
    },
}
#[derive(Debug)]
struct Block {
    steps: Vec<Step>,
    tail: Tail,
}
#[derive(Debug)]
struct Body {
    locals: usize,
    scratch: usize,
    staging: usize,
    actions: usize,
    blocks: Vec<Block>,
}
#[derive(Debug)]
struct Plan<'p> {
    abi: DirectAbiPlan<'p>,
    bodies: Vec<Body>,
}

fn body(proof: &VerifiedProgram, f: &Function) -> Result<Body, String> {
    if !f.verified
        || !f.total
        || !scalar(&f.ret)
        || f.locals.len() > MAX_LOCALS
        || f.locals.iter().any(|l| !scalar(&l.ty))
        || f.params.len() > 6
        || f.blocks.is_empty()
        || f.blocks.len() > MAX_BLOCKS
        || f.entry >= f.blocks.len()
        || f.requires
            .iter()
            .any(|p| p.ty != Ty::Bool || p.kind != ExprKind::Bool(true))
    {
        return Err(error("function outside exact total u64/bool direct subset"));
    }
    let params = f.params.iter().copied().collect::<BTreeSet<_>>();
    if params.len() != f.params.len()
        || params
            .iter()
            .any(|id| f.locals.get(*id).is_none_or(|l| l.mutable))
    {
        return Err(error("missing, duplicate or mutable parameter local"));
    }
    let mut p = Planner {
        function: f,
        slots: f.locals.len(),
        actions: 0,
    };
    let mut blocks = Vec::new();
    let mut check_ids = BTreeSet::new();
    let mut staging = 0usize;
    for (id, source) in f.blocks.iter().enumerate() {
        let dead = proof.block_unreachable(&f.name, id);
        let mut steps = Vec::new();
        for statement in &source.statements {
            p.actions = p
                .actions
                .checked_add(1)
                .ok_or_else(|| error("statement overflow"))?;
            if p.actions > MAX_ACTIONS {
                return Err(error("action budget"));
            }
            match statement {
                Statement::Call { dest, args, .. } => {
                    let local = f
                        .locals
                        .get(*dest)
                        .ok_or_else(|| error("call destination absent"))?;
                    if !scalar(&local.ty) || args.len() > 6 || args.iter().any(|a| !scalar(&a.ty)) {
                        return Err(error("call shape outside scalar ABI"));
                    }
                    staging = staging.max(args.len());
                    let arguments = args
                        .iter()
                        .map(|arg| p.value(arg))
                        .collect::<Result<Vec<_>, _>>()?;
                    // Charge every stage store, register load, CALL and
                    // immediate destination store, including dead sites.
                    p.actions = p
                        .actions
                        .checked_add(2 * args.len() + 2)
                        .ok_or_else(|| error("call action overflow"))?;
                    if p.actions > MAX_ACTIONS {
                        return Err(error("call action budget"));
                    }
                    steps.push(Step::Call {
                        destination: *dest,
                        arguments,
                    });
                }
                Statement::Assign {
                    place: Place::Local(local),
                    value,
                } => {
                    p.local(*local, &value.ty)?;
                    let mut actions = p.value(value)?;
                    p.append(&mut actions, Action::Store(*local))?;
                    steps.push(Step::Assign(actions));
                }
                Statement::Assign { .. } => return Err(error("nonlocal destination unsupported")),
                Statement::Check { id, .. } => {
                    if !check_ids.insert(*id) || (!dead && !proof.check_proved(&f.name, *id)) {
                        return Err(error("unbound original source check"));
                    }
                    steps.push(Step::Checked(*id));
                }
            }
        }
        let target = |to: BlockId| -> Result<BlockId, String> {
            if to >= f.blocks.len() {
                Err(error("target outside exact source CFG"))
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
            _ => return Err(error("unsupported source terminator")),
        };
        // Unsupported operations were checked above, even in exact
        // proof-excluded blocks. Only those blocks may lower to a trap.
        blocks.push(if dead {
            Block {
                steps: vec![],
                tail: Tail::Trap,
            }
        } else {
            Block { steps, tail }
        });
    }
    let scratch = p
        .slots
        .checked_sub(f.locals.len())
        .ok_or_else(|| error("scratch extent underflow"))?;
    if p.slots.checked_add(staging).is_none_or(|n| n > MAX_LOCALS) {
        return Err(error("combined word banks exceed frame limit"));
    }
    let body = Body {
        locals: f.locals.len(),
        scratch,
        staging,
        actions: p.actions,
        blocks,
    };
    flow(f, &body)?;
    Ok(body)
}

/// Same conservative acyclic definite-init analysis as the accepted scalar
/// path, now seeded only with exact parameter roles. A normal call adds
/// only its destination after all ordered argument expressions have read
/// the caller's initialized state. No callee can initialize a caller local.
fn flow(f: &Function, body: &Body) -> Result<(), String> {
    let n = body.blocks.len();
    let mut incoming = vec![0usize; n];
    for b in &body.blocks {
        for to in edges(&b.tail) {
            if to >= n {
                return Err(error("invalid CFG target"));
            }
            if !matches!(body.blocks[to].tail, Tail::Trap) {
                incoming[to] += 1;
            }
        }
    }
    if incoming[f.entry] != 0 || matches!(body.blocks[f.entry].tail, Tail::Trap) {
        return Err(error("entry has incoming edge or is dead"));
    }
    let mut queue = VecDeque::from([f.entry]);
    let mut states: Vec<Option<BTreeSet<usize>>> = vec![None; n];
    states[f.entry] = Some(f.params.iter().copied().collect());
    let mut visited = 0;
    let extent = body.locals + body.scratch; // never includes staging bank
    while let Some(id) = queue.pop_front() {
        let mut initialized = states[id]
            .take()
            .ok_or_else(|| error("missing incoming state"))?;
        let block = &body.blocks[id];
        visited += 1;
        for step in &block.steps {
            match step {
                Step::Checked(_) => {}
                Step::Assign(actions) => {
                    read_write(actions, &mut initialized, body.locals, extent)?
                }
                Step::Call {
                    destination,
                    arguments,
                } => {
                    for expr in arguments {
                        if expr
                            .iter()
                            .any(|a| matches!(a, Action::Store(slot) if *slot < body.locals))
                        {
                            return Err(error("argument evaluation overwrites source local"));
                        }
                        read_write(expr, &mut initialized, body.locals, extent)?;
                    }
                    initialized.insert(*destination);
                }
            }
        }
        if let Tail::Branch { condition, .. } | Tail::Return(condition) = &block.tail {
            read_write(condition, &mut initialized, body.locals, extent)?;
        }
        for to in edges(&block.tail) {
            if matches!(body.blocks[to].tail, Tail::Trap) {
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
        != body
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
    plan_for(proof, None)
}
fn plan_for<'a>(proof: &'a VerifiedProgram, selected: Option<&str>) -> Result<Plan<'a>, String> {
    let functions = &proof.program().functions;
    if functions.is_empty() || functions.len() > MAX_FUNCTIONS {
        return Err(error("function count budget"));
    }
    let mut bodies = Vec::new();
    let (mut blocks, mut statements, mut actions) = (0usize, 0usize, 0usize);
    for f in functions {
        blocks = blocks
            .checked_add(f.blocks.len())
            .ok_or_else(|| error("block count overflow"))?;
        for b in &f.blocks {
            statements = statements
                .checked_add(b.statements.len())
                .ok_or_else(|| error("statement count overflow"))?;
        }
        if blocks > MAX_BLOCKS || statements > MAX_STATEMENTS {
            return Err(error("aggregate source CFG budget"));
        }
        let b = body(proof, f)?;
        actions = actions
            .checked_add(b.actions)
            .ok_or_else(|| error("module action count overflow"))?;
        if actions > MAX_ACTIONS {
            return Err(error("aggregate action budget"));
        }
        bodies.push(b);
    }
    let scratch = bodies.iter().map(|b| b.scratch).collect::<Vec<_>>();
    // One authority for closed source graph, exact signature/param/dest
    // identity, recursion, stored dead-edge scan and active frame bounds.
    let abi = match selected {
        Some(entry) => DirectAbiPlan::from_selected_proof(proof, &scratch, entry)?,
        None => DirectAbiPlan::from_proof(proof, &scratch)?,
    };
    if !std::ptr::eq(abi.proof(), proof) || abi.function_count() != bodies.len() {
        return Err(error("ABI not bound to exact retained proof"));
    }
    for (index, b) in bodies.iter().enumerate() {
        let id = abi
            .id_at(index)
            .ok_or_else(|| error("source function ID absent"))?;
        let f = abi
            .function(id)
            .ok_or_else(|| error("source body absent"))?;
        let frame = abi.frame(id).ok_or_else(|| error("source frame absent"))?;
        if !std::ptr::eq(f, &functions[index])
            || frame.local_words() != b.locals
            || frame.scratch_words() != b.scratch
            || frame.staging_words() != b.staging
        {
            return Err(error(
                "ABI frame or source identity differs from planned body",
            ));
        }
    }
    Ok(Plan { abi, bodies })
}

fn reg(position: usize) -> Result<Register, String> {
    Register::sysv_argument(position).map_err(asm_error)
}
fn scalar_slot(frame: &FunctionFrame, id: usize) -> Result<StackSlot, String> {
    if id < frame.local_words() {
        frame.local(id)
    } else {
        frame.scratch(id - frame.local_words())
    }
}
fn emit_expr(a: &mut Assembler, frame: &FunctionFrame, actions: &[Action]) -> Result<(), String> {
    emit_actions_with(a, actions, |id| scalar_slot(frame, id))
}

#[derive(Clone, Copy, Debug)]
struct Site {
    caller: usize,
    block: usize,
    statement: usize,
    callee: usize,
    local_return: usize,
}

/// Emit separate function texts and link exact typed callee-entry
/// relocations. The resulting DirectText is still only a private candidate,
/// with no decoder admission or permission to run it.
pub(super) fn lower_direct(proof: &VerifiedProgram) -> Result<DirectText, String> {
    emit_plan(plan(proof)?)
}

pub(super) fn lower_direct_selected(
    proof: &VerifiedProgram,
    entry: &str,
) -> Result<DirectText, String> {
    emit_plan(plan_for(proof, Some(entry))?)
}

fn emit_plan(plan: Plan<'_>) -> Result<DirectText, String> {
    let abi = &plan.abi;
    let proof = abi.proof();
    let mut relocatable = vec![];
    let mut local_sites = BTreeMap::new();
    for (index, body) in plan.bodies.iter().enumerate() {
        let fid: FunctionId = abi.id_at(index).ok_or_else(|| error("missing source ID"))?;
        let f = abi
            .function(fid)
            .ok_or_else(|| error("missing source function"))?;
        let frame = abi
            .frame(fid)
            .ok_or_else(|| error("missing source frame"))?;
        let mut a = Assembler::new();
        let labels = (0..body.blocks.len())
            .map(|_| a.new_label().map_err(asm_error))
            .collect::<Result<Vec<_>, _>>()?;
        a.prologue(frame.layout()).map_err(asm_error)?;
        for (i, param) in abi.parameters(fid)?.iter().enumerate() {
            if param.position != i
                || f.params.get(i) != Some(&param.local)
                || ScalarWord::from_ty(&f.locals[param.local].ty)? != param.word
                || frame.local(param.local)? != param.received_in
            {
                return Err(error("parameter ABI/source role mismatch"));
            }
            a.store(param.received_in, reg(i)?).map_err(asm_error)?;
        }
        a.jmp(labels[f.entry]).map_err(asm_error)?;
        for (block_id, block) in body.blocks.iter().enumerate() {
            a.bind(labels[block_id]).map_err(asm_error)?;
            for (statement, step) in block.steps.iter().enumerate() {
                match step {
                    Step::Checked(check) => {
                        if !proof.check_proved(&f.name, *check) {
                            return Err(error("source check proof changed"));
                        }
                    }
                    Step::Assign(actions) => emit_expr(&mut a, frame, actions)?,
                    Step::Call {
                        destination,
                        arguments,
                    } => {
                        let site = abi
                            .sites()
                            .iter()
                            .find(|s| {
                                s.caller == fid && s.block == block_id && s.statement == statement
                            })
                            .ok_or_else(|| error("exact source call ABI absent"))?;
                        let Some(Statement::Call {
                            function,
                            dest,
                            args,
                        }) = f.blocks[block_id].statements.get(statement)
                        else {
                            return Err(error("source statement no longer exact call"));
                        };
                        let callee = abi
                            .function(site.callee)
                            .ok_or_else(|| error("missing exact callee"))?;
                        if &callee.name != function
                            || *dest != *destination
                            || site.destination != *destination
                            || site.arguments.len() != arguments.len()
                            || args.len() != arguments.len()
                            || site.result_slot != frame.local(*destination)?
                            || site.result != ScalarWord::from_ty(&f.locals[*destination].ty)?
                        {
                            return Err(error("source call binding differs from ABI"));
                        }
                        // Complete *all* source argument evaluations before
                        // moving any of them to caller-saved argument regs.
                        for (i, (arg, actions)) in site.arguments.iter().zip(arguments).enumerate()
                        {
                            if arg.position != i
                                || !std::ptr::eq(arg.actual, &args[i])
                                || callee.params.get(i) != Some(&arg.formal)
                                || ScalarWord::from_ty(&arg.actual.ty)? != arg.word
                                || frame.staging(i)? != arg.staged_in
                                || abi
                                    .frame(site.callee)
                                    .ok_or_else(|| error("callee frame absent"))?
                                    .local(arg.formal)?
                                    != arg.received_in
                            {
                                return Err(error("actual argument order/type/slot mismatch"));
                            }
                            emit_expr(&mut a, frame, actions)?;
                            a.store(arg.staged_in, Register::Rax).map_err(asm_error)?;
                        }
                        for (i, arg) in site.arguments.iter().enumerate() {
                            a.load(reg(i)?, arg.staged_in).map_err(asm_error)?;
                        }
                        let target = AssemblyId::new(site.callee.index());
                        let call = a.call_local(target).map_err(asm_error)?;
                        if call.target != target
                            || call.opcode_offset.checked_add(5) != Some(call.return_offset)
                        {
                            return Err(error("assembler call witness differs"));
                        }
                        // Immediately bind returned RAX to exact source
                        // destination. No implicit live register across call.
                        a.store(site.result_slot, Register::Rax)
                            .map_err(asm_error)?;
                        if local_sites
                            .insert(
                                (index, call.opcode_offset),
                                Site {
                                    caller: index,
                                    block: block_id,
                                    statement,
                                    callee: site.callee.index(),
                                    local_return: call.return_offset,
                                },
                            )
                            .is_some()
                        {
                            return Err(error("duplicate source call relocation"));
                        }
                    }
                }
            }
            match &block.tail {
                Tail::Jump(to) => a.jmp(labels[*to]).map_err(asm_error)?,
                Tail::Branch { condition, yes, no } => {
                    emit_expr(&mut a, frame, condition)?;
                    a.test(Register::Rax, Register::Rax).map_err(asm_error)?;
                    a.jcc(Condition::Ne, labels[*yes]).map_err(asm_error)?;
                    a.jmp(labels[*no]).map_err(asm_error)?;
                }
                Tail::Return(actions) => {
                    emit_expr(&mut a, frame, actions)?;
                    a.epilogue().map_err(asm_error)?;
                }
                Tail::Trap => a.trap().map_err(asm_error)?,
            }
        }
        relocatable.push(
            a.finish_relocatable(AssemblyId::new(index))
                .map_err(asm_error)?,
        );
    }
    let expected_live = abi
        .sites()
        .iter()
        .filter(|s| {
            abi.function(s.caller)
                .is_some_and(|f| !proof.block_unreachable(&f.name, s.block))
        })
        .count();
    if local_sites.len() != expected_live {
        return Err(error(
            "live source call-site count differs; dead calls must not emit",
        ));
    }
    let linked =
        link_functions(relocatable, AssemblyId::new(abi.entry().index())).map_err(asm_error)?;
    let (bytes, ranges, sites) = linked.into_parts();
    let mut entries = vec![];
    for range in ranges {
        let id = abi
            .id_at(range.function.index())
            .ok_or_else(|| error("linked function outside source graph"))?;
        let frame = abi.frame(id).ok_or_else(|| error("linked frame absent"))?;
        if range.frame_bytes != frame.layout().frame_bytes() {
            return Err(error("linked frame extent differs from proof-bound plan"));
        }
        entries.push(FunctionEntry {
            function: id.index(),
            start: range.start,
            end: range.end,
            frame_bytes: range.frame_bytes,
            scratch_words: frame.scratch_words(),
        });
    }
    let mut calls = vec![];
    for call in sites {
        let site = local_sites
            .remove(&(call.caller.index(), call.local_opcode_offset))
            .ok_or_else(|| error("linked call lacks source witness"))?;
        if site.callee != call.target.index()
            || site.local_return != call.local_return_offset
            || call.opcode_offset.checked_add(5) != Some(call.return_offset)
        {
            return Err(error("linked call witness differs"));
        }
        calls.push(DirectCallSite {
            caller: site.caller,
            block: site.block,
            statement: site.statement,
            callee: site.callee,
            offset: call.opcode_offset,
        });
    }
    if !local_sites.is_empty() {
        return Err(error("missing linked source call witness"));
    }
    DirectText::new(bytes, entries, calls)
}

/// Original selected parameterized scalar body, no calls (even proof-dead),
/// no invented function or renamed entry. Reuse the exact parameter-seeded
/// planner and source-role/checked expression emission. External transport
/// belongs to the separate checked wrapper, never this body.
#[cfg(test)]
pub(super) fn lower_scalar_object_body(
    proof: &VerifiedProgram,
    entry: &str,
) -> Result<(usize, super::asm::RelocatableFunction), String> {
    let source = rable_mir::freestanding_scalar_entry(proof.program(), entry)?;
    let id = proof
        .program()
        .functions
        .iter()
        .position(|f| std::ptr::eq(f, source))
        .ok_or_else(|| error("selected scalar function identity absent"))?;
    if id >= 63
        || source
            .blocks
            .iter()
            .flat_map(|b| &b.statements)
            .any(|s| matches!(s, Statement::Call { .. }))
    {
        return Err(error(
            "checked scalar object requires noncalling source and reserved wrapper ID",
        ));
    }
    let body = body(proof, source)?;
    if body.staging != 0 {
        return Err(error("unexpected scalar object staging"));
    }
    let frame = FunctionFrame::new(body.locals, body.scratch, 0)?;
    let mut a = Assembler::new();
    let labels = (0..body.blocks.len())
        .map(|_| a.new_label().map_err(asm_error))
        .collect::<Result<Vec<_>, _>>()?;
    a.prologue(frame.layout()).map_err(asm_error)?;
    for (position, &local) in source.params.iter().enumerate() {
        a.store(frame.local(local)?, reg(position)?)
            .map_err(asm_error)?;
    }
    a.jmp(labels[source.entry]).map_err(asm_error)?;
    for (id, b) in body.blocks.iter().enumerate() {
        a.bind(labels[id]).map_err(asm_error)?;
        for step in &b.steps {
            match step {
                Step::Checked(check) if proof.check_proved(&source.name, *check) => {}
                Step::Checked(_) => return Err(error("selected scalar object proof check absent")),
                Step::Assign(actions) => emit_expr(&mut a, &frame, actions)?,
                Step::Call { .. } => return Err(error("selected scalar object unexpected call")),
            }
        }
        match &b.tail {
            Tail::Jump(to) => a.jmp(labels[*to]).map_err(asm_error)?,
            Tail::Branch { condition, yes, no } => {
                emit_expr(&mut a, &frame, condition)?;
                a.test(Register::Rax, Register::Rax).map_err(asm_error)?;
                a.jcc(Condition::Ne, labels[*yes]).map_err(asm_error)?;
                a.jmp(labels[*no]).map_err(asm_error)?;
            }
            Tail::Return(actions) => {
                emit_expr(&mut a, &frame, actions)?;
                a.epilogue().map_err(asm_error)?;
            }
            Tail::Trap => a.trap().map_err(asm_error)?,
        }
    }
    Ok((
        id,
        a.finish_relocatable(AssemblyId::new(id))
            .map_err(asm_error)?,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn verify(source: &str) -> Result<VerifiedProgram, String> {
        let parsed = rable_syntax::parse(source).map_err(|e| format!("{e:?}"))?;
        let mir = rable_mir::lower(&parsed).map_err(|e| format!("{e:?}"))?;
        rable_logic::verify(&mir)
            .verified
            .ok_or_else(|| "original proof unavailable".into())
    }
    #[test]
    fn exact_mir_call_arguments_and_repeated_nested_frames() {
        let p=verify("#[verified] #[total] fn sentinel()->u64 ensures{result==3}{return 3;} #[verified] #[total] fn main()->u64 ensures{result==42}{let x:u64=sentinel();let y:u64=relay(x,true);return y;} #[verified] #[total] fn relay(a:u64,flag:bool)->u64 ensures{result==42}{let n:u64=sentinel();if flag{return 42;}else{return 42;}}").unwrap();
        let planned = plan(&p).unwrap();
        assert_eq!(planned.abi.entry().index(), 1);
        assert_eq!(planned.abi.function_count(), 3);
        assert_eq!(planned.abi.max_depth(), 3);
        assert_eq!(planned.abi.sites().len(), 3);
        let relay = planned
            .abi
            .sites()
            .iter()
            .find(|s| s.arguments.len() == 2)
            .unwrap();
        assert_eq!(relay.arguments[0].word, ScalarWord::U64);
        assert_eq!(relay.arguments[1].word, ScalarWord::Bool);
        let caller = &planned.bodies[relay.caller.index()];
        let Step::Call {
            destination,
            arguments,
        } = &caller.blocks[relay.block].steps[relay.statement]
        else {
            panic!("source call plan absent")
        };
        assert_eq!(*destination, relay.destination);
        assert_eq!(arguments.len(), 2);
        assert!(lower_direct(&p).is_ok());
    }
    #[test]
    fn exact_dead_site_is_checked_but_never_emitted() {
        let p=verify("#[verified] #[total] fn main()->u64 ensures{result==42}{if true{return 42;}else{return helper();}} #[verified] #[total] fn helper()->u64 ensures{result==5}{return 5;}").unwrap();
        let planned = plan(&p).unwrap();
        let site = &planned.abi.sites()[0];
        let f = planned.abi.function(site.caller).unwrap();
        assert!(p.block_unreachable(&f.name, site.block));
        assert!(matches!(
            planned.bodies[site.caller.index()].blocks[site.block].tail,
            Tail::Trap
        ));
        assert!(lower_direct(&p).is_ok());
    }

    #[test]
    fn six_arguments_use_distinct_exact_staging_slots_and_param_roles() {
        let p=verify("#[verified] #[total] fn main()->u64 ensures{result==42}{let x:u64=18446744073709551615;return pass(x,true,3,false,5,42);} #[verified] #[total] fn pass(a:u64,b:bool,c:u64,d:bool,e:u64,last:u64)->u64 ensures{result==last}{return last;}").unwrap();
        let planned = plan(&p).unwrap();
        let site = &planned.abi.sites()[0];
        let frame = planned.abi.frame(site.caller).unwrap();
        assert_eq!(site.arguments.len(), 6);
        assert_eq!(frame.staging_words(), 6);
        for (i, arg) in site.arguments.iter().enumerate() {
            assert_eq!(arg.position, i);
            assert_eq!(arg.staged_in, frame.staging(i).unwrap());
            assert_eq!(
                arg.received_in,
                planned
                    .abi
                    .frame(site.callee)
                    .unwrap()
                    .local(arg.formal)
                    .unwrap()
            );
        }
        let body = &planned.bodies[site.caller.index()];
        let Step::Call { arguments, .. } = &body.blocks[site.block].steps[site.statement] else {
            panic!("call missing")
        };
        assert_eq!(arguments.len(), 6);
        let source = planned.abi.function(site.caller).unwrap();
        for (i, want) in [(1, true), (3, false)] {
            let actual = site.arguments[i].actual;
            assert_eq!(actual.ty, Ty::Bool);
            match &actual.kind {
                ExprKind::Bool(value) => {
                    assert_eq!(*value, want);
                    assert_eq!(arguments[i], [Action::Imm(u64::from(want))]);
                }
                ExprKind::Local(id) => {
                    // Canonical MIR may materialize the source literal as a
                    // typed temporary before the call. Preserve that actual
                    // local and verify its original preceding initializer.
                    assert_eq!(arguments[i], [Action::Load(*id)]);
                    let initializer = source.blocks[site.block].statements[..site.statement]
                        .iter()
                        .rev()
                        .find_map(|op| match op {
                            Statement::Assign {
                                place: Place::Local(local),
                                value,
                            } if local == id => Some(value),
                            _ => None,
                        })
                        .unwrap();
                    assert_eq!(initializer.ty, Ty::Bool);
                    assert_eq!(initializer.kind, ExprKind::Bool(want));
                }
                _ => panic!("expected literal or its exact MIR temporary"),
            }
        }
        let candidate = super::super::direct::build_direct_candidate(&p).unwrap();
        let observed = rable_semantics::model_linux_elf(candidate.bytes(), 100_000).unwrap();
        assert_eq!((observed.exit_arg, observed.exit), (42, 42));
    }
    #[test]
    fn unsupported_verified_graph_or_body_never_reaches_direct_emitter() {
        for source in [
            "#[verified] #[total] fn main()->u64 ensures{result==1}{return 1;} #[verified] #[total] fn unused()->u64 ensures{result==2}{return 2;}",
            "#[verified] #[total] fn main()->u64 ensures{result==2}{return helper();} #[verified] #[total] fn helper()->u64 ensures{result==2}{let x:u64=4;return x/2;}",
            "#[verified] #[total] fn main()->u64 ensures{result==42}{return helper(42);} #[verified] #[total] fn helper(a:u64)->u64 requires{a==42} ensures{result==a}{return a;}",
        ] {
            let p = verify(source).expect("ordinary verified source outside direct subset");
            assert!(plan(&p).is_err(), "unexpected admitted graph {source}");
        }
        for source in [
            "#[verified] #[total] fn main()->u64 ensures{result==1}{return recurse();} #[verified] #[total] fn recurse()->u64 ensures{result==1}{return recurse();}",
            "#[verified] #[total] fn main()->u64 ensures{result==1}{return missing();}",
        ] {
            assert!(
                verify(source).is_err(),
                "unexpected proof for invalid call graph"
            );
        }
    }
}
